import LeanLeggi.Codice.Iva.Art086_095
/-!
# TU IVA (D.Lgs. 10/2026), artt. 96–106: pro-loco, operazioni intraunionali,
obblighi dei prestatori di servizi di pagamento (CESOP)
-/
namespace LeanLeggi.Codice.Iva.ParteB
open LeanLeggi.Codice

/-! ## Art. 96 — Estensione del D.P.R. 69/2002 -/

/-- Kinds of amateur bodies of art. 96. -/
inductive EnteAmatoriale
  | ssdAsd | proLoco | bandaMusicaleAmatoriale | coro | compagniaTeatraleAmatoriale | altro
  deriving DecidableEq, Repr

/-- @fonte tu_iva 96 1
The simplified certification of takings of D.P.R. 69/2002 (for amateur sports
bodies) applies also to «associazioni pro-loco, … bande musicali amatoriali,
… cori ed … compagnie teatrali amatoriali, per le manifestazioni dalle stesse
organizzate». -/
def regimeDPR69 (e : EnteAmatoriale) (manifestazioneOrganizzataDallEnte : Bool) : Bool :=
  match e with
  | .ssdAsd => true
  | .altro => false
  | _ => manifestazioneOrganizzataDallEnte

/-! ## Art. 97 — Fatturazione delle operazioni intraunionali -/

/-- Status of an intra-EU acquisition for invoicing. -/
inductive RegimeAcquistoUE | imponibile | senzaPagamento | nonImponibile | esente
  deriving DecidableEq, Repr

/-- Integration of an intra-EU purchase invoice. -/
structure IntegrazioneFattura where
  numerata : Bool
  controvaloreEuro : Option Euro
  imposta : Option Euro
  titolo : Option String

/-- @fonte tu_iva 97 1
The purchaser numbers the invoice and adds the euro counter-value of the base
and «l'ammontare dell'imposta, calcolata secondo l'aliquota dei beni»; if the
purchase is without payment, non-taxable or exempt, the title instead of the
tax. Returns the tax to write (none ⇒ title required). -/
def impostaIntegrazione (r : RegimeAcquistoUE) (baseEuro : Euro) (aliquotaPct : Int) : Option Euro :=
  if r == .imponibile then some (pct baseEuro aliquotaPct 100) else none

def integrazioneCorretta (r : RegimeAcquistoUE) (i : IntegrazioneFattura) : Bool :=
  i.numerata && i.controvaloreEuro.isSome &&
  (if r == .imponibile then i.imposta.isSome else i.titolo.isSome)

/-- Facts of an intra-EU supply (art. 39). -/
structure CessioneUE where
  effettuazione : Data
  /-- VAT number given to the purchaser by its Member State -/
  numeroIdCessionario : Bool
  /-- delivered to the purchaser's customer in another Member State -/
  consegnaAClienteDelCessionario : Bool
  riferimentoConsegna : Bool
  /-- triangulation: goods bought without tax under art. 16 c. 2, 2nd sentence -/
  triangolazioneArt16c2 : Bool
  numeroIdStatoDestinazione : Bool
  designazioneDebitore : Bool
  /-- own goods transferred, art. 39 c. 2 b) -/
  trasferimentoPropriArt39c2b : Bool
  numeroIdPropriAltroStato : Bool
  /-- intra-EU distance sales, art. 39 c. 1 b) -/
  venditaDistanza : Bool
  diciturNonImponibile : Bool

/-- @fonte tu_iva 97 2
Invoice for an art. 39 supply «entro il giorno 15 del mese successivo a quello
di effettuazione», marked as non-taxable, with the purchaser's VAT id (with
specific reference if delivered to the purchaser's customer); in triangulation
the destination-State id and designation as tax debtor. -/
def termineFatturaCessioneUE (c : CessioneUE) : Data := giornoDelMeseSuccessivo c.effettuazione 15

def fatturaCessioneUEConforme (c : CessioneUE) : Bool :=
  c.diciturNonImponibile &&
  -- c. 3: for distance sales the 2nd sentence (purchaser id) does not apply
  (c.venditaDistanza || (c.numeroIdCessionario && (!c.consegnaAClienteDelCessionario || c.riferimentoConsegna))) &&
  (!c.triangolazioneArt16c2 || (c.numeroIdStatoDestinazione && c.designazioneDebitore)) &&
  (!c.trasferimentoPropriArt39c2b || c.numeroIdPropriAltroStato)

/-- @fonte tu_iva 97 3
Own-goods transfers (art. 39 c. 2 b)) also carry the id given by the other
State; for intra-EU distance sales (art. 39 c. 1 b)) the purchaser's id is not
required (checked in `fatturaCessioneUEConforme`). -/
def richiedeIdCessionario (c : CessioneUE) : Bool := !c.venditaDistanza

/-- @fonte tu_iva 97 4
New means of transport (art. 8 c. 4): the invoice also identifies the vehicle;
outside business, the deed of sale or equivalent replaces the invoice.
Returns (identification data required, deed replaces invoice). -/
def mezziTrasportoNuovi (nelLEsercizioDiImpresa : Bool) : Bool × Bool := (true, !nelLEsercizioDiImpresa)

/-- @fonte tu_iva 97 5
A purchaser (art. 8 cc. 2, 3 a) b)) without an invoice by the end of the 2nd
month after the operation self-invoices «entro il giorno 15 del terzo mese
successivo»; if the invoice shows a lower price, a supplementary invoice
«entro il giorno 15 del mese successivo alla registrazione della fattura
originaria». -/
def termineAutofatturaUE (effettuazione : Data) (ricevutaEntro : Option Data) : Option Data :=
  let limite := (effettuazione.meseDi.add 2).ultimoGiorno
  match ricevutaEntro with
  | some r => if decide (r ≤ limite) then none else some (giornoDelMeseSuccessivo effettuazione 15 3)
  | none => some (giornoDelMeseSuccessivo effettuazione 15 3)

def termineFatturaIntegrativaUE (registrazioneOriginaria : Data) : Data :=
  giornoDelMeseSuccessivo registrazioneOriginaria 15

/-! ## Art. 98 — Registrazione delle operazioni intraunionali -/

/-- @fonte tu_iva 98 1
Integrated invoices for intra-EU purchases (art. 8 cc. 2, 3 a)) are entered
separately in the art. 86 register «entro il giorno 15 del mese successivo a
quello di ricezione della fattura, e con riferimento al mese precedente», with
the foreign-currency price; art. 97 c. 5 self-invoices within the issuing
deadline; and also in the art. 88 register for deduction.
Returns (deadline, reference month, registers). -/
def registrazioneAcquistoUE (ricezione : Data) : Data × Mese × List Registro :=
  (giornoDelMeseSuccessivo ricezione 15, ricezione.meseDi, [.fatture86, .acquisti88])

/-- @fonte tu_iva 98 1
«Le fatture di cui all'articolo 97, comma 5, sono annotate entro il termine di
emissione e con riferimento al mese precedente»: the self-invoice (deadline the
15th of the 3rd month after the operation) is entered by that same day,
referred to the month before it; the supplementary invoice (15th of the month
after registration of the original) likewise. Returns (deadline, month). -/
def registrazioneAutofatturaUE (termineEmissione : Data) : Data × Mese :=
  let t : Int := termineEmissione.anno * 12 + (termineEmissione.mese - 1 : Int) - 1
  (termineEmissione, ⟨t / 12, (t % 12).toNat + 1⟩)

/-- @fonte tu_iva 98 2
Art. 81 taxpayers may use the art. 87 register instead of art. 86, same terms. -/
def registroAcquistoUEArt81 (soggettoArt81 : Bool) : Registro :=
  if soggettoArt81 then .corrispettivi87 else .fatture86

/-- @fonte tu_iva 98 3
Non-taxable bodies of art. 3 c. 4 number the invoices and enter them within
the same terms in a separate register kept under art. 95. -/
def registroEntiNonSoggetti (enteArt3c4NonSoggetto : Bool) (ricezione : Data) :
    Option (Data × Mese) :=
  if enteArt3c4NonSoggetto then some (giornoDelMeseSuccessivo ricezione 15, ricezione.meseDi)
  else none

/-- @fonte tu_iva 98 4
Intra-EU supply invoices are entered separately in the art. 86 register in
numbering order, within the issuing deadline, referred to the month of the
operation. -/
def registrazioneCessioneUE (effettuazione : Data) : Data × Mese :=
  (giornoDelMeseSuccessivo effettuazione 15, effettuazione.meseDi)

/-- @fonte tu_iva 98 5
cc. 1 and 4 do not apply to new means of transport where no taxable person in
Italy is party. -/
def applicaArt98c1e4 (mezzoTrasportoNuovo soggettoPassivoItalianoParte : Bool) : Bool :=
  !mezzoTrasportoNuovo || soggettoPassivoItalianoParte

/-! ## Art. 99 — Liquidazioni periodiche e dichiarazione annuale -/

/-- @fonte tu_iva 99 1
Tax on intra-EU purchases is deductible in the periodic settlements under the
modalities and terms of D.P.R. 100/1998 art. 1 and D.P.R. 542/1999 art. 7.
@parziale the terms are in external regulations -/
def detraibileInLiquidazione (impostaAcquistiUE : Euro) (annoLiquidazione : Int) : Euro :=
  if annoLiquidazione ≥ 1994 then impostaAcquistiUE else 0

/-- @fonte tu_iva 99 2
The annual return shows separately the intra-EU operations registered under
art. 98 cc. 1, 2, 4 in the previous year.
@parziale layout set by the return model -/
def operazioniUEDaEsporre (registrateArt98 : List (Int × Euro)) (annoDichiarazione : Int) : Euro :=
  ((registrateArt98.filter fun (a, _) => a == annoDichiarazione - 1).map (·.2)).foldl (· + ·) 0

/-! ## Art. 100 — Enti non commerciali e prodotti soggetti ad accisa -/

/-- @fonte tu_iva 100 1
Non-taxable bodies of art. 3 c. 4 with taxable intra-EU purchases file
«entro ciascun mese» a return for purchases registered in the second preceding
month, showing purchases, tax and payment details. Returns the reference
month of the return filed in `m`. -/
def meseRiferimentoDichiarazioneEnte (m : Mese) : Mese :=
  let t : Int := m.anno * 12 + (m.mese - 1 : Int) - 2
  ⟨t / 12, (t % 12).toNat + 1⟩

/-- @fonte tu_iva 100 2
Within the same term the tax is paid «cumulativamente per tutti gli acquisti
registrati nel mese». -/
def versamentoEnte (impostePerAcquisto : List Euro) : Euro := impostePerAcquisto.foldl (· + ·) 0

/-- @fonte tu_iva 100 3
For excise goods bought by the subjects of art. 8 c. 6 c) not liable on intra-
EU purchases, the IVA «deve essere assolta unitamente all'accisa». -/
def ivaConAccisa (prodottoAccisa soggettoArt8c6c : Bool) : Bool := prodottoAccisa && soggettoArt8c6c

/-- @fonte tu_iva 100 4
Bodies of art. 3 c. 4 that are taxable persons, for purchases in their
non-commercial activity, follow this article and artt. 97 c. 5, 98 c. 3. -/
def applicaArt100 (enteNonSoggetto enteSoggettoAttivitaNonCommerciale : Bool) : Bool :=
  enteNonSoggetto || enteSoggettoAttivitaNonCommerciale

/-! ## Art. 101 — Obblighi connessi agli scambi intraunionali -/

/-- @fonte tu_iva 101 1
On request of businesses and professionals the office confirms the validity
of the VAT id given by another Member State and the name data.
@parziale modalities by ministerial decree -/
def confermaNumeroIdentificazione (richiedenteImpresaArteProfessione : Bool) (valido : Bool) : Option Bool :=
  if richiedenteImpresaArteProfessione then some valido else none

/-- @fonte tu_iva 101 2
Who makes taxable intra-EU purchases gives the other party its VAT number,
except private persons buying new means of transport. -/
def deveComunicarePartitaIva (personaFisicaPrivata mezzoTrasportoNuovo : Bool) : Bool :=
  !(personaFisicaPrivata && mezzoTrasportoNuovo)

/-- @fonte tu_iva 101 3
Non-taxable bodies of art. 3 c. 4 that did not opt (art. 8 c. 7) declare
before each purchase that they make taxable intra-EU purchases; the VAT number
is given on the declaration made when the art. 8 c. 6 c) limit is exceeded. -/
def dichiarazionePreventivaEnte (enteNonSoggetto optato : Bool) (dichiarazione acquisto : Data) : Bool :=
  !enteNonSoggetto || optato || decide (dichiarazione < acquisto)

/-- @fonte tu_iva 101 4
Movements of goods under non-transferring titles (art. 8 c. 6 a)) are entered
in a separate register kept under art. 95. -/
def registroTitoliNonTraslativi (titoloNonTraslativo : Bool) : Bool := titoloNonTraslativo

/-- @fonte tu_iva 101 5
Call-off stock transactions (artt. 9 and 40) are entered by consignee and
supplier in a separate register. -/
def registroCallOff (operazioneArt9o40 : Bool) : Bool := operazioneArt9o40

/-- Who must file Intrastat lists. -/
inductive TipoElenco | cessioni | acquisti
  deriving DecidableEq, Repr

/-- @fonte tu_iva 101 6
Taxpayers file Intrastat lists of intra-EU supplies and purchases with
taxable persons of other Member States (call-off separately); the subjects of
art. 17 c. 2 b), c) file the purchase list.
@parziale simplification measures are left to a provvedimento -/
def elenchiDovuti (contribuente soggettoArt17c2bc : Bool) : List TipoElenco :=
  if contribuente then [.cessioni, .acquisti] else if soggettoArt17c2bc then [.acquisti] else []

/-- @fonte tu_iva 101 7
Lists are filed «entro il giorno 25 del mese successivo al periodo di
riferimento». Modalities by decree. -/
def termineElenchi (ultimoMesePeriodo : Mese) : Data := (ultimoMesePeriodo.add 1).giorno 25

/-- @fonte tu_iva 101 9
Operations invoiced or paid before delivery go in the list of the period of
delivery or shipment, for their whole amount. -/
def periodoElenco (consegna : Data) (ammontareComplessivo : Euro) : Mese × Euro :=
  (consegna.meseDi, ammontareComplessivo)

/-- @fonte tu_iva 101 10
On errors the office corrects and informs; on non-filing or missing data it
requests the lists within a term «comunque non inferiore a trenta giorni». -/
def termineRichiestaValido (invio scadenza : Data) : Bool :=
  decide (scadenza.toGiorno - invio.toGiorno ≥ 30)

/-- Offices. -/
inductive Ufficio | agenziaEntrate | guardiaFinanza | dogane | direttoreRegionaleDogane
  deriving DecidableEq, Repr

/-- @fonte tu_iva 101 11
The art. 36 c. 7 TU sanzioni penalties are imposed by the Agenzia delle
entrate on report of the Guardia di finanza or other offices; customs may
check using artt. 159, 161 TU adempimenti; authorisations for customs are
given by the regional director. Returns the imposing office. -/
def ufficioIrrogante : Ufficio := .agenziaEntrate
def autorizzaRichiesteDogane : Ufficio := .direttoreRegionaleDogane

/-- @fonte tu_iva 101 12
Penalties for omitted/inaccurate statistical data (art. 13 Reg. 2019/2152)
apply only to firms meeting the requirements of the annual D.P.R. (D.Lgs.
322/1989), «una sola volta per ogni elenco intrastat mensile» whatever the
number of wrong transactions. Returns the number of penalties. -/
def sanzioniStatistiche (impresaNelDPR : Bool) (elenchiMensiliErrati : List Nat) : Nat :=
  if impresaNelDPR then (elenchiMensiliErrati.filter (· > 0)).length else 0

/-! ## Art. 102 — Definizioni (servizi di pagamento) -/

/-- @fonte tu_iva 102 1
Definitions a)–l): payment service provider (excluding ECB, national central
banks, public authorities and administrations), payment service, payment
operation, payer, payee, home/host Member State, payment account, IBAN, BIC.
Notions defined by D.Lgs. 11/2010, TUB and Reg. 260/2012 are inputs. -/
structure SoggettoPagamenti where
  categoriaArt1c1gDLgs11 : Bool
  soggettoArt114sexiesdecies : Bool
  bancaCentraleOAutoritaPubblicaOPA : Bool

def prestatoreServiziPagamento (s : SoggettoPagamenti) : Bool :=
  (s.categoriaArt1c1gDLgs11 && !s.bancaCentraleOAutoritaPubblicaOPA) || s.soggettoArt114sexiesdecies

/-! ## Art. 103 — Conservazione delle informazioni -/

/-- A location: a Member State, or a third country/territory. -/
inductive Luogo | statoUE (codice : String) | terzo (codice : String)
  deriving DecidableEq, Repr

def Luogo.ue : Luogo → Bool | .statoUE _ => true | .terzo _ => false

/-- @fonte tu_iva 103 1
«Un pagamento si considera transfrontaliero quando il pagatore e' localizzato
in uno Stato membro … e il beneficiario … in un altro Stato membro, in un
territorio terzo o in un paese terzo.» -/
def transfrontaliero (pagatore beneficiario : Luogo) : Bool :=
  pagatore.ue && pagatore != beneficiario

/-- @fonte tu_iva 103 2
The duty applies only if in a calendar quarter the provider handles «piu' di
venticinque pagamenti transfrontalieri allo stesso beneficiario», counted per
Member State and identifier, or per beneficiary if it has several ids.
Input: list of (beneficiary, identifier, Member State) per cross-border payment. -/
def sogliaSuperata (pagamenti : List (String × String × String)) (beneficiario : String)
    (piuIdentificativi : Bool) : Bool :=
  let mine := pagamenti.filter (·.1 == beneficiario)
  if piuIdentificativi then mine.length > 25
  else mine.any fun p => (mine.filter fun q => q.2 == p.2).length > 25

/-- @fonte tu_iva 103 3
If both payer's and payee's providers are in the EU (by BIC or other code),
only the payee's provider keeps records; the payer's provider still counts the
payments towards the threshold. Returns (payer PSP keeps, payee PSP keeps). -/
def chiConserva (pspPagatoreUE pspBeneficiarioUE : Bool) : Bool × Bool :=
  if pspPagatoreUE && pspBeneficiarioUE then (false, true) else (true, true)

/-- @fonte tu_iva 103 4
Records kept «per un periodo di tre anni civili a decorrere dalla fine
dell'anno civile corrispondente alla data del pagamento». -/
def fineConservazionePagamenti (dataPagamento : Data) : Data := fineAnno (dataPagamento.anno + 3)

/-- @fonte tu_iva 103 1
Records are kept for each quarter for payees and cross-border payments. -/
def obbligoConservazione (psp : Bool) (transfront sogliaC2 : Bool) (soloBeneficiarioC3 eBeneficiarioPSP : Bool) : Bool :=
  psp && transfront && sogliaC2 && (!soloBeneficiarioC3 || eBeneficiarioPSP)

/-! ## Art. 104 — Comunicazione delle informazioni -/

/-- @fonte tu_iva 104 1
PSPs with Italy as home Member State, and PSPs from other States for services
where Italy is host State, make the art. 103 records available to the Agenzia
under art. 24-ter Reg. 904/2010. -/
def obbligoComunicazioneCESOP (italiaOrigine italiaOspitante : Bool) : Bool :=
  italiaOrigine || italiaOspitante

/-- @fonte tu_iva 104 2
The Agenzia forwards the information to CESOP. -/
def destinatarioFinale : String := "CESOP"

/-! ## Art. 105 — Localizzazione -/

/-- Identifiers available for localising a party. -/
structure IdentificativiParte where
  /-- location from IBAN or other unambiguous identifier of the party -/
  daIban : Option Luogo
  /-- location from the BIC of the PSP acting for the party -/
  daBic : Option Luogo

/-- @fonte tu_iva 105 1 a
Payer located by 1) IBAN or other unambiguous identifier, in its absence
2) BIC of its PSP. -/
def localizzaPagatore (i : IdentificativiParte) : Option Luogo := i.daIban <|> i.daBic

/-- @fonte tu_iva 105 1 b
Same rule for the payee (who may be in a third country). -/
def localizzaBeneficiario (i : IdentificativiParte) : Option Luogo := i.daIban <|> i.daBic

/-! ## Art. 106 — Dati da conservare -/

/-- Detail of a payment or refund, c. 2 a)–e). -/
structure DettaglioPagamento where
  dataOra : Option (Data × Nat)        -- a)
  importoValuta : Option (Int × String) -- b)
  statoOrigineEInfo : Option String     -- c)
  riferimento : Option String           -- d)
  neiLocaliEsercente : Bool             -- e) flagged when it applies
  deriving Repr

/-- Record, c. 1 a)–h). -/
structure RecordCESOP where
  bicPSP : Option String               -- a)
  nomeBeneficiario : Option String     -- b)
  idIvaBeneficiario : Option String    -- c) if available
  ibanOAltro : Option String           -- d)
  bicPSPBeneficiario : Option String   -- e) if no payment account
  indirizzo : Option String            -- f) if available
  pagamenti : List DettaglioPagamento  -- g)
  rimborsi : List DettaglioPagamento   -- h)

/-- @fonte tu_iva 106 2
Payment/refund details must have a)–d) (e) is a flag). -/
def dettaglioCompleto (d : DettaglioPagamento) : Bool :=
  d.dataOra.isSome && d.importoValuta.isSome && d.statoOrigineEInfo.isSome && d.riferimento.isSome

/-- @fonte tu_iva 106 1
Mandatory items: a), b), d), g), h); e) when the payee has no payment account;
c) and f) only «se disponibile». -/
def recordCompleto (senzaContoPagamento idDisponibile indirizzoDisponibile : Bool) (r : RecordCESOP) : Bool :=
  r.bicPSP.isSome && r.nomeBeneficiario.isSome && r.ibanOAltro.isSome &&
  (!idDisponibile || r.idIvaBeneficiario.isSome) &&
  (!senzaContoPagamento || r.bicPSPBeneficiario.isSome) &&
  (!indirizzoDisponibile || r.indirizzo.isSome) &&
  r.pagamenti.all dettaglioCompleto && r.rimborsi.all dettaglioCompleto

/-!
@nonnormativo tu_iva 101 8 delegation to a provvedimento of the customs director for models, technical specs and ISTAT transmission
-/

theorem es97 : termineAutofatturaUE ⟨2026, 3, 10⟩ none = some ⟨2026, 6, 15⟩ := by decide
theorem es98c1_autofattura :
    registrazioneAutofatturaUE (termineAutofatturaUE ⟨2026, 11, 10⟩ none |>.getD ⟨0, 1, 1⟩) =
      (⟨2027, 2, 15⟩, ⟨2027, 1⟩) := by decide
theorem es103 : fineConservazionePagamenti ⟨2026, 5, 2⟩ = ⟨2029, 12, 31⟩ := by decide

end LeanLeggi.Codice.Iva.ParteB
