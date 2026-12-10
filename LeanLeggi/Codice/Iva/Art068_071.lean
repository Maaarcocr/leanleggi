import LeanLeggi.Codice.Iva.Art064_067
/-!
# TU IVA (D.Lgs. 10/2026), artt. 68–71: dichiarazioni di inizio, variazione e
cessazione attività; partita IVA; eredi; identificazione diretta dei non
residenti; pubblicità della partita IVA
-/
namespace LeanLeggi.Codice.Iva
open LeanLeggi.Codice

/-! ## Art. 68 — Dichiarazioni di inizio, variazione e cessazione -/

/-- @fonte tu_iva 68 1
Those starting a business, art or profession in Italy, or setting up a stabile
organizzazione, declare it «entro trenta giorni» on the approved forms (on
pain of nullity); the office assigns a VAT number, unchanged until cessation
even if the tax domicile changes, to be shown in returns, on the website's home
page and wherever required. Returns (deadline day, valid). -/
def dichiarazioneInizio (giornoInizio : Giorno) (modelloConforme : Bool) : Giorno × Bool :=
  (giornoInizio + 30, modelloConforme)

/-- Contents of the start-of-activity declaration (art. 68 c. 2). -/
structure DatiInizioAttivita where
  personaFisica : Bool
  /-- a) natural persons: names, birth, tax code, residence, tax domicile, firm name -/
  datiAnagrafici : Bool
  /-- b) others: legal form, name, seat, tax domicile, tax code of a representative -/
  datiEnte : Bool
  residenteEstero : Bool
  /-- c) for non-residents, the location of the stabile organizzazione -/
  sedeStabileOrganizzazione : Bool
  /-- d) type, object and places of activity; where books are kept -/
  attivitaELuoghi : Bool
  eCommerce : Bool
  /-- e) for e-commerce, website and ISP details -/
  sitoEProvider : Bool
  /-- f) the will to make intra-EU operations (option) -/
  opzioneIntraUE : Bool
  /-- g) any other element required by the form, except data the Agenzia can get itself -/
  altriElementi : Bool

/-- @fonte tu_iva 68 2
The declaration must contain a)–g) as applicable (f) is an option, so it is
never required). -/
def dichiarazioneCompleta (d : DatiInizioAttivita) : Bool :=
  (if d.personaFisica then d.datiAnagrafici else d.datiEnte) &&
    (!d.residenteEstero || d.sedeStabileOrganizzazione) && d.attivitaELuoghi &&
    (!d.eCommerce || d.sitoEProvider) && d.altriElementi

/-- Kinds of change for art. 68 c. 3. -/
inductive Variazione
  | datiC2
  | trasferimentoDomicilio
  | cessazione
  /-- merger, demerger, contribution or other transformation extinguishing the taxpayer -/
  | trasformazioneEstintiva
  deriving DecidableEq, Repr

/-- @fonte tu_iva 68 3
Changes of c. 2 data or cessation: declaration within thirty days; a change of
tax domicile takes effect from the sixtieth day after it occurs; for
extinguishing transformations only the resulting entity files. Returns
(deadline, effective day, filer is the resulting entity). -/
def dichiarazioneVariazione (v : Variazione) (giornoEvento : Giorno) : Giorno × Giorno × Bool :=
  (giornoEvento + 30,
   (if v == .trasferimentoDomicilio then giornoEvento + 60 else giornoEvento),
   v == .trasformazioneEstintiva)

/-- @fonte tu_iva 68 4
If a third-party keeper of the books stops and the taxpayer does not file the
c. 3 change, within sixty days from that deadline the keeper warns the taxpayer
(PEC or registered letter) and then notifies the Agenzia; from that notice the
books are presumed kept at the tax domicile. Returns (last day for the keeper's
notice, presumed place = domicile from the notice day). -/
def depositarioCessato (giornoCessazioneIncarico : Giorno) : Giorno :=
  giornoCessazioneIncarico + 30 + 60

def luogoConservazionePresunto (giornoComunicazioneDepositario : Option Giorno) (giorno : Giorno) : String :=
  match giornoComunicazioneDepositario with
  | some g => if giorno ≥ g then "domicilio fiscale" else "luogo dichiarato"
  | none => "luogo dichiarato"

/-- @fonte tu_iva 68 5
On cessation the thirty days run from completion of the liquidation
operations (which remain subject to IVA rules); the last annual return
includes the tax on self-supply (art. 5 c. 2 e)) of remaining goods, counting
also art. 24 c. 5 operations whose tax is not yet chargeable. Returns (filing
deadline, tax added to the last return). -/
def cessazioneAttivita (giornoFineLiquidazione : Giorno) (impostaAutoconsumoFinale
    impostaEsigibilitaDifferitaSospesa : Euro) : Giorno × Euro :=
  (giornoFineLiquidazione + 30, impostaAutoconsumoFinale + impostaEsigibilitaDifferitaSospesa)

/-- @fonte tu_iva 68 6
New businesses expecting a volume d'affari that triggers special rules must
state it in the start declaration and follow the rules for that declared
volume. Returns the volume that governs the first year. -/
def volumeAffariRiferimentoInizio (volumePresunto : Euro) : Euro := volumePresunto

/-- Ways of filing the declarations. -/
inductive ModalitaPresentazione
  /-- electronically (cc. 13–18) -/
  | telematica (giornoTrasmissione : Giorno)
  /-- in person, in two copies -/
  | diretta (giornoConsegna : Giorno)
  /-- by registered post, one copy with ID documents -/
  | raccomandata (giornoSpedizione : Giorno) (documentoIdentita : Bool)
  /-- through the business register (c. 11) -/
  | registroImprese (giornoPresentazione : Giorno)

/-- @fonte tu_iva 68 7
Filing: electronically, or directly in two copies, or by registered post in
one copy with identification (deemed filed on the day of dispatch). Returns the
day of filing, if valid. -/
def giornoPresentazione : ModalitaPresentazione → Option Giorno
  | .telematica g | .diretta g | .registroImprese g => some g
  | .raccomandata g doc => if doc then some g else none

/-- @fonte tu_iva 68 8
The office issues a certificate of VAT number assignment, change or cessation;
on direct filing it returns a stamped copy. -/
def documentiRilasciati (diretta : Bool) : List String :=
  ["certificato di attribuzione/variazione/cessazione"] ++
    (if diretta then ["copia timbrata della dichiarazione"] else [])

/-- @fonte tu_iva 68 9
The c. 2 f) option gives immediate inclusion in the VIES database (art. 17 reg.
904/2010); save c. 19, a person is presumed to stop intra-EU operations if it
files no recapitulative list for four consecutive quarters after inclusion,
and is excluded after notice. -/
def esclusioneVies (trimestriConsecutiviSenzaElenchi : Nat) (comunicazioneInviata : Bool) : Bool :=
  trimestriConsecutiviSenzaElenchi ≥ 4 && comunicazioneInviata

/-- @fonte tu_iva 68 10
Non-EU/EEA persons acting through a fiscal representative are included in
VIES only after an adequate guarantee (criteria by decree); the representative
must check the documents supplied. -/
def inclusioneVies (opzione residenteUEoSEE conRappresentante garanzia : Bool) : Bool :=
  opzione && (residenteUEoSEE || !conRappresentante || garanzia)

/-- @fonte tu_iva 68 11
Persons required to register with the business register or the REA may file
these declarations with the register office, which forwards them and returns
the VAT number. -/
def presentazioneTramiteRegistroImprese (tenutoIscrizioneRegistroORea : Bool) : Bool :=
  tenutoIscrizioneRegistroORea

/-- @fonte tu_iva 68 12
An Agenzia provvedimento may set a date from which declarations are filed only
via the business register or electronically. Returns whether a direct or postal
filing is still allowed. -/
def presentazioneCartaceaAmmessa (dataEsclusivitaTelematica : Option Giorno) (giorno : Giorno) : Bool :=
  match dataEsclusivitaTelematica with
  | some d => giorno < d
  | none => true

/-- @fonte tu_iva 68 13
Electronic filing (directly or through art. 3 cc. 2-bis, 3 d.P.R. 322/1998
intermediaries) is made on the day of transmission; proof is the Agenzia's
receipt. -/
def giornoPresentazioneTelematica (giornoTrasmissione : Giorno) : Giorno := giornoTrasmissione

/-- @fonte tu_iva 68 14
Intermediaries return a copy with the delivery date and commitment to
transmit, and the Agenzia's certificate including the new VAT number. -/
def obblighiIntermediario : List String :=
  ["copia con data di consegna e impegno alla trasmissione", "certificazione dell'Agenzia con partita IVA"]

/-- @fonte tu_iva 68 15
Signature of electronic filings follows art. 1 c. 6 d.P.R. 322/1998.
@parziale the signature rules are in the regulation -/
def sottoscrizioneTelematica : String := "art. 1, comma 6, d.P.R. 322/1998"

/-- @fonte tu_iva 68 16
Intermediaries of art. 3 c. 3 d.P.R. 322/1998 who prepare the declarations must
transmit them electronically. -/
def obbligoTrasmissioneIntermediario (incaricato : Bool) : Bool := incaricato

/-- @fonte tu_iva 68 17
Keeping of the declarations follows the rules for annual returns in d.P.R.
322/1998.
@parziale the keeping rules are in the regulation -/
def conservazioneDichiarazioni : String := "come le dichiarazioni annuali (d.P.R. 322/1998)"

/-!
@nonnormativo tu_iva 68 18 pure delegation to an Agenzia provvedimento of technical rules and start dates for electronic transmission
-/

/-- Outcome of the controls on a VAT number. -/
inductive EsitoControlloPartitaIva | regolare | cessazioneEsclusioneVies
  deriving DecidableEq, Repr

/-- @fonte tu_iva 68 19
Assignment of a VAT number triggers automated risk checks and possible
inspections; if the identification data are incomplete or inexact the office
orders cessation of the VAT number and its exclusion from VIES (modalities by
provvedimento). -/
def controlloAttribuzione (datiCompletiEdEsatti : Bool) : EsitoControlloPartitaIva :=
  if datiCompletiEdEsatti then .regolare else .cessazioneEsclusioneVies

/-- @fonte tu_iva 68 20
After specific risk analysis the office summons the taxpayer in person to
show the records (artt. 20, 26 TU adempimenti) and prove actual activity and
absence of risk; non-appearance or negative checks lead to cessation. -/
def esitoConvocazione (comparso esitoPositivo : Bool) : EsitoControlloPartitaIva :=
  if comparso && esitoPositivo then .regolare else .cessazioneEsclusioneVies

/-- @fonte tu_iva 68 21
After a cessation under cc. 19–20 the same person (as individual or legal
representative of entities formed later) can obtain a new VAT number only with
a three-year guarantee of at least 50,000 euro, or the amount of unpaid
earlier violations if higher. Returns the minimum guarantee. -/
def garanziaNuovaPartitaIva (sommeViolazioniNonVersate : Euro) : Euro :=
  max 5000000 sommeViolazioniNonVersate

def durataGaranziaAnni : Nat := 3

theorem garanzia_ex : garanziaNuovaPartitaIva 0 = 5000000 ∧
    garanziaNuovaPartitaIva 8000000 = 8000000 := by decide

/-- @fonte tu_iva 68 22
The same effects follow a notice establishing the cessation conditions for
taxpayers who declared cessation in the previous twelve months; the art. 36
c. 14 TU sanzioni penalty applies in any case. Returns (c. 21 effects apply,
penalty applies). -/
def effettiAccertamentoCessazione (mesiDaCessazioneDichiarata : Nat) (presuppostiAccertati : Bool) : Bool × Bool :=
  let ok := presuppostiAccertati && mesiDaCessazioneDichiarata ≤ 12
  (ok, ok)

/-- @fonte tu_iva 68 23
A provvedimento sets a) extra start-up information and b) types of taxpayer
allowed intra-EU purchases (art. 8) only with a three-year guarantee
proportionate to expected turnover and «comunque non inferiore a 50.000 euro».
@parziale the categories and the proportion are in the provvedimento -/
def acquistiIntraConGaranzia (tipologiaIndividuata : Bool) (garanzia garanziaProporzionale : Euro) : Bool :=
  !tipologiaIndividuata || garanzia ≥ max 5000000 garanziaProporzionale

/-- @fonte tu_iva 68 24
The Agenzia closes ex officio VAT numbers of persons who, on its data, carried
on no business or professional activity in the three previous years (with
prior notice; control powers unaffected). -/
def chiusuraDUfficio (anniInattivi : Nat) : Bool := anniInattivi ≥ 3

/-! ## Art. 69 — Eredi -/

/-- @fonte tu_iva 69 1
Heirs may fulfil the deceased's IVA obligations within six months of death,
even if their deadlines expired «non oltre quattro mesi prima della data della
morte». Months counted as an index. Returns the deadline for heirs, if the
obligation qualifies. -/
def termineEredi (meseMorte meseScadenzaOriginaria : Int) : Option Int :=
  if meseScadenzaOriginaria ≥ meseMorte - 4 then some (max meseScadenzaOriginaria (meseMorte + 6))
  else none

/-- @fonte tu_iva 69 2
IVA rules still apply to operations made by the heirs, including the
liquidation of the business. -/
def operazioniErediSoggette : Bool := true

/-! ## Art. 70 — Identificazione diretta dei non residenti -/

/-- @fonte tu_iva 70 1
Non-residents choosing to act directly (art. 64 c. 3) declare it to the office
before the operations concerned. -/
def identificazioneTempestiva (giornoDichiarazione giornoPrimaOperazione : Giorno) : Bool :=
  giornoDichiarazione < giornoPrimaOperazione

/-- Contents of the art. 70 declaration. -/
structure DatiIdentificazione where
  /-- a) or b): identity data and foreign tax domicile / seat (and a representative) -/
  identita : Bool
  /-- c) competent foreign control office and VAT (or tax) number -/
  ufficioEsteroENumero : Bool
  /-- d) type and object of activity abroad -/
  attivita : Bool
  /-- e) commitment to show the accounts within the requested terms -/
  impegnoEsibizione : Bool
  /-- f) other elements of the form -/
  altri : Bool

/-- @fonte tu_iva 70 2
The declaration contains a)–f). -/
def identificazioneCompleta (d : DatiIdentificazione) : Bool :=
  d.identita && d.ufficioEsteroENumero && d.attivita && d.impegnoEsibizione && d.altri

/-- @fonte tu_iva 70 3
The office assigns a VAT number showing non-resident status, to be shown in
returns and acts. -/
def partitaIvaNonResidente : String := "partita IVA con evidenza di soggetto non residente identificato"

/-- @fonte tu_iva 70 4
Changes of c. 2 data: declaration within thirty days, on the approved form. -/
def termineVariazioneNonResidente (giornoVariazione : Giorno) : Giorno := giornoVariazione + 30

/-- @fonte tu_iva 70 5
Direct identification is available to non-residents with a business, art or
profession in another member state or a third country with mutual-assistance
instruments on indirect taxes (as dir. 2010/24, 2011/16, reg. 904/2010). -/
def identificazioneDirettaAmmessa (attivitaInUE paeseTerzoConAssistenza : Bool) : Bool :=
  attivitaInUE || paeseTerzoConAssistenza

/-- @fonte tu_iva 70 6
For what is not provided, including electronic filing, art. 68 applies as far
as applicable (e.g. its filing rule). -/
def presentazioneIdentificazione (m : ModalitaPresentazione) : Option Giorno := giornoPresentazione m

/-! ## Art. 71 — Pubblicità della partita IVA -/

/-- Result of the public VAT-number check of art. 71. -/
structure EsitoVerificaPartitaIva where
  valida : Bool
  attiva : Bool
  denominazione : String

/-- What the tax register (anagrafe tributaria) holds for a VAT number. -/
structure SchedaAnagrafe where
  /-- assigned under art. 68 or art. 70 -/
  attribuitaArt68o70 : Bool
  /-- status of activity: not ceased -/
  attiva : Bool
  /-- name of the entity, if any -/
  denominazione : Option String
  /-- surname and name of the natural-person holder -/
  cognomeNome : String

/-- @fonte tu_iva 71 1
The Agenzia offers anyone, free of charge, a check of the validity of a VAT
number assigned under artt. 68 or 70 on the register data: it returns the
activity status and the name of the entity «o, in assenza di questa, … il
cognome e nome della persona fisica titolare». `none` = number not in the
register. -/
def verificaPartitaIva (scheda : Option SchedaAnagrafe) : EsitoVerificaPartitaIva :=
  match scheda with
  | none => ⟨false, false, ""⟩
  | some s => ⟨s.attribuitaArt68o70, s.attiva, s.denominazione.getD s.cognomeNome⟩

end LeanLeggi.Codice.Iva
