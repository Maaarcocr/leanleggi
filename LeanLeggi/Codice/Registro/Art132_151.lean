import LeanLeggi.Codice.Registro.Art119_131
/-!
# TU imposta di registro: donazioni (artt. 132–138) and Parte IV, imposta di
bollo (artt. 139–151)
-/
namespace LeanLeggi.Codice.Registro
open LeanLeggi.Codice

/-! ## Art. 132 — Registrazione delle donazioni -/

/-- @fonte tu_registro 132 1
Gift deeds are registered under the rules for fixed-term acts. -/
def obbligoDonazione : Obbligo := .termineFisso

/-- @fonte tu_registro 132 2
Also fixed-term: deeds on direct or indirect gifts, and deeds setting up and
endowing trusts made abroad for beneficiaries resident in Italy. -/
def esteroATermineFisso (donazioneOTrustEstero beneficiarioResidente : Bool) : Bool :=
  donazioneOTrustEstero && beneficiarioResidente

/-- @fonte tu_registro 132 3
Deeds of art. 89 transfers are registered free, save its c. 3. -/
def registrazioneGratuita (trasferimentoArt89 : Bool) : Bool := trasferimentoArt89

/-! ## Art. 133 — Aliquote per le donazioni -/

/-- @fonte tu_registro 133 1
Gifts and free transfers (incl. trusts): on the net value (or each
beneficiary's quota): a) spouse and direct line 4 % above 1,000,000 euro each;
b) siblings 6 % above 100,000 euro; c) other relatives to the fourth degree
and in-laws 6 %; d) others 8 %. Same scale as art. 93. The allowance is
reduced by previous gifts (art. 134) via `donazioniAnteriori`. -/
def impostaDonazioneLorda (r : Rapporto) (valoreNetto donazioniAnteriori : Euro) (disabile : Bool) : Euro :=
  let (a, f) := aliquotaFranchigiaSuccessione r
  let f := if disabile then 150000000 else f
  let residuoFranchigia := max 0 (f - donazioniAnteriori)
  applica (max 0 (valoreNetto - residuoFranchigia)) a

/-- @fonte tu_registro 133 2
Disabled beneficiary (L. 104/1992 art. 3 c. 3): only the part above 1,500,000
euro is taxed. -/
theorem donazioneDisabile : impostaDonazioneLorda .altro 150000000 0 true = 0 := by decide

/-- @fonte tu_registro 133 3
Values are set under artt. 99–104 and TU adempimenti art. 309 cc. 4–6.
@parziale the art. 309 valuation is an input -/
def valoreDonato (valoreArtt99_104 rettificaArt309 : Euro) : Euro := valoreArtt99_104 + rettificaArt309

/-- @fonte tu_registro 133 4
The art. 110 reductions apply (save art. 98 cc. 3–5 and TU sanzioni art. 48
c. 2), and the IVA on the transfer is deducted if the invoice is attached. -/
def impostaDonazioneNetta (lorda riduzioni110 iva : Euro) (fatturaAllegata : Bool) : Euro :=
  max 0 (lorda - riduzioni110 - (if fatturaAllegata then iva else 0))

/-- @fonte tu_registro 133 5
Foreign taxes on the same gift for goods abroad are deducted up to the part
of the gift tax proportional to their value. -/
def detrazioneEsteraDonazione (impostaItaliana valoreBeniEsteri valoreTotale impostaEstera : Euro) : Euro :=
  detrazioneImpostaEstera impostaItaliana valoreBeniEsteri valoreTotale impostaEstera

theorem esempioDonazioneFratello : impostaDonazioneLorda .fratelloSorella 15000000 0 false = 300000 := by decide

/-! ## Art. 134 — Donazioni anteriori -/

/-- A previous gift from the same donor. -/
structure DonazioneAnteriore where
  valoreAttuale : Euro
  /-- excluded: art. 87 c. 4 gifts, and those registered free or at fixed tax (artt. 132, 136) -/
  esclusa : Bool := false

/-- @fonte tu_registro 134 1
For the allowances only, each donee's value is increased by the current value
of previous gifts by the same donor (incl. presumed ones of art. 87 c. 3);
same-date gifts count as previous unless the deeds say otherwise. -/
def cumuloAnteriori (ds : List DonazioneAnteriore) : Euro :=
  ((ds.filter (!·.esclusa)).map (·.valoreAttuale)).foldl (· + ·) 0

/-- @fonte tu_registro 134 2
Gift deeds and art. 30 acts must state the previous gifts by the donor to the
donee(s) and their values at the date of the deeds. -/
def attoCompleto (anterioriIndicate : Bool) : Bool := anterioriIndicate

/-! ## Art. 135 — Disposizioni varie -/

/-- @fonte tu_registro 135 1
Charges on a gift for performances to individually identified third parties
are gifts to them. -/
def onereEDonazione (terziDeterminati : Bool) : Bool := terziDeterminati

/-- @fonte tu_registro 135 2
Conditional gifts follow the registration-tax rules (art. 31); gifts to unborn
persons are under suspensive condition. -/
def impostaDonazioneCondizionata (c : Condizione) (fissa impostaPiena : Euro) (aNascituro : Bool) : Euro :=
  impostaAllaRegistrazione (if aNascituro then .sospensiva else c) fissa impostaPiena

/-- @fonte tu_registro 135 3
Fideicommissary substitution (art. 692 c.c.) in a gift: art. 128. -/
def baseDonazioneFedecommissaria (valoreUsufrutto : Euro) : Euro := baseIstituito valoreUsufrutto

/-- @fonte tu_registro 135 4
Refund also in the art. 125 c. 1 b) case (eviction etc.). -/
def motiviRimborsoDonazione : List MotivoRimborso := [.b_beniDiTerzi]

/-- @fonte tu_registro 135 5
The title applies, as compatible, to inter vivos gifts other than donation. -/
def ambitoTitolo (donazione altraLiberalitaTraVivi : Bool) : Bool := donazione || altraLiberalitaTraVivi

/-! ## Art. 136 — Imposta fissa -/

/-- @fonte tu_registro 136 1
Fixed registration tax: a) gifts of protected cultural goods (art. 97 c. 1 g))
if the art. 98 c. 2 declaration is filed; b) gifts of goods exempt by law,
except the securities of art. 97 c. 1 h) and i). -/
def donazioneAMisuraFissa (beneCulturaleConDichiarazione esentePerLegge titoloStatoHI : Bool) : Bool :=
  beneCulturaleConDichiarazione || (esentePerLegge && !titoloStatoHI)

/-- @fonte tu_registro 136 2
If such goods are in a gift with others, their value is ignored for art. 134. -/
def anterioreDaArt136 (valore : Euro) : DonazioneAnteriore := { valoreAttuale := valore, esclusa := true }

/-! ## Art. 137 — Veicoli -/

/-- @fonte tu_registro 137 1
Gifts of vehicles registered in the PRA are not taxed, also in the art. 136
c. 2 case. -/
def donazioneVeicoloTassata (veicoloPRA : Bool) : Bool := !veicoloPRA

/-! ## Art. 138 — Agevolazioni -/

/-- @fonte tu_registro 138 1
«Restano ferme le agevolazioni previste da altre disposizioni di legge.»
@parziale saving clause: the reliefs are external inputs -/
def impostaConAgevolazioni (imposta : Euro) (agevolazioneEsterna : Euro → Euro) : Euro :=
  agevolazioneEsterna imposta

/-! ## Art. 139 — Imposta di bollo: oggetto -/

/-- @fonte tu_registro 139 1
Acts, documents and registers in the allegato 3 tariff are subject to stamp
duty. -/
def soggettoBollo (inTariffaAllegato3 : Bool) (attoLegislativo attoAmministrativoEnteTerritoriale
    previstoEspressamente : Bool) : Bool :=
  inTariffaAllegato3 && !attoLegislativo && (!attoAmministrativoEnteTerritoriale || previstoEspressamente)

/-- @fonte tu_registro 139 2
Not applicable to legislative acts and, unless expressly in the tariff, to
administrative acts of the State, regions, provinces, municipalities and their
consortia. -/
theorem attiLegislativiEsclusi (t a p : Bool) : soggettoBollo t true a p = false := by
  simp [soggettoBollo]

/-! ## Art. 140 — Bollo dall'origine o in caso d'uso -/

/-- @fonte tu_registro 140 1
Save art. 141 c. 2, stamp duty is due from the outset for tariff parte I items
made in Italy, and in case of use for parte II. -/
def obbligoBollo (parte : ParteTariffa) (formatoNelloStato : Bool) : Obbligo :=
  match parte with
  | .parteI => if formatoNelloStato then .termineFisso else .casoDUso
  | .parteII => .casoDUso
  | _ => .nessuno

/-- @fonte tu_registro 140 2
«Si ha caso d'uso quando gli atti … sono presentati all'ufficio dell'Agenzia
delle entrate per la registrazione.» -/
def casoDUsoBollo (presentatoPerRegistrazione : Bool) : Bool := presentatoPerRegistrazione

/-- @fonte tu_registro 140 3
Foreign bills of exchange are «used» also when presented, delivered,
transmitted, receipted, accepted, endorsed, guaranteed or otherwise negotiated
in Italy. -/
def usoCambialeEstera (presentataPerRegistrazione negoziataNelloStato : Bool) : Bool :=
  presentataPerRegistrazione || negoziataNelloStato

/-! ## Art. 141 — Modi di pagamento -/

/-- Ways of paying stamp duty. -/
inductive ModoBollo
  /-- a) through an authorized intermediary issuing a telematic stamp -/
  | contrassegnoTelematico
  /-- b) virtual payment to the Agenzia or authorized offices, or by postal account -/
  | virtuale
  /-- art. 141 c. 2: with the registration, under TU versamenti art. 3 -/
  | conRegistrazione
  deriving DecidableEq, Repr

/-- @fonte tu_registro 141 1
Stamp duty is paid per the tariff: a) via authorized intermediary
(contrassegno); b) virtually. -/
def modiOrdinari : List ModoBollo := [.contrassegnoTelematico, .virtuale]

/-- @fonte tu_registro 141 2
Fixed-term registrable acts: paid within the registration term under TU
versamenti art. 3; paper originals filed for registration may also use the
contrassegno. -/
def modiAmmessi (termineFisso analogicoInOriginale : Bool) : List ModoBollo :=
  if termineFisso then
    if analogicoInOriginale then [.conRegistrazione, .contrassegnoTelematico] else [.conRegistrazione]
  else modiOrdinari

/-- @fonte tu_registro 141 3
Proportional duty is rounded to 0.10 euro: down for fractions up to 0.05, up
above 0.05. Amounts in cents. -/
def arrotondaBollo (x : Euro) : Euro :=
  let r := x % 10
  if r ≤ 5 then x - r else x - r + 10

/-- @fonte tu_registro 141 4
Minimum duty 1 euro; 0.50 euro for bills and bank drafts of tariff art. 5
cc. 1 a), b) and 2. -/
def bolloMinimo (cambialeOVaglia : Bool) : Euro := if cambialeOVaglia then 50 else 100

def bolloProporzionale (calcolato : Euro) (cambialeOVaglia : Bool) : Euro :=
  max (arrotondaBollo calcolato) (bolloMinimo cambialeOVaglia)

theorem bollo : arrotondaBollo 1235 = 1230 ∧ arrotondaBollo 1236 = 1240 ∧ bolloProporzionale 3 false = 100 := by decide

/-! ## Art. 142 -/
/-! @nonnormativo tu_registro 142 1 the Agenzia director sets features and use of the intermediaries' contrassegno -/

/-! ## Art. 143 — Foglio, pagina, copia -/

/-- @fonte tu_registro 143 1
a) a sheet («foglio») has four faces, a page one face; b) a copy is a
reproduction declared conforming by its issuer. -/
def facciatePerFoglio : Nat := 4

def fogli (facciate : Nat) : Nat := (facciate + facciatePerFoglio - 1) / facciatePerFoglio

def eCopia (riproduzione dichiarataConforme : Bool) : Bool := riproduzione && dichiarataConforme

/-- @fonte tu_registro 143 2
Computer printouts: duty per 100 lines or fraction actually used. -/
def unitaTabulato (linee : Nat) : Nat := (linee + 99) / 100

/-- @fonte tu_registro 143 3
Mechanical/photographic reproductions: a sheet is four faces only if bound
into one act bearing the conformity statement on the last face (otherwise
each face is a sheet). -/
def fogliRiproduzione (facciate : Nat) (unitaConDichiarazioneFinale : Bool) : Nat :=
  if unitaConDichiarazioneFinale then fogli facciate else facciate

theorem tabulato : unitaTabulato 101 = 2 ∧ fogli 5 = 2 := by decide

/-! ## Art. 144 — Misura in caso d'uso -/

/-- @fonte tu_registro 144 1
Case-of-use items pay «nella misura vigente al momento in cui se ne fa uso». -/
def misuraBolloCasoDUso (misuraVigente : Giorno → Euro) (uso : Giorno) : Euro := misuraVigente uso

/-! ## Art. 145 — Rapporti con lo Stato -/

/-- @fonte tu_registro 145 1
In dealings with the State, stamp duty is borne by the other party
«nonostante qualunque patto contrario». -/
def caricoBolloConStato (_pattoContrario : Bool) : String := "altra parte"

/-! ## Art. 146 — Contrassegno -/

/-- @fonte tu_registro 146 1
«E' vietato scrivere o apporre timbri o altre stampigliature sul contrassegno
telematico.» -/
def usoContrassegnoLecito (scritteOTimbri : Bool) : Bool := !scritteOTimbri

/-! ## Art. 147 — Bollo virtuale sostitutivo -/

/-- @fonte tu_registro 147 1
Where virtual payment replaces or is alternative to ordinary payment, «si
osservano i limiti di cento linee per ciascun foglio»: the number of sheets
is the lines in hundreds, rounded up. Returns `none` when the 100-line limit
does not apply (c. 2): the sheet count then follows the general rules
(art. 143). -/
def fogliPerLinee (linee : Nat) (esente147c2 : Bool) : Option Nat :=
  if esente147c2 then none else some ((linee + 99) / 100)

/-- @fonte tu_registro 147 2
The limit does not apply to printouts, repertories, registers and copies of
service records issued by public administrations. -/
theorem registriEsenti (n : Nat) : fogliPerLinee n true = none := rfl

theorem centoLinee : fogliPerLinee 250 false = some 3 := rfl

/-! ## Art. 148 — Contrassegno sugli atti dall'origine -/

/-- @fonte tu_registro 148 1
For items taxed from the outset, the telematic stamp must be applied before any
signature and, for registers and repertories, before any entry. -/
def contrassegnoTempestivo (apposizione primaFirmaOScrittura : Giorno) : Bool :=
  decide (apposizione ≤ primaFirmaOScrittura)

/-! ## Art. 149 — Più atti sullo stesso foglio -/

/-- @fonte tu_registro 149 1
An act may be written on a sheet already used for another taxed act, provided
its own duty is paid. -/
def nuovoAttoSuFoglioUsato (impostaPagata : Bool) : Bool := impostaPagata

/-- @fonte tu_registro 149 2
Each renewal or extension, even written on earlier acts, pays duty at the
rate in force at renewal. -/
def bolloRinnovazione (misuraVigente : Giorno → Euro) (rinnovazione : Giorno) : Euro := misuraVigente rinnovazione

/-- Cases of art. 149 c. 3 (one duty for several writings on the same sheet). -/
inductive UnicoBollo
  | a_piuSedute | b_ratifica | c_accettazioneMandatario | d_conferma | e_accettazioneCessione
  | f_vedovanza | g_certificatoIscrizione | h_copiaIscrizioni | i_certificatoCatastale
  | l_estrattiStessaPersona | m_pareriRicorsi | n_attiIstruzione | o_autenticazioneFirme
  | p_certificazioniDuplicato | q_unicoContesto
  deriving DecidableEq, Repr

/-- @fonte tu_registro 149 3
«con il pagamento di una sola imposta possono scriversi sul medesimo foglio»
the writings a)–q). Returns the number of duties due for `n` writings. -/
def impostePerFoglio (caso : Option UnicoBollo) (n : Nat) : Nat :=
  if caso.isSome then min n 1 else n

/-! ## Art. 150 — Pagamento in modo virtuale -/

/-- @fonte tu_registro 150 1
For categories set by MEF decree, the office of the taxpayer's fiscal domicile
may, on request, authorize virtual payment. -/
def autorizzazioneVirtuale (categoriaDM richiesta concessa : Bool) : Bool := categoriaDM && richiesta && concessa

/-- @fonte tu_registro 150 2
Authorized documents must legibly state the payment method and the
authorization details. -/
def diciturRegolare (modoIndicato estremiAutorizzazione : Bool) : Bool := modoIndicato && estremiAutorizzazione

/-- @fonte tu_registro 150 3
The application includes a signed statement of the presumed number of acts and
documents for the year. -/
def domandaVirtuale (numeroPresuntivo : Option Nat) : Bool := numeroPresuntivo.isSome

/-- @fonte tu_registro 150 4
Provisional liquidation from the start of the authorization to 31 December,
split into equal instalments, one per two-month period, due at the end of
each solar bimester. Returns the instalment amount. -/
def rataBimestrale (impostaProvvisoria : Euro) (bimestri : Nat) : Euro :=
  if bimestri == 0 then impostaProvvisoria else impostaProvvisoria / bimestri

/-- @fonte tu_registro 150 5
By the following January the taxpayer files a declaration of the number of
acts issued (by tariff item) and cheques cancelled, on the approved model «a
pena di nullita'». -/
def dichiarazioneVirtualeTempestiva (mese : Nat) (suModello : Bool) : Bool := mese == 1 && suModello

/-- @fonte tu_registro 150 6
Final liquidation: the difference is charged or credited to the February
instalment (or the next). -/
def rataFebbraioRettificata (rataFebbraio definitiva versatoProvvisorio : Euro) : Euro :=
  rataFebbraio + (definitiva - versatoProvvisorio)

/-- @fonte tu_registro 150 7
The final liquidation, adjusted for changes, is the provisional base for the
year; mid-year changes trigger re-liquidation of the remaining instalments by
notice within the following month (higher amount of the first re-liquidated
instalment paid with the next; last-bimester changes ignored); decreases are
re-liquidated on request within thirty days. -/
def riliquidazioneInCorsoAnno (modificaNellUltimoBimestre : Bool) : Bool := !modificaNellUltimoBimestre

def riliquidazioneSuIstanzaTempestiva (istanza riliquidazione : Giorno) : Bool := entro istanza 30 riliquidazione

/-- @fonte tu_registro 150 8
The authorization is open-ended and revocable by notified act. -/
def autorizzazioneVigente (revocaNotificata : Bool) : Bool := !revocaNotificata

/-- @fonte tu_registro 150 9
To renounce, the taxpayer writes to the office and files the c. 5 declaration
for 1 January to the effective date. -/
def rinunciaValida (comunicazioneScritta dichiarazioneParziale : Bool) : Bool :=
  comunicazioneScritta && dichiarazioneParziale

/-- @fonte tu_registro 150 10
Tax from the final liquidation is paid «nei venti giorni successivi alla
notificazione». -/
def scadenzaLiquidazioneDefinitiva (notifica : Giorno) : Giorno := notifica + 20

/-- @fonte tu_registro 150 11
The declaration may be amended for errors either way, by a later declaration on
the model for that period, no later than the assessment decadence term of TU
adempimenti art. 316 c. 1 (sanctions and TU sanzioni art. 14 apply). -/
def integrativaAmmessa (presentazione decadenzaArt316 : Giorno) : Bool := decide (presentazione ≤ decadenzaArt316)

/-! ## Art. 151 — Soggetti speciali -/

/-- Special subjects of art. 151 c. 3. -/
inductive SoggettoSpeciale
  | a_poste | b_banche | c_sgr | d_capogruppoBancaria | e_sim | f_intermediariTUB | g_assicurazioni
  deriving DecidableEq, Repr

/-- @fonte tu_registro 151 3
The article applies to Poste italiane, banks, SGRs, banking group parents,
SIMs, TUB titoli V–V-ter intermediaries and art. 59 c. 1 b) financial
companies, insurers. -/
def soggettoArt151 (s : Option SoggettoSpeciale) : Bool := s.isSome

/-- @fonte tu_registro 151 1
By 16 April each year they pay an advance equal to «100 per cento
dell'imposta provvisoriamente liquidata»; it may be offset against the first
payments of the following year. -/
def accontoArt151 (impostaProvvisoria : Euro) : Euro := impostaProvvisoria

/-- @fonte tu_registro 151 2
They file the art. 150 c. 5 declaration by end of February; the first bimonthly
instalment is due on the last day of April, and the final liquidation is
charged to it. Returns (declaration month, first instalment month). -/
def calendarioArt151 : Nat × Nat := (2, 4)

end LeanLeggi.Codice.Registro
