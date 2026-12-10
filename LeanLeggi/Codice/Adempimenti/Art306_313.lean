import LeanLeggi.Codice.Adempimenti.Art298_305
/-!
# TU adempimenti e accertamento, artt. 306–313
Mortgage and cadastral taxes; inheritance and gift tax assessment.
-/
namespace LeanLeggi.Codice.Adempimenti.ParteB
open LeanLeggi.Codice

/-! ## Art. 306 -/

/-- Formalities subject to mortgage/cadastral tax. -/
inductive Formalita
  | trasferimentoImmobili | dirittiRealiGodimento | certificatoSuccessione | altraFormalitaIpotecaria | nessuna
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 306 1
Agenzia offices are competent for cadastral and mortgage tax on property
transfers, rights of enjoyment and succession certificates, and for
mortgage tax on other formalities. Returns (cadastral tax?, mortgage tax?). -/
def competenzaIpoCatastale : Formalita → Bool × Bool
  | .trasferimentoImmobili | .dirittiRealiGodimento | .certificatoSuccessione => (true, true)
  | .altraFormalitaIpotecaria => (false, true)
  | .nessuna => (false, false)

/-! ## Art. 307 -/

/-- @fonte tu_adempimenti 307 1
Unless provided in this section, registration and succession tax rules
apply to assessment, penalties, collection and limitation.
@parziale renvoi -/
def regoleSussidiarieIpoCat : List String := ["imposta di registro", "imposta sulle successioni e donazioni"]

/-- @fonte tu_adempimenti 307 2
@fonte tu_adempimenti 307 4
Mortgage tax is collected when the formality is requested (save art. 118
c. 1 TU registro, self-liquidation in successions); payment cannot be
deferred. -/
def momentoRiscossioneIpotecaria (richiestaFormalita : Data) (autoliquidazioneArt118 : Bool) : Option Data :=
  if autoliquidazioneArt118 then none else some richiestaFormalita

def dilazioneIpoCatastale : Bool := false

/-- @fonte tu_adempimenti 307 3
In liquidating succession tax, offices correct heirs' errors in the art. 118
c. 1 self-liquidation and liquidate any shortfall under art. 112. -/
def maggioreIpoCatAutoliquidata (dovuta versata : Euro) : Euro := max 0 (dovuta - versata)

/-- @fonte tu_adempimenti 307 5
Default interest: 3.50% per year on sums due to the State; 1.00% per
completed semester on refunds. -/
def interessiDovuti (somma : Euro) (giorni : Nat) : Euro := somma * 350 * giorni / (10000 * 365)
def interessiRimborso (somma : Euro) (semestriCompiuti : Nat) : Euro := pct somma semestriCompiuti 100

theorem interessi_anno : interessiDovuti 100000 365 = 3500 := by decide

/-! ## Art. 308 — Decadenza -/

/-- @fonte tu_adempimenti 308 1
Taxes are claimed «entro gli stessi termini di decadenza stabiliti in
materia di imposta di registro o di imposta sulle successioni e donazioni»:
the term is the one of the underlying tax (input). -/
def termineIpoCatC1 (termineRegistroOSuccessione : Data) : Data := termineRegistroOSuccessione

/-- @fonte tu_adempimenti 308 2
«a pena di decadenza», within three years of the formality or five years
from the deadline by which it should have been requested; lapse does not
exempt a later requested formality. (Overlaps c. 1: same subject.) -/
def termineIpoCatastale (eseguita : Option Data) (scadenzaRichiesta : Data) : Data :=
  match eseguita with
  | some d => d.addAnni 3
  | none => scadenzaRichiesta.addAnni 5

/-- @fonte tu_adempimenti 308 3
Penalties within the assessment term of the tax or, if none is due, five
years from the violation. -/
def termineSanzioniIpoCat (termineImposta : Option Data) (violazione : Data) : Data :=
  termineImposta.getD (violazione.addAnni 5)

/-- @fonte tu_adempimenti 308 4
State privileges for these taxes lapse five years after registration or the
(due) formality or transfer. -/
def estinzionePrivilegio (registrazioneOFormalita : Data) : Data := registrazioneOFormalita.addAnni 5

/-- @fonte tu_adempimenti 308 5
Refund of undue taxes and penalties within three years of payment or, if
later, of when the right arose. -/
def termineRimborsoIpoCat (pagamento sortoDiritto : Data) : Data :=
  (if Data.lt pagamento sortoDiritto then sortoDiritto else pagamento).addAnni 3

/-! ## Art. 309 — Successioni: rettifica -/

/-- @fonte tu_adempimenti 309 1
For incomplete or untruthful succession returns, rectification and
liquidation of the higher tax with interest at 2.50% per completed semester
from the day after the art. 120 c. 1 deadline. -/
def interessiSuccessione (maggiore : Euro) (semestriCompiuti : Nat) : Euro :=
  maggiore * 250 * semestriCompiuti / 10000

/-- Contents of a succession rectification notice. -/
structure AvvisoSuccessione where
  beniNonDichiaratiConValore : Bool
  donazioniAnteriori : Bool
  criteriArt99_104 : Bool
  passivitaContestateConProve : Bool
  aliquoteECalcolo : Bool
  elementiCommi4e5 : Bool
  motivazioneEAllegati : Bool

/-- @fonte tu_adempimenti 309 2
@fonte tu_adempimenti 309 3
Required contents (undeclared goods and values, prior gifts, valuation
criteria, contested liabilities with contrary evidence, rates and
calculation, the elements used under cc. 4–5); reasons in fact and law and
attached acts, otherwise «annullabile». -/
def avvisoSuccessioneValido (a : AvvisoSuccessione) : Bool :=
  a.beniNonDichiaratiConValore && a.donazioniAnteriori && a.criteriArt99_104 &&
  a.passivitaContestateConProve && a.aliquoteECalcolo && a.elementiCommi4e5 && a.motivazioneEAllegati

/-- @fonte tu_adempimenti 309 4
Property value from transfers and court valuations of the same or similar
properties within three years before the opening of the succession, net
income capitalised, or other elements (also from municipalities). -/
def elementiValoreSuccessione (apertura : Data) (e : ElementiValore) : List Euro := elementiAmmessi apertura e

/-- @fonte tu_adempimenti 309 5
For businesses and unlisted shares (art. 101 c. 1 b)) the office may use
other tax assessments and art. 161 accesses.
@parziale control instruments only -/
def strumentiAziendeSuccessione : List String := ["accertamenti altre imposte", "accessi art. 161"]

/-- @fonte tu_adempimenti 309 6 a
@fonte tu_adempimenti 309 6 b
@fonte tu_adempimenti 309 6 c
@fonte tu_adempimenti 309 6 d
@fonte tu_adempimenti 309 6 e
@fonte tu_adempimenti 309 6 f
@fonte tu_adempimenti 309 7
@fonte tu_adempimenti 309 8
@fonte tu_adempimenti 309 11
No rectification of properties with cadastral income declared at not less
than the cadastral value (same multipliers as art. 299, updated by the DM
for successions opened from the fifteenth day after publication), nor of
bare ownership/rights on that basis (art. 99), except building land. -/
def successioneEsenteRettifica (c : ClasseCatastale) (renditaRivalutata dichiarato : Euro)
    (edificabile : Bool) (dm : Option (Data × Int)) (apertura : Data) : Bool :=
  !edificabile && dichiarato ≥ renditaRivalutata * moltiplicatoreVigente c dm apertura / 100

/-- Facts for buildings not yet registered (c. 9). -/
structure FabbricatoNonIscritto where
  volontaManifestata : Bool              -- a)
  istanzaRenditaConVoltura : Bool        -- b)
  ricevutaEntro60Giorni : Bool           -- c)

/-- @fonte tu_adempimenti 309 9
For buildings declared but not yet registered, cc. 6–8 apply if a) the
choice is stated, b) a rendita application accompanies the transfer
request, c) the receipt is filed within sixty days (peremptory). If the
declared value is below 100 times the rendita later attributed, the higher
tax is liquidated (interest, no penalties). Returns (safe harbour applies,
additional tax). -/
def fabbricatoNonIscritto (f : FabbricatoNonIscritto) (dichiarato renditaAttribuita : Euro) (aliquotaPct : Int) :
    Bool × Euro :=
  let ok := f.volontaManifestata && f.istanzaRenditaConVoltura && f.ricevutaEntro60Giorni
  let soglia := 100 * renditaAttribuita
  (ok, if ok && dichiarato < soglia then pct (soglia - dichiarato) aliquotaPct 100 else 0)

/-- @fonte tu_adempimenti 309 10
cc. 6–8 also apply to urban units declared under the DOCFA procedure, on the
proposed rendita, if the choice is stated in the succession return. -/
def docfaAmmesso (volontaManifestata : Bool) : Bool := volontaManifestata

/-- @fonte tu_adempimenti 309 12
Value differences on goods of artt. 101 c. 1 b), d) and 104 of evident
small relevance are disregarded. -/
def differenzaRilevante (scarsaRilevanzaEvidente : Bool) (differenza : Euro) : Euro :=
  if scarsaRilevanzaEvidente then 0 else differenza

/-! ## Art. 310 — Accertamento d'ufficio successioni -/

/-- @fonte tu_adempimenti 310 1
@fonte tu_adempimenti 310 5
For an omitted succession return (including returns deemed omitted under
artt. 113 c. 9 and 117 c. 1), the office assesses the estate on any data
and liquidates the tax plus interest (2.5% per semester) from the filing
deadline; also for omitted substitute or supplementary returns. -/
def liquidazioneOmessaSuccessione (imposta : Euro) (semestri : Nat) : Euro :=
  imposta + interessiSuccessione imposta semestri

/-- @fonte tu_adempimenti 310 2
@fonte tu_adempimenti 310 3
The notice states the persons called to the inheritance, goods and values
with criteria, rates and calculation; reasons and attached acts, otherwise
«annullabile». -/
def avvisoOmessaValido (chiamati beniValoriCriteri aliquote motivazione : Bool) : Bool :=
  chiamati && beniValoriCriteri && aliquote && motivazione

/-- @fonte tu_adempimenti 310 4
Deductible liabilities and reductions can be proved within six months of
notification. -/
def terminePassivita (notifica : Data) : Data := notifica.addMesi 6

/-! ## Art. 311 — Poteri -/

/-- Powers of the office (c. 1 a)–e)). -/
inductive PotereSuccessioni
  | invitoDocumentiOComparizione | questionari | richiestaPubbliciUfficiali
  | provaSimulazionePassivita | provaFattiAtti
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 311 1 a
@fonte tu_adempimenti 311 1 b
@fonte tu_adempimenti 311 1 c
@fonte tu_adempimenti 311 1 d
@fonte tu_adempimenti 311 1 e
The office may invite (stating reasons), send questionnaires, ask public
officials (who must answer), and prove simulation or the existence/absence
of facts also by grave, precise and concordant presumptions. -/
def esercizioPotere (p : PotereSuccessioni) (motivoIndicato presunzioniGPC : Bool) : Bool :=
  match p with
  | .invitoDocumentiOComparizione => motivoIndicato
  | .provaSimulazionePassivita | .provaFattiAtti => presunzioniGPC
  | _ => true

/-- @fonte tu_adempimenti 311 2
Bank supervisors check, on the Agenzia's request, the certifications of
art. 108 c. 2 TU registro. -/
def controlloCertificazioni (richiestaAgenzia : Bool) : Bool := richiestaAgenzia

/-! ## Art. 312 — Liberalità indirette -/

/-- @fonte tu_adempimenti 312 1
Indirect gifts (other than those excluded by artt. 742, 770 c. 2, 783 c.c.,
donations and foreign gift deeds for residents) can be assessed only when
they result from the person's own statements in tax proceedings. -/
def liberalitaAccertabile (esclusaCC : Bool) (dichiarazioneInteressato : Bool) : Bool :=
  !esclusaCC && dichiarazioneInteressato

/-- @fonte tu_adempimenti 312 2
@fonte tu_adempimenti 312 3
Assessed indirect gifts: 8% (art. 133 c. 1 d)) on the part above any
allowance; if voluntarily registered, the ordinary rates and allowances of
art. 133 c. 1 apply (given as a parameter). -/
def impostaLiberalita (valore franchigia : Euro) (registrataVolontariamente : Bool) (aliquotaOrdinariaPct : Int) : Euro :=
  pct (max 0 (valore - franchigia)) (if registrataVolontariamente then aliquotaOrdinariaPct else 8) 100

/-! ## Art. 313 -/

/-- @fonte tu_adempimenti 313 1
For gift tax (artt. 133–134 TU registro and art. 312) the registration-tax
rules of Part I apply to liquidation, value rectification, omitted
registration, collection, refunds, third-party duties and penalties, unless
Part III or art. 309 cc. 5 and 12 provide otherwise.
@parziale renvoi -/
def regolaDonazioni (disciplinaSpecifica : Option String) : String :=
  disciplinaSpecifica.getD "imposta di registro, parte I TU 123/2025"

end LeanLeggi.Codice.Adempimenti.ParteB
