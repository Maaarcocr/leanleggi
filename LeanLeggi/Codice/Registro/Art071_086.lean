import LeanLeggi.Codice.Registro.Art044_070
/-!
# TU imposta di registro, Parte II: imposte ipotecaria e catastale (artt. 71–86)
-/
namespace LeanLeggi.Codice.Registro
open LeanLeggi.Codice

/-! ## Art. 71 — Oggetto dell'imposta ipotecaria -/

/-- Formalities in the real-estate registers. -/
inductive FormalitaIpotecaria | trascrizione | iscrizione | rinnovazione | annotazione
  deriving DecidableEq, Repr

/-- @fonte tu_registro 71 1
Transcriptions, inscriptions, renewals and annotations in the public real-estate
registers «sono soggette alla imposta ipotecaria» per this title and the
tariff in allegato 2 (rate/measure an input). -/
def impostaIpotecaria (esente : Bool) (base : Euro) (misuraTariffa : Misura) : Euro :=
  if esente then 0 else importoMisura base misuraTariffa

/-- @fonte tu_registro 71 2
Not taxed: formalities in the State's interest, and those on the transfers of
art. 89, save its c. 3. -/
def esenteIpotecaria (interesseStato trasferimentoArt89 salvoArt89c3 : Bool) : Bool :=
  interesseStato || (trasferimentoArt89 && !salvoArt89c3)

/-! ## Art. 72 — Base per le trascrizioni -/

/-- @fonte tu_registro 72 1
The proportional tax on transcriptions uses the base determined for
registration or succession/gift tax. -/
def baseTrascrizione (baseRegistroOSuccessione : Euro) : Euro := baseRegistroOSuccessione

/-- @fonte tu_registro 72 2
If the act or succession is exempt or at fixed tax, the base is still
determined under the rules of those taxes. -/
def baseTrascrizioneEsente (baseSecondoRegoleRegistroOSuccessione : Euro) : Euro :=
  baseSecondoRegoleRegistroOSuccessione

/-- @fonte tu_registro 72 3
Transcription of preliminary contracts (art. 2645-bis c.c.): fixed tax. -/
def misuraTrascrizione (preliminare : Bool) (fissa : Euro) (aliquota : Aliquota) : Misura :=
  if preliminare then .fissa fissa else .proporzionale aliquota

/-! ## Art. 73 — Base per le iscrizioni -/

/-- @fonte tu_registro 73 1
Inscriptions, renewals and annotations: the secured credit including interest
and accessories; if interest is only given as a rate, the years to which the
inscription extends by law are cumulated. -/
def baseIscrizione (capitale accessori : Euro) (interessi : Option Euro) (saggio : Aliquota)
    (annualitaDiLegge : Nat) : Euro :=
  capitale + accessori + interessi.getD (applica capitale saggio * annualitaDiLegge)

/-- @fonte tu_registro 73 2
Mortgage securing an annuity or pension: base under the registration rules
(art. 50). -/
def baseIscrizioneRendita (valoreArt50 : Euro) : Euro := valoreArt50

/-- @fonte tu_registro 73 3
Annotation for restriction of a mortgage: «minor valore tra quello del credito
garantito e quello degli immobili … liberati». -/
def baseRestrizione (creditoGarantito valoreLiberato : Euro) : Euro := min creditoGarantito valoreLiberato

/-! ## Art. 74 — Più formalità -/

/-- @fonte tu_registro 74 1
Several inscriptions or renewals for the same credit and act: only one at the
proportional rate, the others at the fixed tax. Returns total tax. -/
def impostaPiuFormalita (n : Nat) (proporzionale fissa : Euro) : Euro :=
  if n == 0 then 0 else proporzionale + fissa * (n - 1 : Nat)

/-- @fonte tu_registro 74 2
In several offices: at the office where the proportional tax is paid, as many
copies of the notes as other offices; certified copies returned to the
applicant, or notarially authenticated copies filed directly. Returns the
number of extra copies. -/
def copieNecessarie (uffici : Nat) : Nat := uffici - 1

/-- @fonte tu_registro 74 3
Cc. 1–2 apply also to annotations at proportional tax. -/
def applicabileAdAnnotazioni (f : FormalitaIpotecaria) (proporzionale : Bool) : Bool :=
  f == .iscrizione || f == .rinnovazione || (f == .annotazione && proporzionale)

/-! ## Art. 75 — Certificato di successione -/

/-- @fonte tu_registro 75 1
For any succession including immovables or real rights on them, whatever the
value, the office drafts the certificate of succession and requests its
transcription (notes in two copies) at the expense of those liable for
succession tax. -/
def certificatoRichiesto (comprendeImmobili : Bool) : Bool := comprendeImmobili

/-- @fonte tu_registro 75 2
The transcription is only for this title and «non costituisce trascrizione
degli acquisti a causa di morte». -/
def valeComeTrascrizioneAcquisto (_certificato : Bool) : Bool := false

/-! ## Art. 76 — Termini per la trascrizione -/

/-- Who must request transcription. -/
inductive RichiedenteTrascrizione | notaio | cancelliere | ufficioSuccessione
  deriving DecidableEq, Repr

/-- @fonte tu_registro 76 1
Notaries and other public officials: «nel termine di trenta giorni dalla data
dell'atto o del deposito». -/
def termineTrascrizione : RichiedenteTrascrizione → Nat
  | .notaio => 30
  | .cancelliere => 120
  | .ufficioSuccessione => 60

/-- @fonte tu_registro 76 2
Clerks: «entro il termine di centoventi giorni dalla data dell'atto o del
provvedimento ovvero della sua pubblicazione, se questa e' prescritta». -/
def decorrenzaCancelliere (data : Giorno) (pubblicazione : Option Giorno) : Giorno := pubblicazione.getD data

/-- @fonte tu_registro 76 3
Certificate of succession: within sixty days of filing the declaration,
stating the payment of the mortgage tax. -/
theorem termineCertificato : termineTrascrizione .ufficioSuccessione = 60 := rfl

/-! ## Art. 77 — Annotazioni -/

/-- @fonte tu_registro 77 1
Annotations under artt. 2654, 2655, 2896 c.c. are requested by the parties,
their attorneys or the notaries «entro il termine di trenta giorni» from the
act, the publication of the judgment or the decree. -/
def annotazioneTempestiva (dataRilevante richiesta : Giorno) : Bool := entro dataRilevante 30 richiesta

/-! ## Art. 78 — Privilegio -/

/-- @fonte tu_registro 78 1
The State's credit for mortgage tax on inscriptions etc. has a privilege on
the immovable and also on the secured credit, «con preferenza rispetto a ogni
ragione su di esso spettante a terzi». -/
def oggettiPrivilegio : List String := ["immobile", "credito garantito"]

def prevaleSuTerzi : Bool := true

/-! ## Art. 79 — Imposta catastale -/

/-- Kinds of act behind a cadastral transfer (art. 79 c. 2). -/
structure FattiVoltura where
  interesseStato : Bool := false
  trasferimentoArt89 : Bool := false
  salvoArt89c3 : Bool := false
  /-- act not transferring immovables nor creating/transferring real rights on them -/
  nonTraslativo : Bool := false
  soggettoIva : Bool := false
  /-- c. 1: business immovables (TU IVA art. 37 c. 1 l)): proportional tax
  «ancorche' soggetti all'imposta sul valore aggiunto» -/
  immobileStrumentale : Bool := false
  fusioneScissioneConferimentoAzienda : Bool := false
  /-- regularization of a de facto company from inherited business, registered
  within one year of the opening of succession -/
  regolarizzazioneSocietaDiFattoEntroAnno : Bool := false

/-- @fonte tu_registro 79 1
Cadastral transfers: «imposta del 10 per mille sul valore» determined under
art. 72, also for business immovables subject to IVA (TU IVA art. 37 c. 1 l));
tariff allegato 1 parte I art. 1 c. 3 remains applicable. -/
def aliquotaCatastale : Aliquota := (10, 1000)

/-- @fonte tu_registro 79 2
Fixed tax of 200 euro for transfers from non-transferring acts, IVA acts,
mergers, demergers, contributions of businesses, and regularizations of de
facto companies from inherited businesses registered within a year. -/
def misuraFissaCatastale : Euro := 20000

/-- @fonte tu_registro 79 3
No tax on transfers in the State's interest or for art. 89 transfers (save its
c. 3). -/
def impostaCatastale (f : FattiVoltura) (valore : Euro) : Euro :=
  if f.interesseStato || (f.trasferimentoArt89 && !f.salvoArt89c3) then 0
  else if f.nonTraslativo || (f.soggettoIva && !f.immobileStrumentale)
          || f.fusioneScissioneConferimentoAzienda
          || f.regolarizzazioneSocietaDiFattoEntroAnno then misuraFissaCatastale
  else applica valore aliquotaCatastale

theorem catastale1pc : impostaCatastale {} 10000000 = 100000 := by decide

/-- C. 1: a business immovable subject to IVA still bears the 10 per mille. -/
theorem catastaleStrumentaleIva :
    impostaCatastale { soggettoIva := true, immobileStrumentale := true } 10000000 = 100000 := by decide

/-! ## Art. 80 — Obbligati -/

/-- @fonte tu_registro 80 1
Liable for mortgage and cadastral taxes: those requesting the formalities or
transfers and the public officials liable for registration or succession tax
on the acts. -/
def obbligatiIpoCatastali : List String := ["richiedente", "pubblico ufficiale obbligato"]

/-- @fonte tu_registro 80 2
Also jointly liable: those in whose interest it was requested, the debtors
against whom the mortgage is inscribed or renewed, and the finance-lease
user. -/
def solidaliIpoCatastali (iscrizioneORinnovazione leasing : Bool) : List String :=
  ["interessato"] ++ (if iscrizioneORinnovazione then ["debitore ipotecario"] else [])
    ++ (if leasing then ["utilizzatore leasing"] else [])

/-! ## Art. 81 — Prova del pagamento -/

/-- Ways of proving payment. -/
inductive ProvaPagamento
  /-- c. 2: sums in words and figures on the certificate and the retained note -/
  | certificazioneUfficio
  /-- c. 3: copy withdrawn by the office applying the fixed tax (art. 74 c. 2) -/
  | copiaArt74
  /-- c. 4: annotation on acts, judgments, denunce and receipts -/
  | annotazioneSuAtti
  deriving DecidableEq, Repr

/-- @fonte tu_registro 81 1
Proof of payment «puo' essere data solo nei modi stabiliti nei commi 2, 3 e
4». -/
def provaValida (p : Option ProvaPagamento) : Bool := p.isSome

/-- @fonte tu_registro 81 2
The office states the sums paid, in words and figures, on the certificate of
the formality and on the note it keeps. -/
structure Certificazione where
  sommaInLettere : String
  sommaInCifre : Euro

/-- @fonte tu_registro 81 3
Art. 74 c. 2 case: the office applying the fixed tax withdraws the copy; if
mechanized, the certificate states the presentation number (art. 2678 c.c.)
instead of the register numbers. -/
def riferimentoCertificazione (meccanizzato : Bool) : String :=
  if meccanizzato then "numero di presentazione" else "numeri registro generale e particolare"

/-- @fonte tu_registro 81 4
Taxes paid directly by heirs and legatees are annotated separately on acts,
judgments, denunce, receipts and copies of registered titles. -/
def annotazioneSeparata (versataDaEredi : Bool) : Bool := versataDaEredi

/-! ## Art. 82 — Formalità senza previo pagamento -/

/-- @fonte tu_registro 82 1
May be done without prior payment: a) inscriptions, renewals and annotations
requested by the public prosecutor for private parties, or by officials or
private parties under a legal duty; b) formalities and transfers requested
by State administrations when costs fall on others. -/
def senzaPrevioPagamento (richiestaPMOObbligoLegale amministrazioneStatoSpeseAltrui : Bool) : Bool :=
  richiestaPMOObbligoLegale || amministrazioneStatoSpeseAltrui

/-- @fonte tu_registro 82 2
The office states the tax due on the art. 81 documents and collects it. -/
def daRiscuotere (senzaPagamento : Bool) (imposta : Euro) : Euro := if senzaPagamento then imposta else 0

/-! ## Art. 83 — Formalità a debito -/

/-- Cases of art. 83 c. 1. -/
inductive CasoPrenotazione
  | a_sequestroConservativo316 | b_art74GiustiziaTributaria | c_attiCancellieri
  | d_procedimentiCiviliStatoPatrocinio | e_procedureConcorsuali
  deriving DecidableEq, Repr

/-- @fonte tu_registro 83 1
Done with tax booked on credit, subject to recovery under the relevant
laws: a)–e). -/
def prenotataADebito (c : Option CasoPrenotazione) : Bool := c.isSome

/-- @fonte tu_registro 83 2
In cases a) and b) the booked tax is collected «in ragione della somma che
risulta definitivamente dovuta». -/
def recuperoPrenotata (c : CasoPrenotazione) (prenotata definitivamenteDovuta : Euro) : Euro :=
  match c with
  | .a_sequestroConservativo316 | .b_art74GiustiziaTributaria => definitivamenteDovuta
  | _ => prenotata

/-- @fonte tu_registro 83 3
Case c): the office notifies an avviso inviting payment «entro il termine di
sessanta giorni», after which it collects under art. 82. -/
def scadenzaAvvisoArt83 (notifica : Giorno) : Giorno := notifica + 60

/-! ## Art. 84 — Minimo e arrotondamento -/

/-- @fonte tu_registro 84 1
Proportional mortgage and cadastral taxes «non possono essere inferiori alla
misura fissa» and are rounded to the euro (down below 50 cents, else up). -/
def impostaIpoCatastaleFinale (calcolata misuraFissa : Euro) : Euro :=
  max (arrotondaEuro calcolata) misuraFissa

/-! ## Art. 85 — Tasse ipotecarie e catastali -/

/-- @fonte tu_registro 85 1
For the services in the allegato 2 table, the fees there are due, except for
operations in the interest of the State or of the public administrations of
D.Lgs. 165/2001 art. 1 c. 2. -/
def tassaServizio (tassaTabella : Euro) (interessePA : Bool) : Euro :=
  if interessePA then 0 else tassaTabella

/-! ## Art. 86 — Libri fondiari -/

/-- @fonte tu_registro 86 1
R.D. 499/1929 rules remain in force for formalities on immovables in the
territories it covers.
@parziale pure saving clause for an external regime -/
def regimeTavolare (territorioRD499 : Bool) : Bool := territorioRD499

/-- @fonte tu_registro 86 2
In the land-register territories, cancellation of usufruct, use or habitation
of deceased persons is exempt from mortgage tax, for applications received
after 1 January 2025 concerning holders deceased from that date. Dates as
(year, month, day). -/
def esenteCancellazioneTavolare (territorioRD499 : Bool) (domanda decesso : Nat × Nat × Nat) : Bool :=
  let gt (a b : Nat × Nat × Nat) := a.1 * 10000 + a.2.1 * 100 + a.2.2 > b.1 * 10000 + b.2.1 * 100 + b.2.2
  let ge (a b : Nat × Nat × Nat) := a.1 * 10000 + a.2.1 * 100 + a.2.2 ≥ b.1 * 10000 + b.2.1 * 100 + b.2.2
  territorioRD499 && gt domanda (2025, 1, 1) && ge decesso (2025, 1, 1)

end LeanLeggi.Codice.Registro
