import LeanLeggi.Codice.Registro.Allegato1
import LeanLeggi.Codice.Registro.Art071_086
/-!
# TU imposta di registro — Allegato 2: imposte ipotecaria e catastale

Two parts: the tariff of the imposta ipotecaria (artt. 1–15, with their notes)
and the «Tabella delle tasse per i servizi ipotecari e catastali» (as replaced
by D.Lgs. 139/2024). Money in euro cents.

Wiring: TU art. 71 c. 1 (`impostaIpotecariaVoce`), art. 72 c. 3, art. 74,
art. 84 and art. 85 (`tassaServizioVoce`).
-/
namespace LeanLeggi.Codice.Registro.Allegati
open LeanLeggi.Codice LeanLeggi.Codice.Registro

/-! ## Tariffa -/

/-- One article of the allegato 2 tariff, with the facts its note needs. -/
inductive VoceTariffa2
  /-- 1 transfers of immovables / real rights and certificates of succession;
  `soggettoIva`: transfer subject to IVA; `primaCasaSuccessioneDonazione`:
  house (not A1/A8/A9) by succession or gift with the prima casa conditions
  in at least one beneficiary -/
  | t1 (soggettoIva primaCasaSuccessioneDonazione : Bool)
  /-- 2 business immovables (TU IVA art. 37 c. 1 l)), even subject to IVA -/
  | t2
  /-- 3 onerous acts for regions, provinces, comuni, other territorial
  entities and their consortia, other public entities if by law;
  `registroProporzionaleArt1`: subject to the proportional registro tax of
  allegato 1 parte I art. 1 -/
  | t3 (registroProporzionaleArt1 : Bool)
  | t4
  /-- 5 non-transferring acts, preliminaries, building rights, mergers,
  demergers, business contributions, regularizations of de facto companies
  from inherited businesses; `regolarizzazioneOltreUnAnno`: regularization
  registered after one year from the opening of the succession -/
  | t5 (regolarizzazioneOltreUnAnno : Bool)
  | t6
  /-- 7 inscriptions and renewals -/
  | t7 (rinnovazione : Bool)
  | t8
  | t9
  | t10
  | t11
  | t12
  | t13
  | t14
  | t15
  deriving DecidableEq, Repr

/-- @fonte tu_registro all.2 tariffa.1
@fonte tu_registro all.2 tariffa.2
@fonte tu_registro all.2 tariffa.3
@fonte tu_registro all.2 tariffa.4
@fonte tu_registro all.2 tariffa.5
@fonte tu_registro all.2 tariffa.6
@fonte tu_registro all.2 tariffa.7
@fonte tu_registro all.2 tariffa.8
@fonte tu_registro all.2 tariffa.9
@fonte tu_registro all.2 tariffa.10
@fonte tu_registro all.2 tariffa.11
@fonte tu_registro all.2 tariffa.12
@fonte tu_registro all.2 tariffa.15
Measure of the imposta ipotecaria per article:
1 «Trascrizioni di atti e sentenze che importano trasferimento di proprieta' di
beni immobili …» «2 per cento»; note: «L'imposta si applica nella misura fissa
di euro 200,00 per i trasferimenti soggetti all'imposta sul valore aggiunto.
Le imposte ipotecaria e catastale sono applicate nella misura fissa di euro
200 per i trasferimenti della proprieta' di case di abitazione, a eccezione di
quelle di categoria catastale A1, A8 e A9 … derivanti da successioni o
donazioni, quando … sussistano i requisiti … in materia di acquisto della
prima abitazione»;
2 business immovables «3 per cento»;
3 onerous acts for regions, provinces and comuni «euro 200,00»; note: for
those «soggetti ad imposta proporzionale di registro di cui all'articolo 1
della tariffa, parte I … nella misura fissa di 50 euro ciascuna»;
4 confirmation or correction of an art. 1 transcription «euro 200,00»;
5 non-transferring acts etc. «euro 200,00»; note: «Se gli atti di
regolarizzazione … sono registrati dopo un anno dall'apertura della
successione si applica l'imposta proporzionale indicata all'articolo 1»;
6 acts of artt. 484 and 2648 c.c. «euro 200,00»;
7 «Iscrizioni e rinnovazioni» «2 per cento»; note: «Se trattasi di
rinnovazione l'aliquota e' ridotta a meta'»;
8 inscriptions for confirmation or correction «euro 200,00»;
9 inscriptions repeating another for the same credit and act, the
proportional tax paid «euro 200,00»;
10 annotations for subrogation, credit transfers, pledge on the credit,
extension of the guarantee «2 per cento»;
11 postponement or assignment of priority «0,50 per cento»;
12 annotations of artt. 10–11 repeating another «euro 200,00»;
15 «Qualunque altra annotazione non specificamente contemplata» «euro
200,00». (Artt. 13–14 see their own declarations.) -/
def misuraIpotecaria : VoceTariffa2 → Misura
  | .t1 iva primaCasa => if iva || primaCasa then .fissa (euro 200) else .proporzionale (2, 100)
  | .t2 => .proporzionale (3, 100)
  | .t3 art1 => if art1 then .fissa (euro 50) else .fissa (euro 200)
  | .t4 => .fissa (euro 200)
  | .t5 oltre => if oltre then .proporzionale (2, 100) else .fissa (euro 200)
  | .t6 => .fissa (euro 200)
  | .t7 rinnovazione => if rinnovazione then .proporzionale (1, 100) else .proporzionale (2, 100)
  | .t8 | .t9 => .fissa (euro 200)
  | .t10 => .proporzionale (2, 100)
  | .t11 => .proporzionale (5, 1000)
  | .t12 => .fissa (euro 200)
  | .t13 | .t14 => .proporzionale (5, 1000)
  | .t15 => .fissa (euro 200)

/-- @fonte tu_registro all.2 tariffa.13
«Annotazioni per restrizione di ipoteca» «0,50 per cento»; note: «L'imposta si
applica, fino a concorrenza della somma garantita da ipoteca, sul valore degli
immobili liberati risultante dall'atto di consenso o da dichiararsi dal
richiedente nella domanda». -/
def impostaRestrizione (sommaGarantita valoreLiberato : Euro) : Euro :=
  importoMisura (min sommaGarantita valoreLiberato) (misuraIpotecaria .t13)

/-- @fonte tu_registro all.2 tariffa.14
«Annotazioni per cancellazione o riduzione di ipoteca o pegno» «0,50 per
cento»; note: «L'imposta si applica sull'importo della somma per cui la
formalita' e' chiesta. Dall'imposta dovuta deve essere dedotta l'imposta
proporzionale che sia stata eventualmente pagata per la restrizione.» -/
def impostaCancellazione (somma pagataPerRestrizione : Euro) : Euro :=
  max 0 (importoMisura somma (misuraIpotecaria .t14) - pagataPerRestrizione)

/-- The catastale tax in the prima casa succession/gift case of art. 1's note
(«Le imposte ipotecaria e catastale sono applicate nella misura fissa di euro
200»). -/
def catastalePrimaCasaSuccessione : Misura := .fissa (euro 200)

/-! ## Tabella delle tasse per i servizi ipotecari e catastali -/

/-- A service of the tabella, with the quantities and facts its note needs. -/
inductive ServizioIpoCatastale
  /-- 1.1 per nota; `daSuccessione`: formality based on a succession return -/
  | s1_1 (daSuccessione : Bool)
  | s1_2
  /-- 2.1 per name/unit/joint request; `nazionale`: request on the national scope -/
  | s2_1 (nazionale : Bool)
  /-- 2.2 per nota; `titolo`: consultation of the title -/
  | s2_2 (titolo : Bool)
  | s2_3
  | s2_4 (soggetti : Nat)
  /-- 3.1.1 per certificate; a family (parents and children, spouses, civil
  partners, cohabitants) pays once -/
  | s3_1_1
  | s3_1_2 (note : Nat)
  | s3_2
  | s4_1
  | s4_2
  | s5_1
  | s5_1_1
  /-- 6.1; `finiLavoroPrevidenzaIstruzione`: certificate asked by private
  persons for labour, social-security or education law purposes -/
  | s6_1 (finiLavoroPrevidenzaIstruzione : Bool)
  | s7_1
  | s7_2
  | s7_3
  | s7_4
  deriving DecidableEq, Repr

/-- @fonte tu_registro all.2 tasse.1.1
@fonte tu_registro all.2 tasse.1.2
@fonte tu_registro all.2 tasse.2.1
@fonte tu_registro all.2 tasse.2.2
@fonte tu_registro all.2 tasse.2.3
@fonte tu_registro all.2 tasse.2.4
@fonte tu_registro all.2 tasse.3.1.1
@fonte tu_registro all.2 tasse.3.1.2
@fonte tu_registro all.2 tasse.3.2
@fonte tu_registro all.2 tasse.4.1
@fonte tu_registro all.2 tasse.4.2
@fonte tu_registro all.2 tasse.5.1
@fonte tu_registro all.2 tasse.5.1.1
@fonte tu_registro all.2 tasse.6.1
@fonte tu_registro all.2 tasse.7.1
@fonte tu_registro all.2 tasse.7.2
@fonte tu_registro all.2 tasse.7.3
@fonte tu_registro all.2 tasse.7.4
Fees, in euro: 1.1 per nota of transcription, inscription or annotation 35,00
(«Per ogni richiesta di formalita' ipotecaria in base alla dichiarazione di
successione l'importo e' aumentato di 30 euro»); 1.2 formality also valid as
voltura, on top of 1.1, 55,00; 2.1 inspection per name, unit or joint request
8,00 («l'importo e' triplicato se la richiesta e' effettuata in ambito
nazionale»); 2.2 per nota 5,00 («Per la consultazione del titolo l'importo e'
raddoppiato»); 2.3 «Tentativo di accesso non produttivo» 0,20; 2.4 list of
subjects of a day, per subject 0,20; 3.1.1 certificate on one person 30,00
(«Se il certificato riguarda cumulativamente il padre, la madre e i figli …
l'importo e' dovuto una volta sola»); 3.1.2 per nota examined «fino a un
massimo di 1.000 note» 3,00; 3.2 copy per nota or title 10,00; 4.1 Anagrafe
Immobiliare Integrata consultation 5,00; 4.2 attestation 20,00; 5.1 paper
documents 5,00; 5.1.1 consultation of the census base and map 3,00; 6.1
certificate, attestation, copy or extract 30,00 («ridotto alla meta'» for
private persons' certificates for labour, social-security and education law);
7.1 per voltura request 70,00; 7.2 per voltura from a telematic act in
libro fondiario territories 70,00; 7.3 per unit in the Catasto Fabbricati
70,00; 7.4 «per ogni tipo» 70,00.
The 3.1.2 cap is read as: notes beyond the 1,000th are not charged. -/
def tassaServizioIpoCatastale : ServizioIpoCatastale → Euro
  | .s1_1 succ => 3500 + (if succ then 3000 else 0)
  | .s1_2 => 5500
  | .s2_1 naz => if naz then 3 * 800 else 800
  | .s2_2 titolo => if titolo then 2 * 500 else 500
  | .s2_3 => 20
  | .s2_4 n => 20 * n
  | .s3_1_1 => 3000
  | .s3_1_2 n => 300 * min n 1000
  | .s3_2 => 1000
  | .s4_1 => 500
  | .s4_2 => 2000
  | .s5_1 => 500
  | .s5_1_1 => 300
  | .s6_1 ridotto => if ridotto then 3000 / 2 else 3000
  | .s7_1 | .s7_2 | .s7_3 | .s7_4 => 7000

/-- Inspections (ispezioni ipotecarie), number 2 of the tabella. -/
def ispezioneIpotecaria : ServizioIpoCatastale → Bool
  | .s2_1 _ | .s2_2 _ | .s2_3 | .s2_4 _ => true
  | _ => false

/-- @fonte tu_registro all.2 tasse.notaFinale
«Gli importi delle ispezioni ipotecarie sono ridotti del 20 per cento per le
richieste effettuate per via telematica.» -/
def tassaServizioEffettiva (s : ServizioIpoCatastale) (telematica : Bool) : Euro :=
  let t := tassaServizioIpoCatastale s
  if telematica && ispezioneIpotecaria s then t - pct t 20 100 else t

/-! ## Content checks -/

/-- An ordinary sale of a house: 2 % ipotecaria; 300,000 euro gives 6,000. -/
theorem trascrizioneOrdinaria : importoMisura (euro 300000) (misuraIpotecaria (.t1 false false)) = euro 6000 := by
  decide

/-- A renewal of a mortgage inscription: 1 %. -/
theorem rinnovazioneMeta : misuraIpotecaria (.t7 true) = .proporzionale (1, 100) := rfl

/-- A national inspection by name, online: 24 euro less 20 % = 19.20 euro. -/
theorem ispezioneNazionaleTelematica : tassaServizioEffettiva (.s2_1 true) true = 1920 := by decide

/-- A note filed for a succession: 35 + 30 = 65 euro. -/
theorem notaSuccessione : tassaServizioIpoCatastale (.s1_1 true) = euro 65 := by decide

/-! ## Wiring into the articles -/

/-- TU art. 71 c. 1 with the allegato 2 tariff, and TU art. 84 c. 1: the
proportional tax is rounded and never below the fixed measure (200 euro). -/
def impostaIpotecariaVoce (esente : Bool) (base : Euro) (v : VoceTariffa2) : Euro :=
  match misuraIpotecaria v with
  | .proporzionale _ => if esente then 0 else impostaIpoCatastaleFinale (impostaIpotecaria false base (misuraIpotecaria v)) (euro 200)
  | m => impostaIpotecaria esente base m

/-- TU art. 72 c. 3 with the tariff: preliminary contracts at the art. 5 fixed
measure (200 euro), other transcriptions at the art. 1 rate (2 %). -/
def misuraTrascrizioneVoce (preliminare : Bool) : Misura :=
  misuraTrascrizione preliminare (euro 200) (2, 100)

/-- TU art. 74 c. 1 with the tariff: repeated inscriptions pay the art. 9 fixed
measure (200 euro). -/
def impostaPiuFormalitaVoce (n : Nat) (proporzionale : Euro) : Euro :=
  impostaPiuFormalita n proporzionale (euro 200)

/-- TU art. 85 c. 1 with the tabella: the fee of the service, none in the
interest of the State or of the public administrations. -/
def tassaServizioVoce (s : ServizioIpoCatastale) (telematica interessePA : Bool) : Euro :=
  tassaServizio (tassaServizioEffettiva s telematica) interessePA

theorem ipotecariaMinima : impostaIpotecariaVoce false (euro 1000) (.t1 false false) = euro 200 := by decide

end LeanLeggi.Codice.Registro.Allegati
