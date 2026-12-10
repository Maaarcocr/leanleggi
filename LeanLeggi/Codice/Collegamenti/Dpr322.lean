import LeanLeggi.Codice.Dpr322.Art01_02
import LeanLeggi.Codice.Dpr322.Art03
import LeanLeggi.Codice.Dpr322.Art04
import LeanLeggi.Codice.Dpr322.Art08_09
import LeanLeggi.Codice.Adempimenti.Art032_048
import LeanLeggi.Codice.Adempimenti.Art061_077
import LeanLeggi.Codice.Adempimenti.Art078_090
import LeanLeggi.Codice.Adempimenti.Art291_294
import LeanLeggi.Codice.Iva.Art056_063
import LeanLeggi.Codice.Iva.Art068_071
import LeanLeggi.Codice.Sanzioni.Art001_013
import LeanLeggi.Codice.Sanzioni.Art032bis_037
import LeanLeggi.Codice.Sanzioni.Art058_069
import LeanLeggi.Codice.Versamenti.Art001_010
import LeanLeggi.Codice.Versamenti.Art056_071
import LeanLeggi.Codice.Versamenti.Art072_088
import LeanLeggi.Codice.ImposteRedditi.Art301_307
/-!
# D.P.R. 322/1998 ↔ testi unici

Outgoing: the regulation cites provisions since moved into the testi unici
(DPR 600 art. 43 and DPR 633 art. 57 → TU adempimenti art. 293; DPR 633 art.
19 c. 1 → TU IVA art. 56 c. 1; D.Lgs. 471 art. 9 c. 5 → TU sanzioni art. 34
c. 5; D.Lgs. 472 art. 12 → TU sanzioni art. 13; DPR 602 art. 43-ter c. 4 →
TU versamenti art. 86 c. 4), read through the general reference clauses
(TU adempimenti art. 367 c. 3, TU IVA art. 170 c. 3, TU sanzioni art. 101
c. 3, TU versamenti art. 241 c. 2).

Incoming: the testi unici take as inputs facts defined in D.P.R. 322/1998
(the art. 3 c. 3 intermediaries, the art. 3 cc. 2/2-bis telematic filers,
the art. 4 deadline). Here those inputs are computed.

Wired variants end in `C`; each has an `_eq` theorem and a `decide` example.
-/
namespace LeanLeggi.Codice.Collegamenti.Dpr322
open LeanLeggi.Codice
open LeanLeggi.Codice.Dpr322

/-- TU adempimenti (Parte B) date in the D.P.R. 322 vocabulary. -/
def daParteB (d : Adempimenti.ParteB.Data) : Dpr322.Data := ⟨d.anno.toNat, d.mese, d.giorno⟩

/-- TU adempimenti (Parte A) date in the D.P.R. 322 vocabulary. -/
def daAdempimenti (d : Adempimenti.Data) : Dpr322.Data := ⟨d.anno, d.mese, d.giorno⟩

/-- D.P.R. 322 date in the TU adempimenti (Parte A) vocabulary. -/
def aAdempimenti (d : Dpr322.Data) : Adempimenti.Data := ⟨d.anno, d.mese, d.giorno⟩

/-- D.P.R. 322 date in the TU versamenti vocabulary. -/
def daVersamenti (d : Versamenti.Data) : Dpr322.Data := ⟨d.anno, d.mese, d.giorno⟩

/-- End of the assessment period of TU adempimenti art. 293, in the D.P.R.
322 vocabulary. -/
def fineTermineAccertamento (f : Adempimenti.ParteB.FattiTermine) : Dpr322.Data :=
  daParteB (Adempimenti.ParteB.termineAccertamento f)

/-! ## Outgoing: art. 43 DPR 600 / art. 57 DPR 633 → TU adempimenti art. 293 -/

/-- @fonte dpr_322_1998 2 8
@collega tu_adempimenti 293 1
@collega tu_adempimenti 293 6
Supplementary returns «non oltre i termini stabiliti dall'articolo 43» DPR
600/1973: the deadline is computed by TU adempimenti art. 293 from the facts
of the return being corrected. -/
def integrativaAmmessaC (t : TipoDichiarazione) (presentazione : Dpr322.Data)
    (f : Adempimenti.ParteB.FattiTermine) (modelloDelPeriodo : Bool) : Bool :=
  integrativaAmmessa t presentazione (fineTermineAccertamento f) modelloDelPeriodo

theorem integrativaAmmessaC_eq (t : TipoDichiarazione) (p : Dpr322.Data)
    (f : Adempimenti.ParteB.FattiTermine) (m : Bool) :
    integrativaAmmessaC t p f m = integrativaAmmessa t p (fineTermineAccertamento f) m := rfl

/-- Return filed in 2026: a supplementary return is admitted until 31 Dec 2031,
not on 2 Jan 2032; for an omitted return (seven years) the term would run to 2033. -/
example : integrativaAmmessaC .redditi ⟨2031, 12, 31⟩ { caso := .ordinario, annoDichiarazione := 2026 } true = true ∧
    integrativaAmmessaC .redditi ⟨2032, 1, 2⟩ { caso := .ordinario, annoDichiarazione := 2026 } true = false := by
  decide

/-- @fonte dpr_322_1998 8 6-bis
@collega tu_adempimenti 293 1
VAT supplementary returns «non oltre i termini stabiliti dall'articolo 57»
DPR 633/1972 (repealed by TU adempimenti art. 367 c. 1 d); now art. 293). -/
def integrativaIvaAmmessaC (presentazione : Dpr322.Data) (f : Adempimenti.ParteB.FattiTermine)
    (modelloDelPeriodo : Bool) : Bool :=
  integrativaIvaAmmessa presentazione (fineTermineAccertamento f) modelloDelPeriodo

theorem integrativaIvaAmmessaC_eq (p : Dpr322.Data) (f : Adempimenti.ParteB.FattiTermine) (m : Bool) :
    integrativaIvaAmmessaC p f m = integrativaIvaAmmessa p (fineTermineAccertamento f) m := rfl

/-- A VAT subject tracing all payments above 500 euro (art. 293 c. 7): term
cut by two years, so a 2030 supplementary return on the 2026 return is late. -/
example : integrativaIvaAmmessaC ⟨2029, 12, 31⟩
      { caso := .ordinario, annoDichiarazione := 2026, tracciabilitaOltre500 := true } true = true ∧
    integrativaIvaAmmessaC ⟨2030, 3, 1⟩
      { caso := .ordinario, annoDichiarazione := 2026, tracciabilitaOltre500 := true } true = false := by
  decide

/-- @fonte dpr_322_1998 3 9
@collega tu_adempimenti 293 1
Keeping of the signed return «per il periodo previsto dall'articolo 43» DPR
600/1973: the end of the period is computed by art. 293. -/
def obbligoConservazioneDichiaranteC (telematica : Bool) (oggi : Dpr322.Data)
    (f : Adempimenti.ParteB.FattiTermine) : Bool :=
  obbligoConservazioneDichiarante telematica oggi (fineTermineAccertamento f)

theorem obbligoConservazioneDichiaranteC_eq (t : Bool) (o : Dpr322.Data) (f : Adempimenti.ParteB.FattiTermine) :
    obbligoConservazioneDichiaranteC t o f = obbligoConservazioneDichiarante t o (fineTermineAccertamento f) := rfl

/-- An omitted-then-late return (c. 2, seven years): keep until 31 Dec 2033. -/
example : obbligoConservazioneDichiaranteC true ⟨2033, 6, 1⟩ { caso := .omessaONulla, annoDichiarazione := 2026 } = true ∧
    obbligoConservazioneDichiaranteC true ⟨2034, 1, 1⟩ { caso := .omessaONulla, annoDichiarazione := 2026 } = false := by
  decide

/-- @fonte dpr_322_1998 3 9-bis
@collega tu_adempimenti 293 1
Intermediaries keep copies «per lo stesso periodo» (that of c. 9). -/
def obbligoConservazioneIncaricatoC (oggi : Dpr322.Data) (f : Adempimenti.ParteB.FattiTermine) : Bool :=
  obbligoConservazioneIncaricato oggi (fineTermineAccertamento f)

theorem obbligoConservazioneIncaricatoC_eq (o : Dpr322.Data) (f : Adempimenti.ParteB.FattiTermine) :
    obbligoConservazioneIncaricatoC o f = obbligoConservazioneIncaricato o (fineTermineAccertamento f) := rfl

example : obbligoConservazioneIncaricatoC ⟨2031, 12, 31⟩ { caso := .ordinario, annoDichiarazione := 2026 } = true := by
  decide

/-- @fonte dpr_322_1998 4 4
@collega tu_adempimenti 293 1
Withholding attestations «sono conservati per il periodo previsto
dall'articolo 43» DPR 600/1973. -/
def obbligoConservazioneAttestazioniC (oggi : Dpr322.Data) (f : Adempimenti.ParteB.FattiTermine)
    (attestazioneContributiva : Bool) : Option Bool :=
  obbligoConservazioneAttestazioni oggi (fineTermineAccertamento f) attestazioneContributiva

theorem obbligoConservazioneAttestazioniC_eq (o : Dpr322.Data) (f : Adempimenti.ParteB.FattiTermine) (a : Bool) :
    obbligoConservazioneAttestazioniC o f a = obbligoConservazioneAttestazioni o (fineTermineAccertamento f) a := rfl

example : obbligoConservazioneAttestazioniC ⟨2032, 1, 1⟩ { caso := .ordinario, annoDichiarazione := 2026 } false =
    some false := by
  decide

/-! ## Outgoing: art. 19 c. 1 DPR 633 → TU IVA art. 56 c. 1 -/

/-- @fonte dpr_322_1998 8 3
@collega tu_iva 56 1
«Le detrazioni sono esercitate entro il termine stabilito dall'articolo 19,
comma 1, secondo periodo»: the return for the second year after the right
arose (TU IVA art. 56 c. 1). -/
def detrazioneNeiTerminiC (annoNascitaDiritto annoDichiarazione : Nat) : Bool :=
  detrazioneNeiTermini (· + 2) annoNascitaDiritto annoDichiarazione

theorem detrazioneNeiTerminiC_eq (a d : Nat) :
    detrazioneNeiTerminiC a d = detrazioneNeiTermini (· + 2) a d := rfl

/-- The wired rule is exactly TU IVA's `detrazioneTempestiva`. -/
theorem detrazioneNeiTerminiC_tuIva (a d : Nat) :
    detrazioneNeiTerminiC a d = Iva.detrazioneTempestiva a d := rfl

example : detrazioneNeiTerminiC 2026 2028 = true ∧ detrazioneNeiTerminiC 2026 2029 = false := by decide

/-! ## Outgoing: art. 9 c. 5 D.Lgs. 471 → TU sanzioni art. 34 c. 5 -/

/-- @fonte dpr_322_1998 1 5
@collega tu_sanzioni 34 5
The IRES return without the auditors' signature «e' valida, salva
l'applicazione della sanzione di cui all'articolo 9, comma 5» D.Lgs. 471/1997:
the range is computed by TU sanzioni art. 34 c. 5. Returns (valid, range). -/
def esitoFirmaRevisoreC (soggettoIres controlloContabile firmataDalRevisore : Bool)
    (compenso impostaAccertata : Euro) : Bool × Option Sanzioni.Forbice :=
  let e := esitoFirmaRevisore soggettoIres controlloContabile firmataDalRevisore
  (e.1, if e.2 then some (Sanzioni.mancataSottoscrizioneRevisore compenso impostaAccertata) else none)

theorem esitoFirmaRevisoreC_eq (a b c : Bool) (k i : Euro) :
    (esitoFirmaRevisoreC a b c k i).1 = (esitoFirmaRevisore a b c).1 ∧
    (esitoFirmaRevisoreC a b c k i).2.isSome = (esitoFirmaRevisore a b c).2 := by
  constructor
  · rfl
  · simp only [esitoFirmaRevisoreC]; cases (esitoFirmaRevisore a b c).2 <;> rfl

/-- Audit fee 10,000 euro, tax assessed 2,000 euro: valid return, sanction
from 250 to 2,000 euro (30% of the fee capped at the tax). -/
example : esitoFirmaRevisoreC true true false 1000000 200000 = (true, some ⟨25000, 200000⟩) := by decide

/-! ## Outgoing: art. 12 D.Lgs. 472 → TU sanzioni art. 13 -/

/-- @fonte dpr_322_1998 4 6-quinquies
@collega tu_sanzioni 13 1
«si applica la sanzione di cento euro in deroga a quanto previsto
dall'articolo 12» D.Lgs. 472/1997 (now TU sanzioni art. 13, concorso): the
per-CU sanctions add up instead of the single increased sanction. Returns
(sanction under art. 4 c. 6-quinquies, maximum the concorso rule would give
for the gravest violation). -/
def sanzioneCUInDerogaC (annoCorresponsione : Nat) (esiti : List EsitoCU) : Euro × Euro :=
  (sanzioneCUTotale annoCorresponsione esiti, (Sanzioni.forbiceConcorso 10000).max)

theorem sanzioneCUInDerogaC_eq (a : Nat) (e : List EsitoCU) :
    (sanzioneCUInDerogaC a e).1 = sanzioneCUTotale a e := rfl

/-- Three omitted CUs: 300 euro under the deroga, beyond the 200 euro
(double of the gravest) the concorso rule would allow. -/
example : sanzioneCUInDerogaC 2026 [.omessa, .omessa, .omessa] = (30000, 20000) := by decide

/-! ## Outgoing: art. 43-ter c. 4 DPR 602 → TU versamenti art. 86 c. 4 -/

/-- Membership of the art. 3 c. 2-bis group: the parent, or a company held
under TU versamenti art. 86 c. 4. -/
def nelGruppo (controllante : Bool) (quotaPermille : Nat) (dallInizioPeriodoPrecedente consolidato : Bool) : Bool :=
  controllante || Versamenti.appartieneAlGruppo quotaPermille dallInizioPeriodoPrecedente consolidato

/-- @fonte dpr_322_1998 3 2-bis
@collega tu_versamenti 86 4
Group transmission via Entratel, the group being that of «l'articolo 43-ter,
quarto comma» DPR 602/1973 (now TU versamenti art. 86 c. 4): membership of
transmitter and filer is computed. -/
def trasmissioneInGruppoAmmessaC
    (trasmControllante : Bool) (trasmQuota : Nat) (trasmDallInizio trasmConsolidato : Bool)
    (dichControllante : Bool) (dichQuota : Nat) (dichDallInizio dichConsolidato : Bool)
    (gruppoConObbligato : Bool) (s : Servizio) : Bool :=
  trasmissioneInGruppoAmmessa (nelGruppo trasmControllante trasmQuota trasmDallInizio trasmConsolidato)
    (nelGruppo dichControllante dichQuota dichDallInizio dichConsolidato) gruppoConObbligato s

theorem trasmissioneInGruppoAmmessaC_eq (a : Bool) (b : Nat) (c d e : Bool) (f : Nat) (g h k : Bool) (s : Servizio) :
    trasmissioneInGruppoAmmessaC a b c d e f g h k s =
      trasmissioneInGruppoAmmessa (nelGruppo a b c d) (nelGruppo e f g h) k s := rfl

/-- The parent transmits for a subsidiary held at 60% since the previous
period; not for one held at 50% (not «più del 50 per cento»). -/
example : trasmissioneInGruppoAmmessaC true 0 false false false 600 true false true .entratel = true ∧
    trasmissioneInGruppoAmmessaC true 0 false false false 500 true false true .entratel = false := by
  decide

/-! ## Outgoing: art. 12-bis c. 1 DPR 600 → TU adempimenti art. 61 c. 1 -/

/-- @fonte dpr_322_1998 3 13
@collega tu_adempimenti 61 1
«Ai soggetti incaricati della trasmissione telematica si applica l'articolo
12-bis, comma 1» DPR 600/1973 (now TU adempimenti art. 61 c. 1), with «le
convenzioni e i provvedimenti di cui al comma 11»: the wired rule is TU
adempimenti's, with the c. 11 measures as its conventions. -/
def trattamentoDatiIncaricatoC (finalitaServizio entroTempoNecessario misureConvenzioniC11 : Bool) : Bool :=
  Adempimenti.trattamentoDatiAmmesso finalitaServizio entroTempoNecessario misureConvenzioniC11

theorem trattamentoDatiIncaricatoC_eq (a b c : Bool) :
    trattamentoDatiIncaricatoC a b c = trattamentoDatiIncaricato a b c := rfl

example : trattamentoDatiIncaricatoC true true true = true ∧ trattamentoDatiIncaricatoC true false true = false := by
  decide

/-! ## Incoming: TU sanzioni art. 68 c. 1 → art. 3 c. 3 and art. 2 c. 1 -/

/-- @fonte tu_sanzioni 68 1
@collega dpr_322_1998 3 3
@collega dpr_322_1998 2 1
Late or omitted transmission by «the intermediaries of art. 3 c. 3 d.P.R.
322/1998»: the qualification and the telematic deadline of natural persons
(art. 2 c. 1) are computed; `none` = transmission never made. -/
def sanzioneTrasmissioneIncaricatoC (f : FattiIncaricato) (annoChiusura : Nat) (trasmissione : Option Dpr322.Data) :
    Option Sanzioni.Forbice :=
  if incaricato f && !(trasmissione.any (entro · (termineTelematicoPersone annoChiusura))) then
    some Sanzioni.trasmissioneTelematica
  else none

theorem sanzioneTrasmissioneIncaricatoC_eq (f : FattiIncaricato) (a : Nat) (t : Option Dpr322.Data) :
    (sanzioneTrasmissioneIncaricatoC f a t).isSome =
      (incaricato f && !(t.any (entro · (termineTelematicoPersone a)))) := by
  unfold sanzioneTrasmissioneIncaricatoC; split <;> simp_all

/-- A CAF transmitting the 2026 return on 3 Nov 2027: 516–5,165 euro; on 31
Oct 2027, none. -/
example : sanzioneTrasmissioneIncaricatoC { caf := true } 2026 (some ⟨2027, 11, 3⟩) = some (Sanzioni.Forbice.euri 516 5165) ∧
    sanzioneTrasmissioneIncaricatoC { caf := true } 2026 (some ⟨2027, 10, 31⟩) = none := by
  decide

/-! ## Internal: art. 4 c. 6-sexies → art. 3 c. 3 -/

/-- @fonte dpr_322_1998 4 6-sexies
@collega dpr_322_1998 3 3
Access to CU data delegated to «un intermediario di cui all'articolo 3,
comma 3»: the intermediary's qualification is computed. -/
def accessoDatiCUC (interessato : Bool) (delegato : Option FattiIncaricato) (areaAutenticata : Bool) : Bool :=
  accessoDatiCU interessato ((delegato.map incaricato).getD false) areaAutenticata

theorem accessoDatiCUC_eq (i : Bool) (d : Option FattiIncaricato) (a : Bool) :
    accessoDatiCUC i d a = accessoDatiCU i ((d.map incaricato).getD false) a := rfl

example : accessoDatiCUC false (some { caf := true }) true = true ∧
    accessoDatiCUC false (some {}) true = false := by decide

/-! ## Incoming: testi unici → D.P.R. 322/1998 art. 3 -/

/-- @fonte tu_iva 68 16
@collega dpr_322_1998 3 3
«Intermediaries of art. 3 c. 3 d.P.R. 322/1998»: qualification computed
from art. 3 c. 3 a)–e). -/
def obbligoTrasmissioneIntermediarioC (f : FattiIncaricato) : Bool :=
  Iva.obbligoTrasmissioneIntermediario (incaricato f)

theorem obbligoTrasmissioneIntermediarioC_eq (f : FattiIncaricato) :
    obbligoTrasmissioneIntermediarioC f = Iva.obbligoTrasmissioneIntermediario (incaricato f) := rfl

example : obbligoTrasmissioneIntermediarioC { albo := some .dottoriCommercialisti } = true ∧
    obbligoTrasmissioneIntermediarioC {} = false := by decide

/-- @fonte tu_adempimenti 46 1
@collega dpr_322_1998 3 3
Delega unica to «the intermediaries of D.P.R. 322/1998 art. 3 c. 3». -/
def delegabileC (f : FattiIncaricato) : Bool := Adempimenti.delegabile (incaricato f)

theorem delegabileC_eq (f : FattiIncaricato) : delegabileC f = Adempimenti.delegabile (incaricato f) := rfl

example : delegabileC { associazioneArt32 := true } = true := by decide

/-- @fonte tu_adempimenti 81 3
@collega dpr_322_1998 3 3 a
@collega dpr_322_1998 3 3 b
Visto by «professionals of art. 3 c. 3 a)–b)»: letters a) and b) computed. -/
def professionistaPuoVistareC (f : FattiIncaricato) (predispostaDaLui richiesta : Bool) : Bool :=
  Adempimenti.professionistaPuoVistare (incaricatoA f || incaricatoB f) predispostaDaLui richiesta

theorem professionistaPuoVistareC_eq (f : FattiIncaricato) (p r : Bool) :
    professionistaPuoVistareC f p r = Adempimenti.professionistaPuoVistare (incaricatoA f || incaricatoB f) p r := rfl

/-- A commercialista may; a CAF (letter d)) is not a professional of a)–b). -/
example : professionistaPuoVistareC { albo := some .dottoriCommercialisti } true true = true ∧
    professionistaPuoVistareC { caf := true } true true = false := by decide

/-- @fonte tu_adempimenti 65 5
@collega dpr_322_1998 3 2-bis
@collega dpr_322_1998 3 3
Transmission «directly or via the art. 3 cc. 2-bis and 3 intermediaries»:
the c. 3 qualification is computed; group transmission (c. 2-bis) stays a fact. -/
def trasmittenteAmmessoC (direttamente : Bool) (f : FattiIncaricato) (trasmittenteGruppoC2bis : Bool) : Bool :=
  Adempimenti.trasmittenteAmmesso direttamente (incaricato f || trasmittenteGruppoC2bis)

theorem trasmittenteAmmessoC_eq (d : Bool) (f : FattiIncaricato) (g : Bool) :
    trasmittenteAmmessoC d f g = Adempimenti.trasmittenteAmmesso d (incaricato f || g) := rfl

example : trasmittenteAmmessoC false { individuatoDM := true } false = true ∧
    trasmittenteAmmessoC false {} false = false := by decide

/-- @fonte tu_versamenti 5 1
@collega dpr_322_1998 3 2
@collega dpr_322_1998 3 2-bis
Telematic payment open to «persons under DPR 322/1998 art. 3 cc. 2 and
2-bis»: the c. 2 obligation is computed; c. 2-bis group membership is a fact. -/
def facoltaTelematicaC (f : FattiSoggetto) (membroGruppoC2bis : Bool) : Bool :=
  Versamenti.facoltaTelematica (obbligatoTelematico f || membroGruppoC2bis)

theorem facoltaTelematicaC_eq (f : FattiSoggetto) (g : Bool) :
    facoltaTelematicaC f g = Versamenti.facoltaTelematica (obbligatoTelematico f || g) := rfl

example : facoltaTelematicaC { tenutoDichiarazioneIva := true } false = true ∧
    facoltaTelematicaC {} false = false := by decide

/-! ## Incoming: testi unici → D.P.R. 322/1998 art. 4 deadline -/

/-- @fonte tu_imposte_redditi 306 10
@collega dpr_322_1998 4 4-bis
Communication of the administered-savings data «by the deadline of the
withholding agents' return (art. 4 c. 4-bis DPR 322/1998)»: deadline
computed (31 October of the year after). -/
def scadenzaComunicazioneAmministratoC (applicatoImposteAnnoPrecedente : Bool) (annoPresentazione : Nat) :
    Option Dpr322.Data :=
  if ImposteRedditi.ParteD.obbligoComunicazioneAmministrato applicatoImposteAnnoPrecedente then
    some (termineSostitutiCU annoPresentazione) else none

theorem scadenzaComunicazioneAmministratoC_eq (a : Bool) (n : Nat) :
    (scadenzaComunicazioneAmministratoC a n).isSome = ImposteRedditi.ParteD.obbligoComunicazioneAmministrato a := by
  cases a <;> rfl

example : scadenzaComunicazioneAmministratoC true 2027 = some ⟨2027, 10, 31⟩ := by decide

/-- @fonte tu_versamenti 65 1
@collega dpr_322_1998 4 4-bis
Intermediaries pay monthly by the 16th «and report the year's payments by the
DPR 322/1998 art. 4 deadline»: both deadlines. -/
def scadenzeContoUnicoC (anno mese : Nat) : Dpr322.Data × Dpr322.Data :=
  (daVersamenti (Versamenti.scadenzaSaldoContoUnico anno mese), termineSostitutiCU (anno + 1))

theorem scadenzeContoUnicoC_eq (a m : Nat) :
    (scadenzeContoUnicoC a m).1 = daVersamenti (Versamenti.scadenzaSaldoContoUnico a m) := rfl

example : scadenzeContoUnicoC 2026 12 = (⟨2027, 1, 16⟩, ⟨2027, 10, 31⟩) := by decide

/-- @fonte tu_adempimenti 65 2
@collega dpr_322_1998 4 6-quinquies
The two texts agree: monthly communications (TU adempimenti art. 65 c. 2) and
CU transmissions (art. 4 c. 6-quinquies) are both «equiparate a tutti gli
effetti» to the data of the art. 4 c. 1 return. -/
theorem datoEsposto_coerente (a b : Bool) :
    Adempimenti.datoEspostoInDichiarazione a b = datoEspostoNellaDichiarazione a b := rfl

/-! ## Divergence: filing from abroad -/

/-- @fonte dpr_322_1998 3 5
@collega tu_adempimenti 64 2
Art. 3 c. 5 lets every filer «ad eccezione dei soggetti di cui al comma 2»
send the return from abroad; TU adempimenti art. 64 c. 2 restricts it to
natural persons «non titolari di redditi d'impresa o di lavoro autonomo». A
forfettario professional (not bound to the VAT return, so outside c. 2) may
under the regulation, not under the TU. -/
theorem spedizioneEstero_divergenza :
    spedizioneDallEsteroAmmessa (obbligatoTelematico {}) true false = true ∧
    Adempimenti.spedizioneDallEsteroAmmessa true ⟨2027, 10, 1⟩ ⟨2027, 10, 31⟩ true = false := by
  decide

end LeanLeggi.Codice.Collegamenti.Dpr322
