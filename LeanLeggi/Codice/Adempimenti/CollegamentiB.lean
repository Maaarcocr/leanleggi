import LeanLeggi.Codice.Adempimenti.CollegamentiA
import LeanLeggi.Codice.Adempimenti.Art130_141
import LeanLeggi.Codice.Adempimenti.Art181_192
import LeanLeggi.Codice.Adempimenti.Art193_200
import LeanLeggi.Codice.Adempimenti.Art230_241
import LeanLeggi.Codice.Adempimenti.Art253_258
import LeanLeggi.Codice.Adempimenti.Art283_290
import LeanLeggi.Codice.Adempimenti.Art291_294
import LeanLeggi.Codice.Adempimenti.Art339_347
import LeanLeggi.Codice.Adempimenti.Art142_150
import LeanLeggi.Codice.Adempimenti.Art264_268
import LeanLeggi.Codice.Adempimenti.Art364_368
/-!
# TU adempimenti: links involving artt. 181–368

The assessment terms of art. 293 are taken as inputs by artt. 54, 115, 135,
257 and 284; the tax-haven presumption of art. 294 c. 2 by its cc. 3–4; the
remissione in bonis of art. 344 by art. 45; the scope of artt. 179 and 193 by
artt. 181, 185, 186; artt. 230 and 234 by artt. 235 and 238. Here each input
is computed from the article it names. Wired variants end in `C`.
-/
namespace LeanLeggi.Codice.Adempimenti.CollegamentiB
open LeanLeggi.Codice
open LeanLeggi.Codice.Adempimenti.ParteB

/-! ## Art. 293: the terms as used elsewhere -/

/-- @fonte tu_adempimenti 293 1
@fonte tu_adempimenti 293 2
@fonte tu_adempimenti 293 3
@fonte tu_adempimenti 293 7
Length in years of the art. 293 term for a case, read off the art. 293
encoding (`termineAccertamento`) on a return filed in year 0 with no
shifting events: 5 (c. 1), 3 (c. 1 cut by c. 7), 7 (c. 2), 8 (c. 3). -/
def anniArt293 (c : CasoTermine) (t : Bool) : Nat :=
  let f : FattiTermine := { caso := c, annoDichiarazione := 0, tracciabilitaOltre500 := t }
  (ParteB.termineAccertamento f).anno.toNat

theorem anniArt293_valori :
    anniArt293 .ordinario false = 5 ∧ anniArt293 .ordinario true = 3 ∧
    anniArt293 .omessaONulla false = 7 ∧ anniArt293 .aiutiDiStato false = 8 := by decide

/-- @fonte tu_adempimenti 54 3
@collega tu_adempimenti 293 1
Certificates and receipts are kept «per il periodo previsto dall'articolo
293»: until the year in which the art. 293 term for that return expires. -/
def obbligoConservazioneCertificazioniC (f : FattiTermine) (anno : Nat) : Bool :=
  Adempimenti.obbligoConservazioneCertificazioni f.annoDichiarazione.toNat anno
    ((ParteB.termineAccertamento f).anno - f.annoDichiarazione).toNat

theorem obbligoConservazioneCertificazioniC_eq (f : FattiTermine) (anno : Nat) :
    obbligoConservazioneCertificazioniC f anno =
      Adempimenti.obbligoConservazioneCertificazioni f.annoDichiarazione.toNat anno
        ((ParteB.termineAccertamento f).anno - f.annoDichiarazione).toNat := rfl

/-- Return filed in 2026: documents kept through 2031 (2028 for tracing VAT
subjects of art. 293 c. 7). -/
example : obbligoConservazioneCertificazioniC { caso := .ordinario, annoDichiarazione := 2026 } 2031 = true := by
  decide
example : obbligoConservazioneCertificazioniC
    { caso := .ordinario, annoDichiarazione := 2026, tracciabilitaOltre500 := true } 2030 = false := by decide

/-- @fonte tu_adempimenti 115 2
@collega tu_adempimenti 293 1
Retroactive effect of a unilateral agreement to prior periods «per i quali i
termini previsti dall'articolo 293 non sono ancora scaduti»: the term is
computed per period and compared with today. -/
def retroattivitaUnilateraleC (oggi : ParteB.Data) (periodo : FattiTermine) (stesseCircostanze accessiIniziati : Bool) :
    Bool :=
  Adempimenti.retroattivitaUnilaterale (ParteB.Data.le oggi (ParteB.termineAccertamento periodo)) stesseCircostanze
    accessiIniziati

theorem retroattivitaUnilateraleC_eq (o : ParteB.Data) (p : FattiTermine) (s a : Bool) :
    retroattivitaUnilateraleC o p s a =
      Adempimenti.retroattivitaUnilaterale (ParteB.Data.le o (ParteB.termineAccertamento p)) s a := rfl

example : retroattivitaUnilateraleC ⟨2027, 3, 1⟩ { caso := .ordinario, annoDichiarazione := 2022 } true false = true := by
  decide
example : retroattivitaUnilateraleC ⟨2028, 3, 1⟩ { caso := .ordinario, annoDichiarazione := 2022 } true false = false := by
  decide

/-- @fonte tu_adempimenti 135 2
@collega tu_adempimenti 293 1
@collega tu_adempimenti 293 2
@collega tu_adempimenti 293 3
To execute MAP and dispute-resolution decisions «i termini di cui all'articolo
293, commi 1, 2, 3 e 4, sono raddoppiati»: the doubled length, in years. -/
def termineEsecuzioneC (caso : CasoTermine) (tracciabilitaOltre500 : Bool) : Nat :=
  Adempimenti.termineEsecuzione (anniArt293 caso tracciabilitaOltre500)

theorem termineEsecuzioneC_eq (c : CasoTermine) (t : Bool) :
    termineEsecuzioneC c t = Adempimenti.termineEsecuzione (anniArt293 c t) := rfl

example : termineEsecuzioneC .ordinario false = 10 ∧ termineEsecuzioneC .aiutiDiStato false = 16 := by decide

/-- @fonte tu_adempimenti 257 5
@collega tu_adempimenti 293 1
Consolidated-group assessments may be supplemented until the art. 293 term
of the consolidating company's return. -/
def integrazioneConsolidatoAmmessaC (oggi : ParteB.Data) (f : FattiTermine) : Bool :=
  integrazioneConsolidatoAmmessa oggi (ParteB.termineAccertamento f)

theorem integrazioneConsolidatoAmmessaC_eq (o : ParteB.Data) (f : FattiTermine) :
    integrazioneConsolidatoAmmessaC o f = integrazioneConsolidatoAmmessa o (ParteB.termineAccertamento f) := rfl

example : integrazioneConsolidatoAmmessaC ⟨2031, 12, 31⟩ { caso := .ordinario, annoDichiarazione := 2026 } = true := by
  decide

/-- @fonte tu_adempimenti 284 3
@fonte tu_adempimenti 284 4
@collega tu_adempimenti 293 1
@collega tu_adempimenti 293 2
The OSS assessment notice is an enforcement title when issued «nei termini
di cui all'articolo 293». -/
def titoloEsecutivoOSSC (emissione : ParteB.Data) (f : FattiTermine) : Bool :=
  titoloEsecutivoOSS emissione (ParteB.termineAccertamento f)

theorem titoloEsecutivoOSSC_eq (e : ParteB.Data) (f : FattiTermine) :
    titoloEsecutivoOSSC e f = titoloEsecutivoOSS e (ParteB.termineAccertamento f) := rfl

example : titoloEsecutivoOSSC ⟨2034, 1, 2⟩ { caso := .omessaONulla, annoDichiarazione := 2026 } = false := by
  decide

/-! ## Art. 294: the presumption and the doubled terms -/

/-- @fonte tu_adempimenti 294 2
@collega tu_adempimenti 58 1
@collega tu_adempimenti 58 2
@collega tu_adempimenti 60 1
The presumption needs assets held in a black-list State «in violazione degli
obblighi di dichiarazione di cui all'articolo 58, commi 1 e 2»: the asset had
to be declared (art. 58, with the art. 60 exemptions) and was not. -/
def violazioneArt58 (a : Adempimenti.AttivitaEstera) (lavoroEstero residenzaDaAccordi inPeriodo frontaliere
    nelPaeseDiLavoro dichiarata : Bool) : Bool :=
  CollegamentiA.dichiarareAttivitaC a lavoroEstero residenzaDaAccordi inPeriodo frontaliere nelPaeseDiLavoro
    && !dichiarata

def presuntoRedditoSottrattoC (statoBlackList : Bool) (a : Adempimenti.AttivitaEstera)
    (lavoroEstero residenzaDaAccordi inPeriodo frontaliere nelPaeseDiLavoro dichiarata provaContraria : Bool) :
    Bool :=
  presuntoRedditoSottratto statoBlackList
    (violazioneArt58 a lavoroEstero residenzaDaAccordi inPeriodo frontaliere nelPaeseDiLavoro dichiarata)
    provaContraria

theorem presuntoRedditoSottrattoC_eq (s : Bool) (a : Adempimenti.AttivitaEstera) (p q r t u d c : Bool) :
    presuntoRedditoSottrattoC s a p q r t u d c =
      presuntoRedditoSottratto s (violazioneArt58 a p q r t u d) c := rfl

/-- @fonte tu_adempimenti 294 3
@collega tu_adempimenti 294 2
@collega tu_adempimenti 293 1
@collega tu_adempimenti 293 2
«Per l'accertamento basato sulla presunzione di cui al comma 2, i termini di
cui all'articolo 293, commi 1 e 2, sono raddoppiati»: the c. 2 presumption
and the art. 293 length are both computed. -/
def terminiRaddoppiatiC (caso : CasoTermine) (tracciabilita presunzione : Bool) : Nat :=
  terminiRaddoppiati (anniArt293 caso tracciabilita) presunzione

theorem terminiRaddoppiatiC_eq (c : CasoTermine) (t p : Bool) :
    terminiRaddoppiatiC c t p = terminiRaddoppiati (anniArt293 c t) p := rfl

/-- The doubling of art. 294 c. 3 (as a count of years) agrees with the
`paradisoFiscale` flag of the art. 293 encoding for cc. 1 and 2. -/
theorem raddoppio_coerente :
    (ParteB.termineAccertamento { caso := .ordinario, annoDichiarazione := 2026, paradisoFiscale := true }).anno
        = 2026 + terminiRaddoppiatiC .ordinario false true ∧
    (ParteB.termineAccertamento { caso := .omessaONulla, annoDichiarazione := 2026, paradisoFiscale := true }).anno
        = 2026 + terminiRaddoppiatiC .omessaONulla false true := by
  decide

/-- Art. 293 c. 7: «I termini di decadenza del comma 1 sono ridotti di due
anni» for tracing VAT subjects; art. 294 c. 3: «i termini di cui all'articolo
293, commi 1 e 2, sono raddoppiati». Neither text fixes the order. Reducing
first (the art. 293 encoding) gives 6 years; doubling the c. 1 term first
and then cutting two years gives 8. -/
theorem art293c7_art294c3_ordine :
    terminiRaddoppiatiC .ordinario true true = 6 ∧
    terminiRaddoppiati (anniArt293 .ordinario false) true - 2 = 8 := by decide

/-! ## Art. 45 ← art. 344 c. 1 -/

/-- @fonte tu_adempimenti 45 1
@collega tu_adempimenti 344 1
Options to be communicated with the first return of the regime: «resta fermo
quanto stabilito dall'articolo 344, comma 1»; a late option is saved by the
remissione in bonis. -/
def opzioneValidaC (comunicataInTempo : Bool) (r : RemissioneInBonis) : Bool :=
  comunicataInTempo || Adempimenti.opzioneValida (remissioneInBonis r)

theorem opzioneValidaC_tardiva (r : RemissioneInBonis) :
    opzioneValidaC false r = Adempimenti.opzioneValida (remissioneInBonis r) := by
  simp [opzioneValidaC]

example : opzioneValidaC false
    { violazioneConstatataOAccessiNoti := false, requisitiSostanziali := true, adempimento := ⟨2027, 9, 30⟩,
      terminePrimaDichiarazioneUtile := ⟨2027, 10, 31⟩, sanzioneMinimaVersataSenzaCompensazione := true } = true := by
  decide

/-! ## Artt. 181, 185, 186 ← artt. 179, 193 -/

/-- @fonte tu_adempimenti 181 5
@collega tu_adempimenti 193 1
CDD data held by AML-obliged entities «diversi da quelli previsti
dall'articolo 193»: whether the holder is an art. 193 reporting institution is
computed from art. 193 c. 1. -/
def tramiteGuardiaFinanzaC (detentoreArt3_231 : Bool) (detentore : Istituzione) : Bool :=
  tramiteGuardiaFinanza detentoreArt3_231 (istituzioneObbligata detentore)

theorem tramiteGuardiaFinanzaC_eq (d : Bool) (i : Istituzione) :
    tramiteGuardiaFinanzaC d i = tramiteGuardiaFinanza d (istituzioneObbligata i) := rfl

/-- A foreign branch of an Italian bank is not an art. 193 institution: the
Agenzia goes through the Guardia di finanza. -/
example : tramiteGuardiaFinanzaC true { tipo := .banca, residenteItalia := true, stabileOrgEstero := true } = true := by
  decide

/-- @fonte tu_adempimenti 185 1
@collega tu_adempimenti 179 1
@collega tu_adempimenti 179 3
Spontaneous exchange of «informazioni di cui all'articolo 179, comma 1»:
foreseeably relevant information on a c. 3 tax. -/
def scambioSpontaneoC (casoArt9Direttiva prevedibilmentePertinente : Bool) (p : Prelievo) : Bool :=
  scambioSpontaneo casoArt9Direttiva (informazioneScambiabile prevedibilmentePertinente (impostaInAmbito p))

theorem scambioSpontaneoC_eq (c q : Bool) (p : Prelievo) :
    scambioSpontaneoC c q p = scambioSpontaneo c (informazioneScambiabile q (impostaInAmbito p)) := rfl

example : scambioSpontaneoC true true .iva = false := by decide

/-- @fonte tu_adempimenti 186 1
@collega tu_adempimenti 179 3
Notifications on behalf of another State concern «imposte di cui all'articolo
179, comma 3». -/
def obbligoNotificaPerContoC (presuppostiArt13_4 domanda : Bool) (p : Prelievo) : Bool :=
  obbligoNotificaPerConto presuppostiArt13_4 domanda (impostaInAmbito p)

theorem obbligoNotificaPerContoC_eq (a d : Bool) (p : Prelievo) :
    obbligoNotificaPerContoC a d p = obbligoNotificaPerConto a d (impostaInAmbito p) := rfl

example : obbligoNotificaPerContoC true true .impostaGenerica = true := by decide

/-! ## Artt. 235, 238 ← artt. 234, 230 (DAC8) -/

/-- @fonte tu_adempimenti 235 1
@collega tu_adempimenti 234 1
@collega tu_adempimenti 234 2
A self-certification obtained for other purposes may be used if it meets
art. 234: c. 1 for natural persons, c. 2 for entities. -/
def autocertRiutilizzabileC (a : Cripto.Autocertificazione) (personaFisica attivaOEsclusa : Bool) : Bool :=
  Cripto.autocertRiutilizzabile
    (if personaFisica then Cripto.autocertPersonaValida a else Cripto.autocertEntitaValida a attivaOEsclusa)

theorem autocertRiutilizzabileC_eq (a : Cripto.Autocertificazione) (p e : Bool) :
    autocertRiutilizzabileC a p e = Cripto.autocertRiutilizzabile
      (if p then Cripto.autocertPersonaValida a else Cripto.autocertEntitaValida a e) := rfl

/-- @fonte tu_adempimenti 238 1
@fonte tu_adempimenti 238 2
@fonte tu_adempimenti 238 3
@collega tu_adempimenti 230 1
@collega tu_adempimenti 230 3
@collega tu_adempimenti 230 7
A provider «esonerato ai sensi dell'articolo 230, commi da 3 a 8» is one that
art. 230 does not subject to the section although it is bound in Italy under
c. 1 b) (`gestoreObbligatoItalia`): computed as «not subject» by art. 230. -/
def termineRegistrazioneGestoreC (anno : Int) (gestoreObbligatoItalia altriStati sceltaItalia : Bool)
    (p : Cripto.Prestatore) : Option ParteB.Data :=
  Cripto.termineRegistrazioneGestore anno gestoreObbligatoItalia altriStati sceltaItalia
    (!Cripto.soggettoSezione p)

theorem termineRegistrazioneGestoreC_eq (n : Int) (g a s : Bool) (p : Cripto.Prestatore) :
    termineRegistrazioneGestoreC n g a s p =
      Cripto.termineRegistrazioneGestore n g a s (!Cripto.soggettoSezione p) := rfl

/-! ## Art. 49 c. 15 e), art. 146 c. 12 ← art. 293 -/

/-- @fonte tu_adempimenti 49 15 e
@collega tu_adempimenti 293 1
ISA reward: «l'anticipazione di almeno un anno … dei termini di decadenza …
previsti dall'articolo 293, comma 1»: the ordinary length is read off art. 293. -/
def termineDecadenzaRidottoC (anniAnticipo : Nat) : Nat :=
  Adempimenti.termineDecadenzaRidotto (anniArt293 .ordinario false) anniAnticipo

theorem termineDecadenzaRidottoC_eq (n : Nat) :
    termineDecadenzaRidottoC n = Adempimenti.termineDecadenzaRidotto (anniArt293 .ordinario false) n := rfl

example : termineDecadenzaRidottoC 0 = 4 ∧ termineDecadenzaRidottoC 2 = 3 := by decide

/-- @fonte tu_adempimenti 146 12
@collega tu_adempimenti 293 1
@collega tu_adempimenti 293 7
Cooperative-compliance reductions (cc. 9–10) «non si cumulano con quella
prevista dall'articolo 293, comma 7»: the ordinary length and the c. 7
reduction are both read off art. 293. -/
def termineAccertamento146C (certificato certTributaria frode tracciabilita : Bool) : Nat :=
  Adempimenti.termineAccertamento (anniArt293 .ordinario false) certificato certTributaria frode
    (anniArt293 .ordinario false - anniArt293 .ordinario tracciabilita)

theorem termineAccertamento146C_eq (a b c t : Bool) :
    termineAccertamento146C a b c t = Adempimenti.termineAccertamento (anniArt293 .ordinario false) a b c
      (anniArt293 .ordinario false - anniArt293 .ordinario t) := rfl

/-- Certified system and tax certification (2 + 1 years) on a tracing VAT
subject (c. 7: 2 years): 2 years, not 0. -/
example : termineAccertamento146C true true false true = 2 := by decide

/-! ## Art. 8 c. 1 ← art. 268 -/

/-- @fonte tu_adempimenti 8 1
@collega tu_adempimenti 268 1
Questionnaires sent «con le modalita' di cui all'articolo 268»: by PEC to the
address in the index that art. 268 c. 1 assigns to the kind of addressee. -/
def questionarioRitualmenteInviatoC (raccomandataAR : Bool) (pec : Option String) (d : DestinatarioDigitale) :
    Bool :=
  Adempimenti.questionarioRitualmenteInviato raccomandataAR (pec == some (indiceDomicilio d))

theorem questionarioRitualmenteInviatoC_eq (r : Bool) (p : Option String) (d : DestinatarioDigitale) :
    questionarioRitualmenteInviatoC r p d =
      Adempimenti.questionarioRitualmenteInviato r (p == some (indiceDomicilio d)) := rfl

/-- A firm reached at its INAD address instead of INI-PEC: not under art. 268. -/
example : questionarioRitualmenteInviatoC false (some "INAD") .impresaOProfessionista = false := by decide

/-! ## Artt. 364–365-bis c. 17 ← art. 293 -/

/-- The art. 293 c. 1 facts of an ordinary return for tax year `anno` (filed
the following year). -/
def periodoOrdinario (anno : Int) : FattiTermine := { caso := .ordinario, annoDichiarazione := anno + 1 }

/-- @fonte tu_adempimenti 364 17
@fonte tu_adempimenti 365 17
@fonte tu_adempimenti 365-bis 17
@collega tu_adempimenti 293 1
«i termini di decadenza per l'accertamento, di cui all'articolo 293»: the term
to be extended is computed by art. 293 for the tax year. -/
def termineAccertamentoCPBC (cfg : ConfigRavvedimento) (anno : Int) (ravveduto : Bool) (f : FattiTermine) :
    ParteB.Data :=
  termineAccertamentoCPB cfg anno ravveduto (ParteB.termineAccertamento f)

theorem termineAccertamentoCPBC_eq (c : ConfigRavvedimento) (a : Int) (r : Bool) (f : FattiTermine) :
    termineAccertamentoCPBC c a r f = termineAccertamentoCPB c a r (ParteB.termineAccertamento f) := rfl

/-- Art. 364 c. 17: «i termini di decadenza per l'accertamento, di cui
all'articolo 293, relativi alle annualita' oggetto di ravvedimento, sono
prorogati al 31 dicembre 2027» (art. 365: «al 31 dicembre 2028»; art.
365-bis: «al 31 dicembre 2029»). Art. 293 c. 1: «entro il 31 dicembre del
quinto anno successivo a quello in cui e' stata presentata la dichiarazione».
For the last year each article lists (2021, 2022, 2023), whose return is
filed the year after, the art. 293 term already falls on the new date: the
«proroga» extends nothing.

Scope (review): this holds for the ordinary five-year term of an ordinary
return (`periodoOrdinario`); with the doubled terms of art. 293 (omitted
return) the base term is later and the proroga is irrelevant for another
reason, and with a shortened term (art. 293 c. 7) it does extend. -/
theorem proroga_c17_vuota_ultimo_anno (d : ParteB.Data) :
    ParteB.termineAccertamento (periodoOrdinario 2021) = cfg364.prorogaRavvedimento ∧ cfg364.anniProroga.contains 2021 ∧
    ParteB.termineAccertamento (periodoOrdinario 2022) = cfg365.prorogaRavvedimento ∧ cfg365.anniProroga.contains 2022 ∧
    ParteB.termineAccertamento (periodoOrdinario 2023) = (cfg365bis d).prorogaRavvedimento ∧
      (cfg365bis d).anniProroga.contains 2023 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩ <;> simp only [cfg365bis] <;> decide

/-- The extension does work for the first years: tax year 2018 under art. 364
moves from 31 Dec 2024 to 31 Dec 2027. -/
example : ParteB.termineAccertamento (periodoOrdinario 2018) = ⟨2024, 12, 31⟩ ∧
    termineAccertamentoCPBC cfg364 2018 true (periodoOrdinario 2018) = ⟨2027, 12, 31⟩ := by decide

end LeanLeggi.Codice.Adempimenti.CollegamentiB
