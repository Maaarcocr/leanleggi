import LeanLeggi.Codice.Versamenti.Art105_120
import LeanLeggi.Codice.Versamenti.Art121_135
import LeanLeggi.Codice.Versamenti.Art223_243
/-!
# TU versamenti, artt. 121–243: links inside the act

Declarations of the second part of TU versamenti that took the result of
another of its articles as an input, computed here from that article's
encoding, with the findings on how the linked provisions interact.
-/
namespace LeanLeggi.Codice.Versamenti.CollegamentiB
open LeanLeggi.Codice LeanLeggi.Codice.Versamenti.ParteB

/-! ## Art. 123 c. 1 — revenues other than those of art. 92 -/

/-- Art. 92 c. 1 covers «i crediti relativi ai tributi erariali e regionali». -/
def entrataArt92 (e : ParteB.Entrata) : Bool :=
  e.tributaria && (e.creditore == .stato || e.creditore == .agenziaFiscale || e.creditore == .regione)

/-- @fonte tu_versamenti 123 1
@collega tu_versamenti 92 1
«Per le entrate diverse da quelle di cui all'articolo 92». -/
def nonIscrivibile123C (e : ParteB.Entrata) (importo : Euro) (sogliaRegolamento : Option Euro) : Bool :=
  nonIscrivibile123 (!entrataArt92 e) importo sogliaRegolamento

theorem nonIscrivibile123C_eq (e : ParteB.Entrata) (i : Euro) (s : Option Euro) :
    nonIscrivibile123C e i s = nonIscrivibile123 (!entrataArt92 e) i s := rfl

/-- Art. 92 and art. 123 together: a 20 euro State tax is not collected
(art. 92: «non superi … euro 30»), a 20 euro municipal tax may go on the
roll (art. 123 stops only «somme inferiori a euro 10,33»). -/
theorem soglie92_123 :
    Versamenti.siProcede (Versamenti.euro 20) false = false ∧
    nonIscrivibile123C { creditore := .comune, tributaria := true } (euroInteri 20) none = false := by
  decide

/-! ## Art. 147 — precautionary measures and art. 177 -/

/-- @fonte tu_versamenti 147 1
@collega tu_versamenti 177 1
@collega tu_versamenti 177 2
Execution on mortgaged real estate «nel rispetto dei limiti di cui
all'articolo 177»: the art. 177 test for real-estate expropriation. -/
def esecuzioneSuImmobileCautelato147 (adottataArt74 agenteHaInCaricoRuolo : Bool) (i : Immobile177)
    (credito : Euro) (iscrizioneIpoteca : Option DataCivile) (debitoEstinto : Bool) (oggi : Giorno) : Bool :=
  esecuzioneSuBeniCautelati147 adottataArt74 agenteHaInCaricoRuolo
    (espropriazioneImmobiliareAmmessa i credito iscrizioneIpoteca debitoEstinto oggi)

theorem esecuzioneSuImmobileCautelato147_eq (a b : Bool) (i : Immobile177) (c : Euro)
    (d : Option DataCivile) (e : Bool) (o : Giorno) :
    esecuzioneSuImmobileCautelato147 a b i c d e o =
      esecuzioneSuBeniCautelati147 a b (espropriazioneImmobiliareAmmessa i c d e o) := rfl

/-! ## Art. 178 c. 2 — mortgage before the art. 177 conditions -/

/-- @fonte tu_versamenti 178 2
@collega tu_versamenti 177 1
@collega tu_versamenti 177 2
The «condizioni per procedere all'espropriazione di cui all'articolo 177,
commi 1 e 2» computed from art. 177 for the debt at the time the mortgage is
to be registered (`ipotecaGiaIscritta` = an earlier art. 178 mortgage). -/
def presuppostoIpoteca178C (i : Immobile177) (credito : Euro) (ipotecaGiaIscritta : Option DataCivile)
    (debitoEstinto : Bool) (oggi : Giorno) : Bool :=
  presuppostoIpoteca178 credito (espropriazioneImmobiliareAmmessa i credito ipotecaGiaIscritta debitoEstinto oggi)

/-- **Art. 178 c. 2 vs art. 177 c. 1 c): a circular condition.** Art. 178 c. 2:
the mortgage may be registered «anche quando non si siano ancora verificate
le condizioni per procedere all'espropriazione di cui all'articolo 177, commi
1 e 2, purche' l'importo complessivo del credito … non sia inferiore
complessivamente a 20.000 euro». Art. 177 c. 1 c): expropriation only if the
credit «supera 120.000 euro» and «e' stata iscritta l'ipoteca di cui
all'articolo 178 e sono decorsi almeno sei mesi dall'iscrizione». Before any
mortgage the art. 177 conditions can never hold, so for the first mortgage
the alternative is void and only the 20,000 euro floor decides. -/
theorem art178c2_condizioni177_circolari (i : Immobile177) (credito : Euro) (e : Bool) (oggi : Giorno) :
    presuppostoIpoteca178C i credito none e oggi = decide (credito ≥ euroInteri 20000) := by
  simp [presuppostoIpoteca178C, presuppostoIpoteca178, espropriazioneImmobiliareAmmessa, sogliaECarenza177c]

/-- Deepened (review): the alternative is void for *every* mortgage, not only
the first: the art. 177 c. 1 c) threshold (credit above 120,000 euro) already
exceeds the art. 178 c. 2 floor of 20,000 euro, so the art. 177 branch of
art. 178 c. 2 never decides anything. -/
theorem art178c2_condizioni177_ridondanti (i : Immobile177) (credito : Euro) (ip : Option DataCivile)
    (e : Bool) (oggi : Giorno) :
    presuppostoIpoteca178C i credito ip e oggi = decide (credito ≥ euroInteri 20000) := by
  simp only [presuppostoIpoteca178C, presuppostoIpoteca178, espropriazioneImmobiliareAmmessa,
    sogliaECarenza177c]
  by_cases h : credito > euroInteri 120000
  · have : credito ≥ euroInteri 20000 := by
      unfold euroInteri at *
      exact Int.le_of_lt (Int.lt_trans (by decide) h)
    simp [this]
  · simp [h]

/-- @fonte tu_versamenti 178 4
@collega tu_versamenti 177 1
@collega tu_versamenti 177 2 -/
def ipotecaIscrivibile178C (termine146Decorso : Bool) (i : Immobile177) (credito : Euro)
    (ipotecaGiaIscritta : Option DataCivile) (comunicazionePreventiva : Option Giorno) (pagato : Bool)
    (oggi : Giorno) : Bool :=
  ipotecaIscrivibile178 termine146Decorso credito
    (espropriazioneImmobiliareAmmessa i credito ipotecaGiaIscritta pagato oggi) comunicazionePreventiva pagato oggi

/-! ## Art. 199 c. 11 — interest on mutual-assistance claims -/

/-- Art. 111 interest on `importo` for `giorni` days at `tassoBp` (the rate
formula of art. 111 without its sixty-day grace). -/
def interessiArt111Giorni (importo : Euro) (tassoBp : Int) (giorni : Nat) : Euro :=
  importo * tassoBp * (giorni : Int) / (10000 * 365)

/-- After the sixty days of art. 101 c. 4, art. 111 is exactly that formula. -/
theorem interessiArt111Giorni_coerente (importo : Euro) (t : Int) (n p : Int) (h : p > n + 60) :
    Versamenti.interessiMora importo 0 0 t n p = interessiArt111Giorni importo t (p - n).toNat := by
  have h1 : ¬ p ≤ Versamenti.scadenzaPagamentoCartella n := by
    simp only [Versamenti.scadenzaPagamentoCartella]; omega
  have h2 : ((p - n).toNat : Int) = p - n := Int.toNat_of_nonneg (by omega)
  simp [Versamenti.interessiMora, h1, interessiArt111Giorni, h2]

/-- @fonte tu_versamenti 199 11
@collega tu_versamenti 111 1
«Gli interessi di mora di cui all'articolo 111 … a partire dalla data di
ricevimento della domanda di recupero». -/
def interessiMora199C (importo : Euro) (tassoBp : Int) (ricevimento pagamento : Giorno) : Euro :=
  interessiMora199 (interessiArt111Giorni importo tassoBp) ricevimento pagamento

theorem interessiMora199C_esempio : interessiMora199C 3650000 400 0 365 = 146000 := by decide

/-! ## Art. 213 c. 3 a) — the art. 146 avviso -/

/-- @fonte tu_versamenti 213 3 a
@collega tu_versamenti 146 2
«preceduta, ove previsto, dalla notificazione dell'avviso di intimazione di
cui all'articolo 146»: the avviso is required when a year has passed since
service of the cartella. -/
def avvisoPreventivo213C (notificaCartella : DataCivile) (oggi : Giorno) (avvisoNotificato : Bool) : Bool :=
  avvisoPreventivo213 (avvisoNecessario146 notificaCartella oggi) avvisoNotificato

theorem avvisoPreventivo213C_eq (n : DataCivile) (o : Giorno) (a : Bool) :
    avvisoPreventivo213C n o a = avvisoPreventivo213 (avvisoNecessario146 n o) a := rfl

/-! ## Artt. 216–217 — early discharge of art. 211 c. 2 -/

/-- @fonte tu_versamenti 216 2
@collega tu_versamenti 211 2
«Nei soli casi di cui all'articolo 211, comma 2» computed from art. 211 c. 2. -/
def inizioVerifica216C (q : ParteB.Quota) (m : MotivoDiscaricoAnticipato) : Giorno :=
  inizioVerifica216 q (discaricoAnticipatoAmmesso211 q m)

theorem inizioVerifica216C_eq (q : ParteB.Quota) (m : MotivoDiscaricoAnticipato) :
    inizioVerifica216C q m = inizioVerifica216 q (discaricoAnticipatoAmmesso211 q m) := rfl

/-- @fonte tu_versamenti 217 2
@collega tu_versamenti 211 2 -/
def inizioVerifica217C (q : ParteB.Quota) (m : MotivoDiscaricoAnticipato) (oggi : Giorno) : Giorno :=
  inizioVerifica217 (discaricoAnticipatoAmmesso211 q m) oggi

/-- **Art. 217 c. 2 second period can never apply.** Art. 217 c. 1 concerns
quotas «affidate agli agenti dal 1° gennaio 2000 al 31 dicembre 2024»; its c. 2:
«Nei soli casi di cui all'articolo 211, comma 2, le quote oggetto della
comunicazione ivi prevista possono essere sottoposte immediatamente alla
predetta verifica». Art. 211 c. 2 allows that communication only for «quote
che le sono state affidate dal 1° gennaio 2025». No art. 217 quota can be the
object of it: the check always starts on 31 December 2031. -/
theorem art217c2_rinvio_211c2_vuoto (q : ParteB.Quota) (m : MotivoDiscaricoAnticipato) (oggi : Giorno)
    (h : q.affidamento.num ≤ (DataCivile.mk 2024 12 31).num) :
    discaricoAnticipatoAmmesso211 q m = false ∧ inizioVerifica217C q m oggi = trentunoDicembre 2031 := by
  have h2 : dal2025 q = false := by
    have hlt : (DataCivile.mk 2024 12 31).num < (DataCivile.mk 2025 1 1).num := by decide
    have h' : q.affidamento.num < (DataCivile.mk 2025 1 1).num := Int.lt_of_le_of_lt h hlt
    simp only [dal2025, decide_eq_false_iff_not]
    exact Int.not_le.mpr h'
  have h3 : discaricoAnticipatoAmmesso211 q m = false := by simp [discaricoAnticipatoAmmesso211, h2]
  exact ⟨h3, by simp [inizioVerifica217C, inizioVerifica217, h3]⟩

/-! ## Art. 238 c. 1 c) — AGEA payments and art. 43 c. 2 -/

/-- @fonte tu_versamenti 238 1 c
@collega tu_versamenti 43 2
The art. 43 c. 2 withholding with the interpretation of art. 238 c. 1 c):
AGEA, paying agencies and casse di conguaglio do not pay «contributi». -/
def ritenutaContributi238 (c : Versamenti.Contributo) (erogatoreAgeaOrganismoPagatoreOCassa : Bool) : Euro :=
  if contributoPerRitenuta238c erogatoreAgeaOrganismoPagatoreOCassa then Versamenti.ritenutaContributi c else 0

theorem ritenutaContributi238_agea (c : Versamenti.Contributo) : ritenutaContributi238 c true = 0 := rfl

theorem ritenutaContributi238_eq (c : Versamenti.Contributo) :
    ritenutaContributi238 c false = Versamenti.ritenutaContributi c := rfl

end LeanLeggi.Codice.Versamenti.CollegamentiB
