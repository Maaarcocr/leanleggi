import LeanLeggi.Codice.Base
/-!
# TU versamenti e riscossione (D.Lgs. 33/2025): shared vocabulary (artt. 1–120)

Money in euro cents (`Euro`), days as `Giorno` (an integer day count from an
arbitrary origin), calendar dates as `Data` when the text fixes a day of a
month («entro il giorno 16 del mese di scadenza»).
-/
namespace LeanLeggi.Codice.Versamenti
open LeanLeggi.Codice

/-- Whole euros to cents. -/
def euro (n : Int) : Euro := n * 100

/-- A calendar date. -/
structure Data where
  anno : Nat
  mese : Nat
  giorno : Nat
  deriving DecidableEq, Repr

/-- Lexicographic order on dates. -/
def Data.leq (a b : Data) : Bool :=
  a.anno < b.anno || (a.anno == b.anno && (a.mese < b.mese || (a.mese == b.mese && a.giorno ≤ b.giorno)))

/-- The day-16 deadline of a given month («entro il giorno 16»). -/
def giorno16 (anno mese : Nat) : Data := ⟨anno, mese, 16⟩

/-- «Se il termine scade di sabato o di giorno festivo il versamento e'
tempestivo se effettuato il primo giorno lavorativo successivo.» Given the
nominal deadline (as a day count), the calendar predicate `lavorativo`
(an input: weekdays that are not holidays) and the payment day, says whether
the payment is on time. The search is bounded by 10 days (no run of
non-working days in the Italian calendar is that long). -/
def primoLavorativoDal (lavorativo : Giorno → Bool) (d : Giorno) : Giorno :=
  let rec go : Nat → Giorno → Giorno
    | 0, g => g
    | n + 1, g => if lavorativo g then g else go n (g + 1)
  go 10 d

def tempestivo (lavorativo : Giorno → Bool) (scadenza pagamento : Giorno) : Bool :=
  pagamento ≤ primoLavorativoDal lavorativo scadenza

/-- Who pays a tax (art. 1 c. 1 a): taxpayer, substitute, responsible. -/
inductive Obbligato
  | contribuente | sostituto | responsabile
  deriving DecidableEq, Repr

/-- Kind of a debt or credit in the unified payment system (art. 3 c. 5,
letters a–o). -/
inductive VoceF24
  | a_impostRedditiAddizionaliRitenute
  | b_iva
  | c_sostitutive
  | d_irapAddizionaleRegionale
  | e_tributiMinoriTitoloV
  | f_contributiGestioni
  | g_contributiDatoriCommittenti
  | h_premiInail
  | i_interessiRateali
  | l_altreEntrateDM
  | m_incrementoAddizionaleComunaleInps
  | n_concessioniGovernative
  | o_tasseScolastiche
  deriving DecidableEq, Repr

/-- Sum of a list of amounts. -/
def somma (xs : List Euro) : Euro := xs.foldl (· + ·) 0

end LeanLeggi.Codice.Versamenti
