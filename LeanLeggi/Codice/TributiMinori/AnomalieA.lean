import LeanLeggi.Codice.TributiMinori.Art001_023
import LeanLeggi.Codice.TributiMinori.Art024_037
import LeanLeggi.Codice.TributiMinori.Art038_050
import LeanLeggi.Codice.TributiMinori.Art051_061
import LeanLeggi.Codice.TributiMinori.Art083_100
/-!
# TU tributi erariali minori: anomalies, proved over the encodings

Each theorem states, over the Lean encodings of the articles, an oddity of
the text (dead text, a reference to the wrong provision, a cliff or an
inverted exception). The docstrings quote the provisions involved.
-/
namespace LeanLeggi.Codice.TributiMinori.AnomalieA
open LeanLeggi.Codice LeanLeggi.Codice.TributiMinori

/-! ## Art. 12 c. 2 vs c. 8 — dead percentage -/

/-- Art. 12 c. 2: «gli assicuratori versano, altresi', a titolo di acconto una
somma pari al 12,5 per cento dell'imposta dovuta per l'anno precedente».
Art. 12 c. 8: «La percentuale della somma da versare … e' elevata all'85 per
cento per l'anno 2019, al 90 per cento per l'anno 2020 e al 100 per cento a
decorrere dall'anno 2021». The TU applies from 2027 (art. 100), so the
12,5 % of c. 2 never governs any year in which the TU applies. -/
theorem acconto_12_5_lettera_morta (anno : Nat) (h : anno ≥ 2019) :
    percentualeAcconto anno ≠ 1250 := by
  unfold percentualeAcconto
  by_cases h1 : anno ≥ 2021
  · simp [h1]
  · by_cases h2 : anno = 2020
    · subst h2; decide
    · have h3 : anno = 2019 := by omega
      subst h3; decide

/-- From 2021 (hence for every year of application of the TU) the advance is
the whole of the previous year's tax, net of motor liability. -/
theorem acconto_integrale (anno : Nat) (h : anno ≥ 2021) (t rc : Euro) :
    accontoDovuto anno t rc = applicaPB (t - rc) 10000 := by
  simp [accontoDovuto, acconto, percentualeAcconto, h]

/-! ## Art. 39 c. 1 a) — cliff of the per-kg rate -/

/-- Art. 39 c. 1 a): «aeroplani con peso massimo al decollo: 1) fino a 1.000
kg: euro 0,75 al kg; 2) fino a 2.000 kg: euro 1,25 al kg; …». The bracket rate
applies to the whole weight, so one extra kilogram above 1.000 kg raises the
tax from 750 € to 1.251,25 €. -/
theorem aeroplano_scalino_1000 :
    impostaAeroplano 1000 = 75000 ∧ impostaAeroplano 1001 = 125125 ∧
    impostaAeroplano 1001 - impostaAeroplano 1000 > 50000 := by decide

/-- The same cliff at every bracket: e.g. 2.000 kg pay 2.500 €, 2.001 kg pay
8.004 €; and a heavier aircraft can pay more than a lighter one by far more
than the rate of one kilogram. -/
theorem aeroplano_scalino_2000 :
    impostaAeroplano 2000 = 250000 ∧ impostaAeroplano 2001 = 800400 := by decide

/-! ## Art. 61 c. 3 — «agevolazioni di cui all'articolo 59» -/

/-- Art. 61 c. 3 authorises the exchange of data «ai soggetti beneficiari
delle agevolazioni di cui all'articolo 59»; art. 59 c. 1 only lets pension
payers «trattengono l'importo del canone … in un numero massimo di undici
rate senza applicazione di interessi»: the instalments always add up to the
whole canone, so art. 59 grants no relief on the amount. The relief on the
canone is the over-75 abolition of art. 54-ter (the source law, L. 208/2015
art. 1 c. 154, referred to L. 244/2007 art. 1 c. 132, now art. 54-ter). -/
theorem art59_nessuna_riduzione (anno : Nat) (reddito : Euro) (richiesta : Option Data) :
    (trattenutaPensione anno reddito richiesta canoneAnnuo).map somma = none ∨
    (trattenutaPensione anno reddito richiesta canoneAnnuo).map somma = some canoneAnnuo := by
  unfold trattenutaPensione
  split
  · split
    · right; decide
    · left; rfl
  · left; rfl

/-- By contrast art. 54-ter does relieve: an eligible over-75 is exempt. -/
theorem art54ter_agevola :
    esenteOver75 2027 ⟨80, 700000, false, true⟩ = true := by decide

/-! ## Art. 41 c. 4 — Italian cadastral category of a foreign property -/

/-- Cadastral categories relevant to art. 41 c. 4. -/
inductive CategoriaCatastale | A1 | A8 | A9 | altra
  deriving DecidableEq, Repr

/-- The Italian cadastre classifies only properties situated in Italy: a
property abroad has no Italian category (fact of the cadastral law, input). -/
def categoriaInCatastoItaliano (situatoInItalia : Bool) (c : CategoriaCatastale) :
    Option CategoriaCatastale :=
  if situatoInItalia then some c else none

/-- Literal test of art. 41 c. 4: «a eccezione delle unita' immobiliari che
in Italia risultano classificate nelle categorie catastali A/1, A/8 e A/9». -/
def eccezioneLusso41c4 (situatoInItalia : Bool) (c : CategoriaCatastale) : Bool :=
  match categoriaInCatastoItaliano situatoInItalia c with
  | some .A1 | some .A8 | some .A9 => true
  | _ => false

/-- Art. 41 c. 1 taxes «immobili situati all'estero»; read literally, c. 4's
exception for units that «in Italia risultano classificate» A/1, A/8, A/9
never applies to them, so every foreign main residence would be excluded
and the reduced 0,4 % rate and the 200 € deduction would be dead text. The
encoding (`categoriaLusso` in `ImmobileEstero`) reads it as «would be
classified». -/
theorem eccezioneLusso_mai_estero (c : CategoriaCatastale) :
    eccezioneLusso41c4 false c = false := by
  cases c <;> rfl

/-! ## Artt. 13 c. 3 and 20 c. 3 — «articolo 1, comma 1, lettera e)» -/

/-- Art. 13 c. 3 (goods carried from or to Italy) sends the report to the
office of the contraente «o, nell'ipotesi di cui all'articolo 1, comma 1,
lettera e), la ditta o persona assicurata»; art. 20 c. 3 makes jointly liable,
«per le assicurazioni previste dall'articolo 1, comma 1, lettera e)», «la ditta
o persona per conto della quale e' fatta l'assicurazione». Insurance «per
conto» of others on goods is lettera d) («stipulate per conto di soggetti
domiciliati … in Italia»); lettera e) covers only damage insurance «diverse da
quelle indicate alle lettere a), b), c) e d)». So no goods-transport insurance
falls under lettera e): the hypothesis named by art. 13 c. 3 is empty. -/
theorem merci_mai_lettera_e (a : Assicurazione) (h : a.ramo = .merciTrasportate) :
    soggetta1e a = false := by
  simp [soggetta1e, h]

/-- And an insurance taxable under lettera d) is never under lettera e). -/
theorem lettere_d_e_disgiunte (a : Assicurazione) (h : soggetta1d a = true) :
    soggetta1e a = false := by
  cases hr : a.ramo <;> simp_all [soggetta1d, soggetta1e]

/-! ## Art. 1 c. 5 — inverted exception for on-land storage -/

/-- Art. 1 c. 5: reduced rate of 0,05 % for marine risks of Italian ships,
«a eccezione dei prolungamenti di dette assicurazioni rilasciati per
concedere garanzia per giacenze a terra che non superino la durata di
sessanta giorni». Read literally, a short storage extension (≤ 60 days) loses
the reduced rate while a longer one keeps it. -/
theorem giacenza_breve_esclusa_lunga_agevolata :
    aliquotaNavigazioneMarittima ⟨2027, 1, 1⟩ true (some 30) = none ∧
    aliquotaNavigazioneMarittima ⟨2027, 1, 1⟩ true (some 90) = some 5 := by decide

/-! ## Art. 28-ter — transitional deadlines before the TU applies -/

/-- Art. 28-ter c. 1: «Entro il 21 marzo 2003 gli apparecchi … installati
prima del 1° gennaio 2003, devono essere denunciati»; c. 3: «Entro il 30
giugno 2004 sono individuati … uno o piu' concessionari». Art. 100: «Le
disposizioni del presente testo unico si applicano a decorrere dal 1°
gennaio 2027». Both deadlines expired before the TU applies: dead text. -/
theorem scadenze_28ter_anteriori :
    tuApplicabile ⟨2003, 3, 21⟩ = false ∧ tuApplicabile ⟨2004, 6, 30⟩ = false := by decide

end LeanLeggi.Codice.TributiMinori.AnomalieA
