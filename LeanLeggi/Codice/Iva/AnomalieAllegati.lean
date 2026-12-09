import LeanLeggi.Codice.Iva.AliquoteTabelle
/-!
# TU IVA: anomalies inside the annexed tables and between tables and articles

Each theorem is proved over the encodings of `TabellaA_Parte1`–`4`,
`TabelleBCD` and `AliquoteTabelle` (or over a literal reading stated here).
-/
namespace LeanLeggi.Codice.Iva.AnomalieAllegati
open LeanLeggi.Codice LeanLeggi.Codice.Iva LeanLeggi.Codice.Iva.Allegati

/-! ## 1. One customs heading, two goods: 0405 is butter in II.2 and eggs in IV.15 -/

/-- Tabella A, parte II, n. 2): «burro, formaggi e latticini (v.d. ex 0405 -
0406)» (also parte I, n. 10)); parte IV, n. 15): «uova di volatili in guscio,
fresche o conservate (v. d. ex 0405 ex 0407)». Heading 0405 is cited for butter
at 4 % and for eggs at 10 %: n. 15) keeps the numbering of the old nomenclature
(where 04.05 was eggs), the others the current one (0405 butter, 0407 eggs).
Under note (*), classification follows customs law, so the «ex 0405» of n. 15)
matches no egg. -/
theorem voce0405_burro_e_uova :
    (⟨405, true⟩ : VoceDoganale) ∈ vociDoganaliII .n2_burroFormaggiLatticini ∧
    (⟨405, true⟩ : VoceDoganale) ∈ vociDoganaliIV .n15_uovaInGuscio ∧
    (⟨405, true⟩ : VoceDoganale) ∈ vociDoganaliI .n10_burroFormaggiLatticini ∧
    aliquotaParteII .n2_burroFormaggiLatticini = some 4 ∧ aliquotaParteIV .n15_uovaInGuscio = some 10 := by
  decide

/-! ## 2. Crude edible vegetable oils: 4 % (II.11) or 10 % (IV.50) -/

/-- Literal reading of parte II, n. 11): «olio d'oliva, oli vegetali destinati
all'alimentazione umana od animale, compresi quelli greggi destinati
direttamente alla raffinazione per uso alimentare». -/
def olioII11Letterale (olioOliva vegetaleAlimentare : Bool) : Bool := olioOliva || vegetaleAlimentare

/-- Literal reading of parte IV, n. 50): «oli vegetali greggi destinati
all'alimentazione umana od animale». -/
def olioIV50Letterale (vegetaleAlimentare greggio : Bool) : Bool := vegetaleAlimentare && greggio

/-- A crude vegetable oil destined to food is literally in both II.11 (4 %) and
IV.50 (10 %). The encoding resolves it through the «compresi» clause: crude
oils at 4 % only when destined directly to refining for food. -/
theorem olio_greggio_doppia_aliquota :
    olioII11Letterale false true = true ∧ olioIV50Letterale true true = true ∧
    aliquotaParteII (.n11_oliAlimentari (.vegetale true false)) = none ∧
    aliquotaParteII (.n11_oliAlimentari (.vegetale true true)) = some 4 ∧
    aliquotaParteIV .n50_grassiAnimaliOliVegetaliGreggi = some 10 := by decide

/-! ## 3. Fresh milk: 4 % (II.1) and 10 % (IV.12) -/

/-- Parte II, n. 1): «latte fresco, non concentrato ne' zuccherato, destinato al
consumo alimentare, confezionato per la vendita al minuto, sottoposto a
pastorizzazione ...» at 4 %; parte IV, n. 12): «yogurt, kephir, latte fresco,
latte cagliato ...» at 10 %, without conditions. Retail pasteurised fresh milk is
in both; the special entry (II.1) must prevail, and IV.12 keeps the fresh milk
not packaged for retail or not treated. -/
theorem latte_fresco_due_voci :
    aliquotaParteII (.n1_latteFresco true true) = some 4 ∧
    aliquotaParteIV .n12_yogurtLatteFresco = some 10 ∧
    aliquotaParteII (.n1_latteFresco false true) = none := by decide

/-! ## 4. Hybrid engines in II.24: two cylinder limits -/

/-- Literal limits of parte II, n. 24): «di cilindrata fino a 2.000 centimetri
cubici se con motore a benzina o ibrido, a 2.800 centimetri cubici se con motore
diesel o ibrido». A hybrid matches both clauses. -/
def limiteIbridoClausola1 (cc : Nat) : Bool := cc ≤ 2000
def limiteIbridoClausola2 (cc : Nat) : Bool := cc ≤ 2800

/-- A 2,500 cc hybrid is within the second clause and outside the first. The
encoding reads «ibrido» as petrol-hybrid in the first clause and diesel-hybrid
in the second. -/
theorem ibrido_due_limiti :
    limiteIbridoClausola1 2500 = false ∧ limiteIbridoClausola2 2500 = true ∧
    limitiII24 .ibridoBenzina 2500 0 = false ∧ limitiII24 .ibridoDiesel 2500 0 = true := by decide

/-! ## 5. Entries of tabella A overridden by art. 35 c. 1 -/

/-- Art. 35 c. 1 d): «le preparazioni di alimenti utilizzati nell'alimentazione
di cani e gatti ... anche se nella tabella A, parte II, numero 18)» are at the
ordinary rate; parte II, n. 18) lists «mangimi semplici di origine vegetale» at
4 % (parte IV, n. 86) already excludes «gli alimenti per cani o gatti
condizionati per la vendita al minuto»). The table entry alone gives 4 %. -/
theorem cani_gatti_tabella_vs_art35 :
    aliquotaIva (some (.parteII (.n18_mangimi .sempliceVegetale))) = 4 ∧
    aliquotaIva (some (.parteII (.n18_mangimi .sempliceVegetale))) none (some .d_alimentiCaniGatti) = 22 ∧
    aliquotaParteIV (.n86_foraggiMelassatiPreparazioni true) = none := by decide

/-- Art. 35 c. 1 c): «le cessioni e le importazioni di acque minerali e di birra»
at the ordinary rate; parte IV, n. 79): «acqua (v. d. ex 2201)» at 10 %, and
heading 2201 is the heading of mineral waters. -/
theorem acque_minerali_vs_IV79 :
    vociDoganaliIV .n79_acqua = [⟨2201, true⟩] ∧
    aliquotaIva (some (.parteIV .n79_acqua)) = 10 ∧
    aliquotaIva (some (.parteIV .n79_acqua)) none (some .c_acqueMineraliBirra) = 22 := by decide

/-! ## 6. Motorcycles: the 350 cc cliff of tabella B, d) in art. 58 -/

/-- Tabella B, d): «motocicli per uso privato con motore di cilindrata superiore
a 350 centimetri cubici»; art. 58 c. 1 c) gives 40 % deduction to road vehicles
«diversi da quelli di cui alla tabella B, lettera d)», while b) admits tabella B
goods only «se i beni formano oggetto dell'attivita' propria dell'impresa». A
motorcycle used also privately by a business that does not trade in them: 40 %
at 350 cc, 0 % at 351 cc. The second pair (100 % against 0 % when used
exclusively in the business) holds only if «per uso privato» in tabella B, d)
names the vehicle's class rather than its actual use: read as actual use, a
motorcycle used only in the business is outside tabella B and gets 100 % at any
cylinder capacity. -/
theorem moto_350_scalino :
    percentualeDetraibileArt58 (beneArt58 (some (.d_motociclo true 350)) true) { attivitaPropria := false } = 40 ∧
    percentualeDetraibileArt58 (beneArt58 (some (.d_motociclo true 351)) true) { attivitaPropria := false } = 0 ∧
    percentualeDetraibileArt58 (beneArt58 (some (.d_motociclo true 350)) true)
      { attivitaPropria := false, usoEsclusivo := true } = 100 ∧
    percentualeDetraibileArt58 (beneArt58 (some (.d_motociclo true 351)) true)
      { attivitaPropria := false, usoEsclusivo := true } = 0 := by decide

/-! ## 7. Note (**) to parte I against art. 133 c. 1: which rate the farmer charges -/

/-- Note (**) to tabella A, parte I: «Per le cessioni dei prodotti agricoli e
ittici indicati in tale parte della tabella, effettuate dai produttori agricoli
e ittici di cui all'articolo 133, si applicano le aliquote corrispondenti a
quelle di compensazione forfettaria». Art. 133 c. 1: «L'imposta si applica con
le aliquote proprie dei singoli prodotti, salva l'applicazione delle aliquote
corrispondenti alle percentuali di compensazione» only for passages to the
c. 2 c) bodies and for sales by the c. 5 subjects. The note (which reproduces
the pre-1998 wording of art. 34 D.P.R. 633/1972) makes the compensation
percentage the rate of every such sale; the article makes it the deduction and
keeps the product's own rate. Honey (own rate 10 %) with a hypothetical 4 %
compensation percentage on a 1,000 euro sale to an ordinary buyer: 40 euro of
tax under the note, 100 euro under art. 133. -/
theorem nota_parteI_vs_art133 :
    aliquotaProduttoreAgricolo .n12_mieleNaturale true 4 = some 4 ∧
    ParteB.regimeSpecialeAgricolo (cessioneAgricola .n12_mieleNaturale 100000 10 4) = (10000, 4000) ∧
    pct 100000 4 100 = 4000 := by decide

/-!
Leads checked and found consistent (no theorem): the cross-references of the
tables to articles of the TU (art. 37 c. 1 q), t), u), v), z), ee); artt. 81,
87, 133, 143; art. 34 c. 2) and to other entries (II.22 → II.19, II.26 → II.23–25,
II.30 → II.19–20, IV.100 → IV.104, IV.110–111 → IV.109, IV.112 → III.3,
IV.114 → II.19, IV.117 → IV.114, III.8 → tabella D a)–c)) all point to existing
provisions with matching content; the reference of II.19 to «nota I
all'articolo 1 della tariffa, parte I» of the registro annex matches that note.
Textual slips: II.34 «elezioni della Camera e dei Senato»; tabella C n. 4)
«concerti vocali strumentali» against IV.104 «concerti vocali e strumentali»;
tabella D a) «fotografie eseguite dell'artista»; IV.114 and IV.115 printed on
one line.
-/

end LeanLeggi.Codice.Iva.AnomalieAllegati
