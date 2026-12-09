import LeanLeggi.Codice.ImposteRedditi.VocabolarioA
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), artt. 11–18
Determinazione dell'imposta e detrazioni.

Amounts are euro cents. Unless stated, `r` is the reddito complessivo as each
article defines it (artt. 12 c. 6, 13 c. 9, 14 c. 9, 18 c. 7: net of the main
home and its appurtenances).
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteA
set_option linter.constructorNameAsVariable false
open LeanLeggi.Codice

/-! ## Art. 11 — Determinazione dell'imposta -/

/-- @fonte tu_imposte_redditi 11 1
«L'imposta lorda e' determinata applicando al reddito complessivo, al netto
degli oneri deducibili indicati nell'articolo 10, le seguenti aliquote per
scaglioni»: a) up to 28,000, 23%; b) 28,000–50,000, 33%; c) over 50,000, 43%. -/
def impostaLorda (complessivo oneriDeducibili : Euro) : Euro :=
  scaglioniIrpef (complessivo - oneriDeducibili)

theorem impostaLorda_esempio : impostaLorda 6000000 0 = 644000 + 726000 + 430000 := by decide

/-- Composition of the reddito complessivo, for art. 11 cc. 2–3. -/
structure ComposizioneReddito where
  /-- only pension income, land income and the main home concur (c. 2) -/
  soloPensioniTerreniAbitazione : Bool
  pensioni : Euro
  /-- pensions «goduti per l'intero anno» -/
  pensioniInteroAnno : Bool
  terreni : Euro
  /-- only redditi fondiari of art. 27 concur (c. 3) -/
  soloFondiari : Bool
  fondiari : Euro

/-- @fonte tu_imposte_redditi 11 2
«Se alla formazione del reddito complessivo concorrono soltanto redditi di
pensione non superiori a euro 7.500, goduti per l'intero anno, redditi di
terreni per un importo non superiore a euro 185,92 e il reddito dell'unita'
immobiliare adibita ad abitazione principale …, l'imposta non e' dovuta.» -/
def nonDovutaPensionati (c : ComposizioneReddito) : Bool :=
  c.soloPensioniTerreniAbitazione && c.pensioni ≤ 750000 && c.pensioniInteroAnno
    && c.terreni ≤ 18592

/-- @fonte tu_imposte_redditi 11 3
«Se alla formazione del reddito complessivo concorrono soltanto redditi
fondiari di cui all'articolo 27 di importo complessivo non superiore a euro
500, l'imposta non e' dovuta.» -/
def nonDovutaFondiari (c : ComposizioneReddito) : Bool :=
  c.soloFondiari && c.fondiari ≤ 50000

/-- @fonte tu_imposte_redditi 11 4
«L'imposta netta e' determinata operando sull'imposta lorda, fino alla
concorrenza del suo ammontare, le detrazioni previste negli articoli 12, 13,
14, 15, 16 e 17 nonche' in altre disposizioni di legge.» -/
def impostaNetta (lorda : Euro) (detrazioni : List Euro) : Euro :=
  max 0 (lorda - somma detrazioni)

/-- What the taxpayer does with excess credits (c. 5). -/
inductive SceltaEccedenza | riporto | rimborso
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 11 5
«Dall'imposta netta si detrae l'ammontare dei crediti d'imposta spettanti …
a norma dell'articolo 185.» An excess is, at the taxpayer's choice, carried
to the next period or refunded in the return.
Returns (tax still due, carried forward, refund). -/
def applicaCrediti (netta creditiArt185 : Euro) (s : SceltaEccedenza) : Euro × Euro × Euro :=
  let ecc := max 0 (creditiArt185 - netta)
  (max 0 (netta - creditiArt185),
   if s = .riporto then ecc else 0,
   if s = .rimborso then ecc else 0)

/-! ## Art. 12 — Detrazioni per carichi di famiglia -/

/-- @fonte tu_imposte_redditi 12 6
«Ai fini del comma 1 il reddito complessivo e' assunto al netto del reddito
dell'unita' immobiliare adibita ad abitazione principale e … pertinenze». -/
def redditoPerDetrazioni (complessivo abitazionePrincipale : Euro) : Euro :=
  complessivo - abitazionePrincipale

/-- @fonte tu_imposte_redditi 12 5
Third and fourth periods: for c. 1 c) and d) a ratio «pari a zero, minori di
zero o uguali a uno» gives no detrazione; otherwise the ratio is taken to
four decimals (`rapporto4`). Applies `rho` to `importo`. -/
def applicaRapportoCD (importo rho : Int) : Euro :=
  if rho ≤ 0 || rho = 10000 then 0 else applica4 importo rho

/-- @fonte tu_imposte_redditi 12 1 a
Spouse «non legalmente ed effettivamente separato»: 1) 800 minus 110 × r/15,000
up to 15,000; 2) 690 from 15,000 to 40,000; 3) 690 × (80,000 − r)/40,000 up
to 80,000. With c. 5: ratio of 1) equal to one gives 690; ratios of 1) and
3) equal to zero give nothing. -/
def detrazioneConiuge (r : Euro) : Euro :=
  if r ≤ 1500000 then
    let rho := rapporto4 r 1500000
    if rho = 10000 then 69000 else if rho = 0 then 0 else 80000 - applica4 11000 rho
  else if r ≤ 4000000 then 69000
  else if r ≤ 8000000 then
    let rho := rapporto4 (8000000 - r) 4000000
    if rho = 0 then 0 else applica4 69000 rho
  else 0

/-- @fonte tu_imposte_redditi 12 5
First and second periods, as applied in `detrazioneConiuge`: ratio of
c. 1 a) 1) equal to one gives 690; ratios of 1) and 3) equal to zero give
nothing. -/
theorem c5_coniuge_uno : detrazioneConiuge 1500000 = 69000 := by decide
theorem c5_coniuge_zero : detrazioneConiuge 0 = 0 := by decide

/-- @fonte tu_imposte_redditi 12 1 b
Increase of the spouse detrazione: 10, 20, 30, 20, 10 euro on the bands
29,000–29,200, –34,700, –35,000, –35,100, –35,200 (lower bound excluded). -/
def maggiorazioneConiuge (r : Euro) : Euro :=
  if 2900000 < r ∧ r ≤ 2920000 then 1000
  else if 2920000 < r ∧ r ≤ 3470000 then 2000
  else if 3470000 < r ∧ r ≤ 3500000 then 3000
  else if 3500000 < r ∧ r ≤ 3510000 then 2000
  else if 3510000 < r ∧ r ≤ 3520000 then 1000
  else 0

/-- A child, for art. 12 c. 1 c). -/
structure Figlio where
  eta : Nat
  /-- disability under art. 3 L. 104/1992 -/
  disabile : Bool

/-- @fonte tu_imposte_redditi 12 1 c
First period: the detrazione is for children «di eta' pari o superiore a 21
anni ma inferiore a 30 anni, nonche' per ciascun figlio di eta' pari o
superiore a 30 anni con disabilita'» (natural, adopted, fostered children and
those of a deceased spouse included). -/
def figlioDaDiritto (f : Figlio) : Bool :=
  (21 ≤ f.eta && f.eta < 30) || (30 ≤ f.eta && f.disabile)

/-- @fonte tu_imposte_redditi 12 1 c
950 euro per child, times (95,000 + 15,000 × (n − 1) − r) / (95,000 +
15,000 × (n − 1)), where n is the number of children giving the right
(c. 5 rules on the ratio apply). Total for all `n` children. -/
def detrazioneFigli (r : Euro) (n : Nat) : Euro :=
  if n = 0 then 0 else
  let base : Int := 9500000 + 1500000 * ((n : Int) - 1)
  (n : Int) * applicaRapportoCD 95000 (rapporto4 (base - r) base)

/-- Situation of the parents, for the sharing rules of c. 1 c). -/
inductive RegimeGenitori
  /-- not separated; `accordo` = they agree it goes to the higher income;
  `piuElevato` = this taxpayer has the higher income -/
  | nonSeparati (accordo piuElevato : Bool)
  /-- separated/divorced, sole custody; `accordo` = agreed share -/
  | affidamentoEsclusivo (affidatario : Bool) (accordo : Option Quota)
  | affidamentoCongiunto (accordo : Option Quota)
  /-- one spouse is fiscally dependent on the other -/
  | coniugeACarico (contribuenteHaConiugeACarico : Bool)

/-- @fonte tu_imposte_redditi 12 1 c
Share of the child detrazione due to this parent: 50% between parents not
separated or, by agreement, all to the higher income; after separation, to
the custodial parent failing agreement; joint custody 50% failing agreement;
all to the spouse who has the other as dependant. -/
def quotaGenitore : RegimeGenitori → Quota
  | .nonSeparati true true => (1, 1)
  | .nonSeparati true false => (0, 1)
  | .nonSeparati false _ => (1, 2)
  | .affidamentoEsclusivo _ (some q) => q
  | .affidamentoEsclusivo aff none => if aff then (1, 1) else (0, 1)
  | .affidamentoCongiunto (some q) => q
  | .affidamentoCongiunto none => (1, 2)
  | .coniugeACarico true => (1, 1)
  | .coniugeACarico false => (0, 1)

/-- @fonte tu_imposte_redditi 12 1 c
«Ove il genitore affidatario … non possa usufruire in tutto o in parte della
detrazione, per limiti di reddito, la detrazione e' assegnata per intero al
secondo genitore», who, failing a different agreement, pays back to the other
the whole detrazione or, in joint custody, 50%. Returns (detrazione of the
second parent, amount to pay back). -/
def incapienzaAffidatario (detrazioneIntera : Euro) (congiunto diversoAccordo : Bool) : Euro × Euro :=
  (detrazioneIntera,
   if diversoAccordo then 0 else if congiunto then detrazioneIntera / 2 else detrazioneIntera)

/-- @fonte tu_imposte_redditi 12 1 c
Last period: for the first child of a parent alone (other parent missing or
not recognising, or only the taxpayer's adopted/fostered children) who is
unmarried or later separated, the spouse detrazione of letter a) applies «se
piu' convenienti». -/
def primoFiglioGenitoreSolo (genitoreSolo : Bool) (detrFiglio detrConiugeLetteraA : Euro) : Euro :=
  if genitoreSolo then max detrFiglio detrConiugeLetteraA else detrFiglio

/-- @fonte tu_imposte_redditi 12 1 d
750 euro for each cohabiting ascendant, shared pro quota among those
entitled, times (80,000 − r)/80,000 (c. 5 rules on the ratio apply). -/
def detrazioneAscendente (r : Euro) (aventiDiritto : Nat) : Euro :=
  if aventiDiritto = 0 then 0 else
  applicaRapportoCD 75000 (rapporto4 (8000000 - r) 8000000) / aventiDiritto

/-- @fonte tu_imposte_redditi 12 2
The dependant's reddito complessivo, counting pay from international bodies,
diplomatic missions, the Holy See and central Church bodies, «al lordo degli
oneri deducibili», must not exceed 2,840.51 euro; 4,000 euro for children
not older than 24. -/
def limiteACarico (figlioFinoA24 : Bool) : Euro := if figlioFinoA24 then 400000 else 284051

def entroLimiteReddito (redditoLordoOneri retribuzioniEsenti : Euro) (figlioFinoA24 : Bool) : Bool :=
  redditoLordoOneri + retribuzioniEsenti ≤ limiteACarico figlioFinoA24

/-- @fonte tu_imposte_redditi 12 3
No detrazione for family members resident abroad to taxpayers who are not
citizens of Italy, an EU state or an EEA state. -/
def spettaPerFamiliareEstero (cittadinoUEoSEE familiareResidenteEstero : Bool) : Bool :=
  cittadinoUEoSEE || !familiareResidenteEstero

/-- @fonte tu_imposte_redditi 12 4
«Le detrazioni per carichi di famiglia sono rapportate a mese e competono dal
mese in cui si sono verificate a quello in cui sono cessate le condizioni
richieste.» -/
def detrazioneMensile (annua : Euro) (meseInizio meseFine : Int) : Euro :=
  proRataMesi annua (max 0 (meseFine - meseInizio + 1))

/-- Family members, for art. 12 c. 7. -/
inductive Familiare12
  | coniugeNonSeparato | figlio | altro433cc
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 12 7
When tax rules refer to the persons of this article they mean the spouse,
the children and the other persons of art. 433 c.c., even with no
detrazione; «familiari fiscalmente a carico» are those within the c. 2 income
limits and, for the art. 433 persons, cohabiting or receiving maintenance
not ordered by a court. -/
def familiareFiscalmenteACarico (k : Familiare12) (entroLimite convivente assegniNonGiudiziali : Bool) : Bool :=
  entroLimite && (k != .altro433cc || convivente || assegniNonGiudiziali)

/-! ## Art. 13 — Altre detrazioni -/

/-- @fonte tu_imposte_redditi 13 1
Income giving the right: art. 51 except pensions (c. 2 a)), and art. 52 c. 1
letters a), b), c), d), e), m), o). -/
def fonteDetrazioneLavoro : FonteLavoro → Bool
  | .dipendente | .somme429cpc => true
  | .pensione => false
  | .assimilato l => l ∈ [.a, .b, .c, .d, .e, .m, .o]

/-- @fonte tu_imposte_redditi 13 1
Pro rata of the working period: a) 1,955 up to 15,000, effective amount not
below 690 (1,380 for fixed-term contracts); b) 1,910 + 1,190 × (28,000 −
r)/13,000 up to 28,000; c) 1,910 × (50,000 − r)/22,000 up to 50,000. Ratios
to four decimals (c. 8). -/
def detrazioneLavoro (r : Euro) (giorni giorniAnno : Int) (tempoDeterminato : Bool) : Euro :=
  if r ≤ 1500000 then
    max (if tempoDeterminato then 138000 else 69000) (proRata 195500 giorni giorniAnno)
  else if r ≤ 2800000 then
    proRata (191000 + applica4 119000 (rapporto4 (2800000 - r) 1300000)) giorni giorniAnno
  else if r ≤ 5000000 then
    proRata (applica4 191000 (rapporto4 (5000000 - r) 2200000)) giorni giorniAnno
  else 0

/-- @fonte tu_imposte_redditi 13 2
+65 euro if 25,000 < r ≤ 35,000. -/
def maggiorazioneLavoro (r : Euro) : Euro := if 2500000 < r ∧ r ≤ 3500000 then 6500 else 0

/-- @fonte tu_imposte_redditi 13 3
Pensions (art. 51 c. 2 a)), pro rata of the pension period, not cumulable
with c. 1: a) 1,955 up to 8,500, not below 713; b) 700 + 1,255 × (28,000 −
r)/19,500 up to 28,000; c) 700 × (50,000 − r)/22,000 up to 50,000. -/
def detrazionePensione (r : Euro) (giorni giorniAnno : Int) : Euro :=
  if r ≤ 850000 then max 71300 (proRata 195500 giorni giorniAnno)
  else if r ≤ 2800000 then
    proRata (70000 + applica4 125500 (rapporto4 (2800000 - r) 1950000)) giorni giorniAnno
  else if r ≤ 5000000 then
    proRata (applica4 70000 (rapporto4 (5000000 - r) 2200000)) giorni giorniAnno
  else 0

/-- @fonte tu_imposte_redditi 13 4
+50 euro on the c. 3 detrazione if 25,000 < r ≤ 29,000. -/
def maggiorazionePensione (r : Euro) : Euro := if 2500000 < r ∧ r ≤ 2900000 then 5000 else 0

/-- Sources for art. 13 c. 5. -/
inductive FonteC5
  | assimilato (l : Lettera52) (assegnoConiugeArt10c : Bool)
  | lavoroAutonomoArt55 | impreseMinoriArt75 | diversiArt76s | diversiArt76t

/-- @fonte tu_imposte_redditi 13 5
Sources: art. 52 c. 1 f), g), i), l), n) other than the maintenance
allowances of art. 10 c. 1 c), and arts. 55, 75, 76 c. 1 s), t) (reading of
the corresponding TUIR art. 13 c. 5; the TU wording «e negli articoli 55, 75
e 76» could also be read as extending the exclusion: see report). -/
def fonteDetrazioneAltri : FonteC5 → Bool
  | .assimilato l assegno => !assegno && l ∈ [.f, .g, .i, .l, .n]
  | _ => true

/-- @fonte tu_imposte_redditi 13 5
Not cumulable with cc. 1 and 3: a) 1,265 up to 5,500; b) 500 + 765 ×
(28,000 − r)/22,500 up to 28,000; c) 500 × (50,000 − r)/22,000 up to 50,000. -/
def detrazioneAltriRedditi (r : Euro) : Euro :=
  if r ≤ 550000 then 126500
  else if r ≤ 2800000 then 50000 + applica4 76500 (rapporto4 (2800000 - r) 2250000)
  else if r ≤ 5000000 then applica4 50000 (rapporto4 (5000000 - r) 2200000)
  else 0

/-- @fonte tu_imposte_redditi 13 6
Maintenance allowances of art. 10 c. 1 c) in the income: the c. 3 amounts,
«non rapportate ad alcun periodo nell'anno», not cumulable with cc. 1, 3, 5. -/
def detrazioneAssegniConiuge (r : Euro) : Euro := detrazionePensione r 365 365

/-- @fonte tu_imposte_redditi 13 7
+50 euro on the c. 5 detrazione if 11,000 < r ≤ 17,000. -/
def maggiorazioneAltri (r : Euro) : Euro := if 1100000 < r ∧ r ≤ 1700000 then 5000 else 0

/-- @fonte tu_imposte_redditi 13 8
«Se il risultato dei rapporti indicati nei commi 1, 3 e 5 e' maggiore di
zero, lo stesso si assume nelle prime quattro cifre decimali.» -/
def rapportoArt13 (num den : Int) : Int := rapporto4 num den

/-- @fonte tu_imposte_redditi 13 9
For art. 13 the reddito complessivo is net of the main home (same rule as
art. 12 c. 6). -/
def redditoPerDetrazioniLavoro (complessivo abitazionePrincipale : Euro) : Euro :=
  complessivo - abitazionePrincipale

/-- Which of the non-cumulable detrazioni of art. 13 is taken. -/
inductive Detrazione13 | lavoro | pensione | altri | assegni

/-- Composite: the non-cumulable detrazione chosen, with its increase. -/
def detrazioneArt13 (k : Detrazione13) (r : Euro) (giorni giorniAnno : Int) (td : Bool) : Euro :=
  match k with
  | .lavoro => detrazioneLavoro r giorni giorniAnno td + maggiorazioneLavoro r
  | .pensione => detrazionePensione r giorni giorniAnno + maggiorazionePensione r
  | .altri => detrazioneAltriRedditi r + maggiorazioneAltri r
  | .assegni => detrazioneAssegniConiuge r

/-- @fonte tu_imposte_redditi 13 10
Further detrazione for employees (not pensioners) with r > 20,000, pro rata
of the working period: a) 1,000 up to 32,000; b) 1,000 × (40,000 − r)/8,000
up to 40,000 (no four-decimal rule: c. 8 covers only cc. 1, 3, 5). -/
def ulterioreDetrazioneLavoro (r : Euro) (giorni giorniAnno : Int) : Euro :=
  if 2000000 < r ∧ r ≤ 3200000 then proRata 100000 giorni giorniAnno
  else if 3200000 < r ∧ r ≤ 4000000 then proRata (100000 * (4000000 - r) / 800000) giorni giorniAnno
  else 0

theorem lavoro_15000 : detrazioneLavoro 1500000 365 365 false = 195500 := by decide
theorem lavoro_salto : detrazioneLavoro 1500001 365 365 false = 309988 := by decide

/-! ## Art. 14 — Detrazione per oneri -/

/-- @fonte tu_imposte_redditi 14 1 a
Interest on agricultural loans paid to residents of Italy or the EU (or
Italian permanent establishments), «nei limiti dei redditi dei terreni
dichiarati». -/
def onereA (interessi redditiTerreniDichiarati : Euro) (mutuanteResidenteUEoSO : Bool) : Euro :=
  if mutuanteResidenteUEoSO then min interessi redditiTerreniDichiarati else 0

/-- Facts for the main-home mortgage of art. 14 c. 1 b). Dates are day numbers. -/
structure MutuoAbitazione where
  interessi : Euro
  mutuanteResidenteUEoSO : Bool
  garantitoIpoteca : Bool
  dataMutuo : Giorno
  dataAcquisto : Giorno
  /-- the original loan was extinguished and replaced by one not above the
  residual capital plus costs (the one-year window then does not apply) -/
  rinegoziazione : Bool
  /-- date the unit became the main home -/
  dataAdibita : Option Giorno
  /-- the unit was let at purchase -/
  locata : Bool
  /-- eviction notice served within three months of purchase -/
  sfrattoEntroTreMesi : Bool
  /-- date of release by the tenant -/
  dataRilascio : Option Giorno
  /-- the unit is being renovated (concessione edilizia) -/
  ristrutturazione : Bool
  /-- the main home changed, not for work or permanent care-home stay with
  the unit not let: the detrazione stops after that period -/
  dimoraVariataNonPerLavoro : Bool
  /-- contract made before 1 January 1993 -/
  ante1993 : Bool
  /-- (pre-1993) loan for the main home -/
  ante1993PerAbitazione : Bool
  /-- share of interest of this co-holder spouse; `none` if sole holder -/
  quotaConiuge : Option Quota
  /-- the taxpayer has the co-holder spouse as dependant -/
  coniugeACarico : Bool

/-- @fonte tu_imposte_redditi 14 1 b
Mortgage interest for buying the main home, «per un importo non superiore a
euro 4.000» (also across co-holders or several loans): purchase within the
year before or after the loan (not for a renegotiation), unit made main home
within one year of purchase (within one year of release if let, with an
eviction notice served within three months; for renovations within two
years), not after the period in which the dwelling changed; spouses each
for their share, the whole if the other is dependant; pre-1993 contracts
capped at 2,065.83 (3,615.20 for the main home).
@parziale «Per i contratti di mutuo stipulati nel corso dell'anno 1993 il
termine di sei mesi … decorre dalla data dell'8 dicembre 1993» is not
encoded: the six-month term it refers to no longer exists in the letter -/
def onereB (m : MutuoAbitazione) : Euro :=
  let anno : Int := 365
  let finestraAcquisto := m.rinegoziazione || (m.dataMutuo - anno ≤ m.dataAcquisto ∧ m.dataAcquisto ≤ m.dataMutuo + anno)
  let termine : Option Giorno :=
    if m.locata then (if m.sfrattoEntroTreMesi then m.dataRilascio.map (· + anno) else none)
    else if m.ristrutturazione then some (m.dataAcquisto + 2 * anno)
    else some (m.dataAcquisto + anno)
  let adibitaInTempo := match m.dataAdibita, termine with
    | some d, some t => decide (d ≤ t)
    | _, _ => false
  let tetto : Euro := if m.ante1993 then (if m.ante1993PerAbitazione then 361520 else 206583) else 400000
  let quota : Euro := match m.quotaConiuge with
    | none => m.interessi
    | some q => if m.coniugeACarico then m.interessi else applicaQuota m.interessi q
  if m.mutuanteResidenteUEoSO && m.garantitoIpoteca && finestraAcquisto && adibitaInTempo
      && !m.dimoraVariataNonPerLavoro
  then min quota tetto else 0

/-- @fonte tu_imposte_redditi 14 1 c
Fees to estate agents for buying the main home, up to 1,000 euro a year. -/
def onereC (compensi : Euro) : Euro := min compensi 100000

/-- Facts for the medical expenses of art. 14 c. 1 d). -/
structure SpeseSanitarie where
  /-- ordinary medical expenses (excluding art. 10 c. 1 b)) -/
  ordinarie : Euro
  /-- medicine bought without the required fattura/scontrino with code -/
  medicinaliNonDocumentati : Euro := 0
  /-- aids for disabled persons (L. 104/1992 art. 3), «si assumono integralmente» -/
  mezziDisabili : Euro := 0
  /-- price of an adapted vehicle -/
  veicolo : Euro := 0
  /-- no vehicle claimed in the last four years, or that one struck off the PRA -/
  veicoloAmmesso : Bool := true
  /-- vehicle stolen and not found: insurance refund to deduct -/
  rimborsoFurto : Euro := 0

/-- @fonte tu_imposte_redditi 14 1 d
Medical expenses «per la parte che eccede euro 129,11»; medicines only if
documented with the recipient's tax code; aids for disabled persons in full;
one vehicle every four years (unless struck off the PRA) up to 18,075.99
euro, less any insurance refund after theft. -/
def onereD (s : SpeseSanitarie) : Euro :=
  max 0 (s.ordinarie - s.medicinaliNonDocumentati - 12911) + s.mezziDisabili
    + (if s.veicoloAmmesso then max 0 (min s.veicolo 1807599 - s.rimborsoFurto) else 0)

/-- @fonte tu_imposte_redditi 14 1 d
Instalments: the vehicle detrazione may be split into four equal yearly
parts; the other expenses too when they exceed 15,493.71 euro a year.
Returns the yearly part, or `none` when splitting is not allowed. -/
def rataQuadriennale (detrazione speseAltre : Euro) (veicolo : Bool) : Option Euro :=
  if veicolo || speseAltre > 1549371 then some (detrazione / 4) else none

/-- @fonte tu_imposte_redditi 14 1 d
Expenses refunded through insurance premiums the taxpayer paid with no
detrazione or deduction, or paid by others but taxed as his income (unless
the employer granted the detrazione in withholding), stay «a carico». -/
def rimastaACarico (rimborsata premiNonDetrattiNeDedotti premiAltruiTassati detrattoDalDatore : Bool) : Bool :=
  !rimborsata || premiNonDetrattiNeDedotti || (premiAltruiTassati && !detrattoDalDatore)

/-- @fonte tu_imposte_redditi 14 1 e
Veterinary expenses up to 550 euro, for the part above 129.11 euro (animal
types set by ministerial decree: input). -/
def onereE (spese : Euro) (animaleAmmessoDM : Bool) : Euro :=
  if animaleAmmessoDM then max 0 (min spese 55000 - 12911) else 0

/-- @fonte tu_imposte_redditi 14 1 f
Sign-language interpreting for deaf persons (L. 381/1970): in full. -/
def onereF (spese : Euro) (sordoRiconosciuto : Bool) : Euro := if sordoRiconosciuto then spese else 0

/-- @fonte tu_imposte_redditi 14 1 g
Funeral expenses, up to 1,550 euro for each deceased. -/
def onereG (spesePerDefunto : List Euro) : Euro := somma (spesePerDefunto.map (min · 155000))

/-- @fonte tu_imposte_redditi 14 1 h
University fees; for non-state universities not above the yearly amount set
by ministerial decree for each faculty. -/
def onereH (spese : Euro) (statale : Bool) (limiteDM : Euro) : Euro :=
  if statale then spese else min spese limiteDM

/-- @fonte tu_imposte_redditi 14 1 i
Contribution to redeem university years (art. 2 c. 5-bis D.Lgs. 184/1997)
paid by those of whom the person is a dependant: in full. -/
def onereI (contributo : Euro) (interessatoACarico : Bool) : Euro :=
  if interessatoACarico then contributo else 0

/-- @fonte tu_imposte_redditi 14 1 l
School fees, up to 1,000 euro per pupil; not cumulable with the cc)
donation for «ampliamento dell'offerta formativa». -/
def onereL (spesePerAlunno : List Euro) (fruitaLetteraCC : Bool) : Euro :=
  if fruitaLetteraCC then 0 else somma (spesePerAlunno.map (min · 100000))

/-- @fonte tu_imposte_redditi 14 1 m
Aids for pupils with a DSA diagnosis, up to the end of upper secondary
school, with a medical certificate linking aid and disorder: in full. -/
def onereM (spese : Euro) (diagnosiDSA scuolaNonCompletata certificato : Bool) : Euro :=
  if diagnosiDSA && scuolaNonCompletata && certificato then spese else 0

/-- @fonte tu_imposte_redditi 14 1 n
Music schools for children aged 5–18, up to 1,000 euro, only if the
taxpayer's reddito complessivo ≤ 36,000 euro. -/
def onereN (spese r : Euro) (etaRagazzo : Nat) : Euro :=
  if r ≤ 3600000 && 5 ≤ etaRagazzo && etaRagazzo ≤ 18 then min spese 100000 else 0

/-- @fonte tu_imposte_redditi 14 1 o
Life/disability (≥ 5%) insurance with no insurer's right of withdrawal: up
to 530 euro (750 for policies protecting persons with severe disability);
long-term-care policies up to 1,291.14 euro net of the former. Premiums the
employer already relieved in withholding count toward the limit.
(630 euro was the cap for the period in course at 31 Dec 2013 only.) -/
def onereO (premiMorte premiLTC premiGiaDetrattiDatore : Euro) (tutelaDisabileGrave : Bool) : Euro :=
  let tettoMorte : Euro := if tutelaDisabileGrave then 75000 else 53000
  let morte := max 0 (min premiMorte (tettoMorte - premiGiaDetrattiDatore))
  let ltc := max 0 (min premiLTC (129114 - morte))
  morte + ltc

/-- @fonte tu_imposte_redditi 14 1 p
Catastrophe insurance on residential units: in full. -/
def onereP (premi : Euro) (usoAbitativo : Bool) : Euro := if usoAbitativo then premi else 0

/-- @fonte tu_imposte_redditi 14 1 q
Expenses of those obliged to maintain listed cultural property, as left «a
carico»; when not legally compulsory, the need must be certified by the
soprintendenza; lost on unauthorised change of use, breach of pre-emption
duties or attempted unauthorised export (the time limit to correct the
return runs from the Ministry's notice). -/
def onereQ (speseACarico : Euro) (obbligatoriePerLegge certificazione violazione : Bool) : Euro :=
  if !violazione && (obbligatoriePerLegge || certificazione) then speseACarico else 0

/-- @fonte tu_imposte_redditi 14 1 r
Cash donations to the State, regions, local bodies, public bodies,
ministerial committees, recognised non-profit foundations and associations
for cultural property and cultural events, under a convention and
authorised by the Ministry of culture: in full. Unused donations go to the
State (or regional/local) budget. -/
def onereR (erogazione : Euro) (convenzione autorizzata : Bool) : Euro :=
  if convenzione && autorizzata then erogazione else 0

/-- @fonte tu_imposte_redditi 14 1 s
Goods given free to the bodies of letter r): «il costo specifico o, in
mancanza, il valore normale». -/
def onereS (costoSpecifico : Option Euro) (valoreNormale : Euro) : Euro :=
  costoSpecifico.getD valoreNormale

/-- @fonte tu_imposte_redditi 14 1 t
Cash donations to non-profit entertainment bodies, up to 2% of declared
reddito complessivo. -/
def onereT (erogazione complessivoDichiarato : Euro) : Euro :=
  min erogazione (pct complessivoDichiarato 2 100)

/-- @fonte tu_imposte_redditi 14 1 u
Donations to amateur sports clubs, up to 1,500 euro per period. -/
def onereU (erogazioni : Euro) : Euro := min erogazioni 150000

/-- @fonte tu_imposte_redditi 14 1 v
Sports fees for children aged 5–18, up to 210 euro. -/
def onereV (spese : Euro) (eta : Nat) : Euro := if 5 ≤ eta && eta ≤ 18 then min spese 21000 else 0

/-- @fonte tu_imposte_redditi 14 1 z
Rent of university students living at least 100 km from home and in another
province (or at an EU/EEA university in a listed state), for units in the
university's or a neighbouring municipality, up to 2,633 euro. -/
def onereZ (canoni : Euro) (distanzaKm : Nat) (altraProvincia comuneUniversitaOLimitrofo : Bool) : Euro :=
  if distanzaKm ≥ 100 && altraProvincia && comuneUniversitaOLimitrofo then min canoni 263300 else 0

/-- @fonte tu_imposte_redditi 14 1 aa
Nursery fees paid by parents, up to 632 euro a year per child. -/
def onereAA (rettePerFiglio : List Euro) : Euro := somma (rettePerFiglio.map (min · 63200))

/-- @fonte tu_imposte_redditi 14 1 bb
Personal carers for non-self-sufficient persons, up to 2,100 euro, if
reddito complessivo ≤ 40,000. -/
def onereBB (spese r : Euro) : Euro := if r ≤ 4000000 then min spese 210000 else 0

/-- @fonte tu_imposte_redditi 14 1 cc
Donations to schools, ITS, AFAM and universities for innovation, buildings
and «ampliamento dell'offerta formativa»: in full. -/
def onereCC (erogazioni : Euro) : Euro := erogazioni

/-- @fonte tu_imposte_redditi 14 1 dd
Cash donations to the Fund for the redemption of government bonds: in full. -/
def onereDD (erogazioni : Euro) : Euro := erogazioni

/-- @fonte tu_imposte_redditi 14 1 ee
Public transport passes, up to 250 euro. -/
def onereEE (spese : Euro) : Euro := min spese 25000

/-- @fonte tu_imposte_redditi 14 1 ff
Interest on mortgages from 1998 to build the main home, up to 2,582.28 euro,
if the loan is taken by the owner (or holder of a real right) in the six
months before or eighteen months after works start (months as numbers). -/
def onereFF (interessi : Euro) (meseStipula meseInizioLavori : Int) (possessore : Bool) : Euro :=
  if possessore && meseInizioLavori - 6 ≤ meseStipula && meseStipula ≤ meseInizioLavori + 18
  then min interessi 258228 else 0

/-- @fonte tu_imposte_redditi 14 1 gg
Interest on mortgages taken in 1997 for building works (art. 3 c. 1 a)–d)
DPR 380/2001), up to 2,582.28 euro in total also across co-holders. -/
def onereGG (interessi : Euro) (annoMutuo : Nat) : Euro :=
  if annoMutuo = 1997 then min interessi 258228 else 0

/-- @fonte tu_imposte_redditi 14 1
«Dall'imposta lorda si detrae un importo pari al 19 per cento dei seguenti
oneri …, se non deducibili nella determinazione dei singoli redditi»: 19% of
the eligible amounts computed per letter. -/
def detrazione19 (ammessiPerLettera : List Euro) (giaDedottiNeiRedditi : Euro) : Euro :=
  pct (max 0 (somma ammessiPerLettera - giaDedottiNeiRedditi)) 19 100

/-- @fonte tu_imposte_redditi 14 2
The 19% detrazione (of this article and other rules) requires a traceable
payment. -/
def pagamentoAmmesso (m : MezzoPagamento) (esenteComma3 : Bool) : Bool :=
  tracciabile m || esenteComma3

/-- @fonte tu_imposte_redditi 14 3
The traceability rule does not apply to medicines and medical devices, nor
to health services of public or SSN-accredited private facilities. -/
def esenteTracciabilita (medicinaliODispositivi strutturaPubblicaOAccreditata : Bool) : Bool :=
  medicinaliODispositivi || strutturaPubblicaOAccreditata

/-- @fonte tu_imposte_redditi 14 4
26% (24% for 2013) of donations up to 30,000 euro a year to humanitarian
initiatives in non-OECD countries run by bodies listed by DPCM, paid
traceably. -/
def detrazioneUmanitarie (anno : Nat) (erogazioni : Euro) (enteDPCM pagamentoTracciabile : Bool) : Euro :=
  if enteDPCM && pagamentoTracciabile then
    pct (min erogazioni 3000000) (if anno = 2013 then 24 else 26) 100
  else 0

/-- @fonte tu_imposte_redditi 14 5
Guide dogs: flat 1,100 euro for blind persons. -/
def detrazioneCaniGuida (nonVedente : Bool) : Euro := if nonVedente then 110000 else 0

/-- Letters of art. 14 c. 1 relevant to cc. 6, 7, 10. -/
inductive Lettera14
  | a | b | c | d | e | f | g | h | i | l | m | n | o | p | q | r | s | t | u | v | z
  | aa | bb | cc | dd | ee | ff | gg
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 14 6
Charges d), h), l), m), n), o), v), z), ee) are also allowed when borne for
the art. 12 family members who meet its conditions (with the overall caps of
o) and ee)); d) for non-dependant relatives with exempt illnesses for the
part not covered by their own tax, up to 6,197.48 euro; bb) for art. 12
family members even if not dependants. -/
def perFamiliare (l : Lettera14) (familiareACarico : Bool) : Bool :=
  (l ∈ [.d, .h, .l, .m, .n, .o, .v, .z, .ee] && familiareACarico) || l = .bb

def sanitarieFamiliareNonACarico (speseEsenzione incapienzaFamiliare : Euro) : Euro :=
  min (min speseEsenzione incapienzaFamiliare) 619748

/-- @fonte tu_imposte_redditi 14 7
Charges a), q), r), s), t) borne by a società semplice go to partners in the
art. 5 proportion. -/
def onereSocietaSemplice14 (l : Lettera14) (importo : Euro) (quota : Quota) : Euro :=
  if l ∈ [.a, .q, .r, .s, .t] then applicaQuota importo quota else 0

/-- @fonte tu_imposte_redditi 14 10
Full detrazione whatever the income for a), b), i), aa), ff), gg) and the
medical expenses of d). -/
def esclusaDaRiduzione (l : Lettera14) : Bool := l ∈ [.a, .b, .i, .aa, .ff, .gg, .d]

/-- @fonte tu_imposte_redditi 14 8
a) in full if r ≤ 120,000; b) above, for the part (240,000 − r)/120,000. -/
def coefficienteReddito (detrazione r : Euro) : Euro :=
  if r ≤ 12000000 then detrazione else max 0 (detrazione * (24000000 - r) / 12000000)

def detrazioneArt14Lettera (l : Lettera14) (detrazione r : Euro) : Euro :=
  if esclusaDaRiduzione l then detrazione else coefficienteReddito detrazione r

/-- @fonte tu_imposte_redditi 14 9
For c. 8 the reddito complessivo is net of the main home. -/
def redditoPerComma8 (complessivo abitazionePrincipale : Euro) : Euro :=
  complessivo - abitazionePrincipale

/-! ## Art. 15 — Erogazioni ai partiti politici -/

/-- @fonte tu_imposte_redditi 15 1
From 2014, 26% of cash donations by natural persons to parties in the first
section of the register (art. 4 D.L. 149/2013), «per importi compresi tra euro
30 ed euro 30.000 annui» (read: nothing below 30, base capped at 30,000). -/
def detrazionePartiti (erogazioni : Euro) (partitoIscritto : Bool) : Euro :=
  if partitoIscritto && erogazioni ≥ 3000 then pct (min erogazioni 3000000) 26 100 else 0

/-- @fonte tu_imposte_redditi 15 2
From 2007, payments by candidates and elected officials under party rules,
by traceable bank or postal transfer, also qualify under c. 1. -/
def versamentoEletto (bonifico regolamentoPartito : Bool) : Bool := bonifico && regolamentoPartito

/-- @fonte tu_imposte_redditi 15 3
The detrazioni of c. 1 and of art. 109 c. 5 require payment through a bank
or post office or a system of art. 14 TU versamenti. -/
def pagamentoPartitiAmmesso (m : MezzoPagamento) : Bool := tracciabile m

/-! ## Art. 16 — Canoni di locazione -/

/-- @fonte tu_imposte_redditi 16 1
Main-home tenants under L. 431/1998: a) 300 euro if r ≤ 15,493.71; b) 150
euro if r ≤ 30,987.41. -/
def detrLocazione431 (r : Euro) : Euro :=
  if r ≤ 1549371 then 30000 else if r ≤ 3098741 then 15000 else 0

/-- @fonte tu_imposte_redditi 16 2
Agreed-rent contracts (artt. 2 c. 3 and 4 cc. 2–3 L. 431/1998): a) 495.80;
b) 247.90 on the same bands. -/
def detrLocazioneConcordata (r : Euro) : Euro :=
  if r ≤ 1549371 then 49580 else if r ≤ 3098741 then 24790 else 0

/-- @fonte tu_imposte_redditi 16 3
Employees who moved residence to the work municipality (or a neighbouring
one) within the three previous years, at least 100 km away and outside their
region: for the first three years a) 991.60; b) 495.80. -/
def detrLocazioneTrasferiti (r : Euro) (anniDalTrasferimento : Nat) (distanzaKm : Nat) (fuoriRegione : Bool) : Euro :=
  if anniDalTrasferimento < 3 && distanzaKm ≥ 100 && fuoriRegione then
    (if r ≤ 1549371 then 99160 else if r ≤ 3098741 then 49580 else 0)
  else 0

/-- @fonte tu_imposte_redditi 16 4
Young people aged 20 to under 31, r ≤ 15,493.71, renting under L. 431/1998
a home other than the parents' main home: first four years, 991.60 or, if
higher, 20% of the rent, at most 2,000 euro. -/
def detrLocazioneGiovani (r canone : Euro) (eta annoContratto : Nat) (diversaDaGenitori : Bool) : Euro :=
  if 20 ≤ eta && eta < 31 && r ≤ 1549371 && diversaDaGenitori && 1 ≤ annoContratto && annoContratto ≤ 4
  then min 200000 (max 99160 (pct canone 20 100)) else 0

/-- @fonte tu_imposte_redditi 16 5
Not cumulable: the taxpayer takes the most favourable, shared among those
entitled. -/
def detrLocazioneSpettante (alternative : List Euro) (aventiDiritto : Nat) : Euro :=
  if aventiDiritto = 0 then 0 else alternative.foldl max 0 / aventiDiritto

/-- @fonte tu_imposte_redditi 16 6
Pro rata of the part of the year the let unit is the main home (where the
tenant or family «dimorano abitualmente»). -/
def detrLocazionePeriodo (d : Euro) (giorniAbitazionePrincipale giorniAnno : Int) : Euro :=
  proRata d giorniAbitazionePrincipale giorniAnno

/-- @fonte tu_imposte_redditi 16 7
Direct farmers and IAP under 35 in agricultural social security: 19% of land
rents (not parents' land), within 80 euro per hectare and 1,200 euro a
year, written contract, de minimis rules. -/
def detrAffittoTerreniGiovani (canoni : Euro) (ettari : Int) (eta : Nat) (iscrittoPrevidenzaAgricola scritto terrenoGenitori deMinimisRispettato : Bool) : Euro :=
  if eta < 35 && iscrittoPrevidenzaAgricola && scritto && !terrenoGenitori && deMinimisRispettato
  then min (min (pct canoni 19 100) (8000 * ettari)) 120000 else 0

/-- @fonte tu_imposte_redditi 16 8
If the detrazione exceeds the imposta lorda less the artt. 12 and 13
detrazioni, the part not absorbed is paid out («e' riconosciuto un
ammontare»), in the ways set by ministerial decree. -/
def eccedenzaLocazione (detrazione lorda detr12 detr13 : Euro) : Euro :=
  max 0 (detrazione - max 0 (lorda - detr12 - detr13))

/-! ## Art. 17 — Recupero del patrimonio edilizio -/

/-- Kinds of works of art. 17 c. 1, letters a)–l). -/
inductive Intervento17
  /-- a) art. 3 a)–d) DPR 380/2001 on common parts of residential buildings -/
  | a_partiComuni
  /-- b) art. 3 b)–d) on single residential units and appurtenances -/
  | b_singoleUnita
  /-- c) rebuilding after a disaster with a declared state of emergency -/
  | c_calamita (statoEmergenza : Bool)
  | d_autorimesse
  | e_barriereArchitettoniche
  | f_sicurezza
  | g_cablaturaAcustica
  | h_risparmioEnergetico
  /-- i) anti-seismic works on structural parts of whole buildings (unitary
  projects in historic centres) -/
  | i_antisismica (partiStrutturaliInteroEdificio : Bool)
  | l_amiantoInfortuni
  /-- c. 4: replacement of emergency generators -/
  | gruppoElettrogeno
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 17 1
Works a)–l) qualify, on a building the taxpayer owns or holds by a proper
title (c) needs a declared emergency; i) works on the structural parts of
whole buildings). Letters a)–l) are the constructors of `Intervento17`. -/
def interventoAgevolato : Intervento17 → Bool
  | .c_calamita e => e
  | .i_antisismica s => s
  | _ => true

/-- @fonte tu_imposte_redditi 17 1
36% of documented expenses left «a carico», up to 48,000 euro per unit. -/
def detrazioneRecupero (aliquota : Int) (spese speseAnniPrecedentiStessoIntervento : Euro) : Euro :=
  pct (max 0 (min spese (4800000 - speseAnniPrecedentiStessoIntervento))) aliquota 100

/-- @fonte tu_imposte_redditi 17 2
Design and professional fees linked to the works are eligible expenses. -/
def speseAmmesse (opere progettazioneProfessionali : Euro) : Euro := opere + progettazioneProfessionali

/-- @fonte tu_imposte_redditi 17 3
Buyers of units in whole buildings restored by firms or cooperatives that
sell within 18 months of completion: 36% of a value equal to 25% of the
deed price, «entro l'importo massimo di euro 48.000». The rate is the one
of c. 5 for the year of the expense (the purchase): 30% from 2025 to 2033. -/
def detrazioneAcquirente (prezzoAtto : Euro) (mesiDaFineLavori : Nat) (annoSpesa : Nat) : Euro :=
  if mesiDaFineLavori ≤ 18 then
    pct (min (pct prezzoAtto 25 100) 4800000)
      (if 2025 ≤ annoSpesa && annoSpesa ≤ 2033 then 30 else 36) 100
  else 0

/-- @fonte tu_imposte_redditi 17 5
For expenses from 1 Jan 2025 to 31 Dec 2033, except c. 4, the rate is 30%
(this applies to every «spesa agevolata ai sensi del presente articolo»,
the buyer's relief of c. 3 included: see `detrazioneAcquirente`). -/
def aliquotaRecupero (i : Intervento17) (annoSpesa : Nat) : Int :=
  if i = .gruppoElettrogeno then 50
  else if 2025 ≤ annoSpesa && annoSpesa ≤ 2033 then 30 else 36

/-- @fonte tu_imposte_redditi 17 4
Replacement of emergency generators with latest-generation gas generators:
50%. -/
theorem aliquota_c4 : aliquotaRecupero .gruppoElettrogeno 2026 = 50 := by decide

/-- @fonte tu_imposte_redditi 17 6
When the works merely continue those of earlier years, the expenses of
those years count toward the cap (argument `speseAnniPrecedentiStessoIntervento`
of `detrazioneRecupero`). -/
def capienzaResidua (speseAnniPrecedenti : Euro) : Euro := max 0 (4800000 - speseAnniPrecedenti)

/-- @fonte tu_imposte_redditi 17 7
Units used also for a profession or business: the detrazione is halved. -/
def riduzioneUsoPromiscuo (d : Euro) (promiscuo : Bool) : Euro := if promiscuo then d / 2 else d

/-- @fonte tu_imposte_redditi 17 8
Cumulable with the reliefs for listed buildings (D.Lgs. 42/2004), which are
then «ridotte nella misura del 50 per cento». Returns the other relief. -/
def agevolazioneVincoloCumulata (agevolazione : Euro) : Euro := agevolazione / 2

/-- @fonte tu_imposte_redditi 17 9
Ten equal yearly parts, from the year of expense. -/
def rataDecennale (d : Euro) : Euro := d / 10

/-- @fonte tu_imposte_redditi 17 10
On sale of the unit, unused instalments pass to the buyer natural person
unless otherwise agreed; on death, wholly and only to the heir who keeps
direct material possession. -/
def beneficiarioRateResidue (venduta accordoContrario decesso eredeDetentore : Bool) : Option Bool :=
  -- some true = the buyer/heir; some false = the original holder; none = lost
  if venduta then some (!accordoContrario)
  else if decesso then (if eredeDetentore then some true else none)
  else some false

/-- @fonte tu_imposte_redditi 17 11
The implementing and control rules of D.M. 18 February 1998, n. 41 apply
(prior communication, documentation, checks).
@parziale the regulation's content is outside the act; only its
applicability is recorded -/
def regolamentoDM41_1998Applicabile : Bool := true

/-! @nonnormativo tu_imposte_redditi 17 12 further implementing rules may be set by ministerial decree -/

/-! ## Art. 18 — Riordino delle detrazioni -/

/-- @fonte tu_imposte_redditi 18 2
Base amount: a) 14,000 euro if 75,000 < r ≤ 100,000; b) 8,000 above. -/
def importoBase (r : Euro) : Euro :=
  if r ≤ 7500000 then 0 else if r ≤ 10000000 then 1400000 else 800000

/-- @fonte tu_imposte_redditi 18 3
Coefficient (in hundredths) by children meeting art. 12 c. 2: 0.50 none;
0.70 one; 0.85 two; 1 more than two or at least one disabled child. -/
def coefficienteFigli (nFigli : Nat) (figlioDisabile : Bool) : Int :=
  if nFigli > 2 || (figlioDisabile && nFigli > 0) then 100
  else if nFigli = 2 then 85 else if nFigli = 1 then 70 else 50

/-- @fonte tu_imposte_redditi 18 1
Above 75,000 euro of reddito complessivo, the charges and expenses giving a
detrazione, taken together, are allowed up to importo base × coefficient
(each relief keeping its own limits). Returns the admitted total. -/
def tettoOneri (r oneriComputabili : Euro) (nFigli : Nat) (figlioDisabile : Bool) : Euro :=
  if r ≤ 7500000 then oneriComputabili
  else min oneriComputabili (importoBase r * coefficienteFigli nFigli figlioDisabile / 100)

/-- Kinds of charge for the computation of the art. 18 cap. -/
structure OnereArt18 where
  importo : Euro
  /-- art. 14 c. 1 d) medical expenses -/
  sanitario : Bool := false
  /-- start-up / innovative SME investments (D.L. 179/2012, D.L. 3/2015) -/
  startupPMI : Bool := false
  /-- art. 14 c. 1 a), b), ff) loan interest on loans up to 31 Dec 2024,
  art. 14 c. 1 o), p) premiums on contracts up to 31 Dec 2024, or instalments
  of multi-year expenses incurred up to 31 Dec 2024 -/
  pre2025 : Bool := false
  /-- for multi-year detrazioni: the instalment of the year (c. 5) -/
  rataAnno : Option Euro := none

/-- @fonte tu_imposte_redditi 18 4
Excluded from the computation: a) art. 14 c. 1 d) medical expenses; b)
start-up investments; c) innovative SME investments. -/
def esclusoComma4 (o : OnereArt18) : Bool := o.sanitario || o.startupPMI

/-- @fonte tu_imposte_redditi 18 5
Multi-year expenses (art. 17 and others) count by the yearly instalment;
pre-2025 loans, policies and instalments are excluded. -/
def importoComputabile (o : OnereArt18) : Euro :=
  if esclusoComma4 o || o.pre2025 then 0 else o.rataAnno.getD o.importo

def oneriComputabili (os : List OnereArt18) : Euro := somma (os.map importoComputabile)

/-- @fonte tu_imposte_redditi 18 6
Above 200,000 euro, the detrazione (after cc. 1–5 and art. 14 c. 8) for a)
19% charges other than medical expenses, b) party donations, c) catastrophe
premiums of art. 119 c. 4 D.L. 34/2020 is reduced by 440 euro. -/
def riduzione440 (r detrazioneOneriInteressati : Euro) : Euro :=
  if r > 20000000 then max 0 (detrazioneOneriInteressati - 44000) else detrazioneOneriInteressati

/-- @fonte tu_imposte_redditi 18 7
For this article the reddito complessivo is net of the main home. -/
def redditoPerArt18 (complessivo abitazionePrincipale : Euro) : Euro :=
  complessivo - abitazionePrincipale

theorem tetto_esempio : tettoOneri 9000000 2000000 1 false = 980000 := by decide

end LeanLeggi.Codice.ImposteRedditi.ParteA
