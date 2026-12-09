import LeanLeggi.Codice.ImposteRedditi.VocabolarioB
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), IRES: artt. 101–104
Inventories, long-term contracts, securities, labour costs.
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteB
open LeanLeggi.Codice

/-! ## Art. 101 — Variazioni delle rimanenze -/
namespace A101

/-- A LIFO layer: (year of formation, quantity, unit cost). -/
structure Strato where
  anno : Nat
  quantita : Int
  costoUnitario : Euro
  deriving Repr, DecidableEq

/-- @fonte tu_imposte_redditi 101 1
«Le variazioni delle rimanenze finali dei beni indicati all'articolo 94, comma
1, lettere a) e b), rispetto alle esistenze iniziali, concorrono a formare il
reddito»; inventories not valued at specific cost or under art. 102 are taken
at no less than the value obtained by grouping «in categorie omogenee per
natura e per valore». -/
def variazione (rimanenzeFinali esistenzeIniziali : Euro) : Euro := rimanenzeFinali - esistenzeIniziali

/-- @fonte tu_imposte_redditi 101 1
«le rimanenze finali, la cui valutazione non sia effettuata a costi specifici o
a norma dell'articolo 102, sono assunte per un valore non inferiore a quello
che risulta raggruppando i beni in categorie omogenee per natura e per valore e
attribuendo a ciascun gruppo un valore non inferiore a quello determinato a
norma delle disposizioni che seguono». `categorie` = (value booked, minimum
value under cc. 2–5) for each homogeneous group. -/
def rimanenzeFiscali (costiSpecificiOArt102 : Bool) (valoreBilancio : Euro)
    (categorie : List (Euro × Euro)) : Euro :=
  if costiSpecificiOArt102 then valoreBilancio
  else somma (categorie.map fun c => max c.1 c.2)

/-- Value of a list of layers. -/
def valoreStrati (s : List Strato) : Euro := somma (s.map fun x => x.quantita * x.costoUnitario)

/-- Total quantity of a list of layers. -/
def quantitaStrati (s : List Strato) : Int := (s.map (·.quantita)).foldl (· + ·) 0

/-- @fonte tu_imposte_redditi 101 2
«Nel primo esercizio … le rimanenze sono valutate attribuendo a ogni unita' il
valore risultante dalla divisione del costo complessivo dei beni prodotti e
acquistati nell'esercizio stesso per la loro quantita'.» -/
def costoMedioEsercizio (costoComplessivo : Euro) (quantitaProdotteAcquistate : Int) : Euro :=
  if quantitaProdotteAcquistate = 0 then 0 else costoComplessivo / quantitaProdotteAcquistate

/-- Remove `q` units from layers listed newest first. -/
def prelevaRecenti : List Strato → Int → List Strato
  | [], _ => []
  | x :: xs, q =>
    if q ≤ 0 then x :: xs
    else if x.quantita ≤ q then prelevaRecenti xs (q - x.quantita)
    else { x with quantita := x.quantita - q } :: xs

/-- Remove `q` units starting from the most recent layer (layers are kept
oldest first). -/
def preleva (s : List Strato) (q : Int) : List Strato := (prelevaRecenti s.reverse q).reverse

/-- @fonte tu_imposte_redditi 101 3
LIFO by years: an increase in quantity forms a new layer valued under c. 2;
a decrease «si imputa agli incrementi formati nei precedenti esercizi, a
partire dal piu' recente». -/
def aggiornaLifo (strati : List Strato) (anno : Nat) (quantitaFinale : Int) (costoMedio : Euro) : List Strato :=
  let q := quantitaStrati strati
  if quantitaFinale ≥ q then strati ++ [⟨anno, quantitaFinale - q, costoMedio⟩]
  else preleva strati (q - quantitaFinale)

theorem lifo_decremento :
    aggiornaLifo [⟨1, 10, 5⟩, ⟨2, 4, 7⟩] 3 8 6 = [⟨1, 8, 5⟩] := by decide

/-- Inventory method adopted in the accounts. -/
inductive Metodo | lifoAScatti | mediaPonderata | fifo | varianteLifo | prezzoDettaglio | costiSpecifici
  deriving DecidableEq

/-- @fonte tu_imposte_redditi 101 4
Firms valuing inventories at weighted average, FIFO or LIFO variants take
«il valore che risulta dall'applicazione del metodo adottato».
@fonte tu_imposte_redditi 101 8
Retailers using the retail-price method may use it «anche in deroga» to c. 1
if the return (or an annex) explains criteria and application. -/
def valoreFiscale (m : Metodo) (valoreLifo valoreMetodoBilancio : Euro) (criteriIllustrati : Bool) : Euro :=
  match m with
  | .mediaPonderata | .fifo | .varianteLifo | .costiSpecifici => valoreMetodoBilancio
  | .prezzoDettaglio => if criteriIllustrati then valoreMetodoBilancio else valoreLifo
  | .lifoAScatti => valoreLifo

/-- @fonte tu_imposte_redditi 101 5
If the average unit value exceeds the average normal value of the last month,
the minimum value is «l'intera quantita' dei beni, indipendentemente
dall'esercizio di formazione, per il valore normale»; foreign currencies at
the closing exchange rate; the lower value persists unless booked higher.
Returns the minimum fiscal value. -/
def valoreMinimo (quantita : Int) (valoreUnitarioMedio valoreNormaleMedioUltimoMese : Euro) (valoreStrati : Euro) : Euro :=
  if valoreUnitarioMedio > valoreNormaleMedioUltimoMese then quantita * valoreNormaleMedioUltimoMese
  else valoreStrati

/-- @fonte tu_imposte_redditi 101 6
Work in progress (not under art. 102) is valued «in base alle spese sostenute
nell'esercizio stesso»; firms using percentage of completion in their accounts
apply it for tax too. -/
def valoreLavoriInCorso (percentualeCompletamentoInBilancio : Bool) (spese valorePercentuale : Euro) : Euro :=
  if percentualeCompletamentoInBilancio then valorePercentuale else spese

/-- @fonte tu_imposte_redditi 101 7
«Le rimanenze finali di un esercizio nell'ammontare indicato dal contribuente
costituiscono le esistenze iniziali dell'esercizio successivo.» -/
def esistenzeIniziali (rimanenzeFinaliIndicatePrecedente : Euro) : Euro := rimanenzeFinaliIndicatePrecedente

/-- Oil-sector activities of c. 9. -/
inductive SettorePetrolifero | a_idrocarburi | b_raffinazioneDistribuzione | altro
  deriving DecidableEq

/-- @fonte tu_imposte_redditi 101 9
Oil and gas firms (a) exploration/extraction, b) refining, fuel, LPG, natural
gas trading) with revenues above the studi di settore threshold must value
inventories at weighted average or FIFO, «anche se non adottati in bilancio».
@fonte tu_imposte_redditi 101 9 a
@fonte tu_imposte_redditi 101 9 b
@fonte tu_imposte_redditi 101 10
Also for IAS adopters and those who opted under art. 13 c. 4 d.lgs. 38/2005.
`sogliaStudiSettore` is an external input. -/
def obbligoMediaOFifo (s : SettorePetrolifero) (ricavi sogliaStudiSettore : Euro) : Bool :=
  s != .altro && ricavi > sogliaStudiSettore

/-- @fonte tu_imposte_redditi 101 11
«Per quanto non diversamente disposto dal presente articolo si applicano le
disposizioni dei commi 1, 5 e 7» (for the c. 9 firms). The c. 5 floor and the
c. 7 continuity apply also to the average/FIFO value. -/
def valoreObbligatorio (quantita : Int) (valoreMediaOFifo valoreUnitarioMedio valoreNormale : Euro) : Euro :=
  valoreMinimo quantita valoreUnitarioMedio valoreNormale valoreMediaOFifo

end A101

/-! ## Art. 102 — Opere, forniture e servizi di durata ultrannuale -/
namespace A102

/-- @fonte tu_imposte_redditi 102 1
Changes in work-in-progress on multi-year contracts «pattuiti come oggetto
unitario e con tempo di esecuzione ultrannuale» enter income; closing values
(opening ones of the next year) are for the part executed since the start.
@fonte tu_imposte_redditi 102 2
Valuation «sulla base dei corrispettivi pattuiti»; price increases claimed are
counted, until final, «in misura non inferiore al 50 per cento»; parts covered
by progress reports at the amounts liquidated.
@fonte tu_imposte_redditi 102 3
Definitively liquidated fees are revenue; valuation limited to the part not
yet liquidated. Returns the closing value. -/
def rimanenzaFinale (corrispettivoParteEseguita maggiorazioniRichieste corrispettiviSAL
    liquidatiDefinitivamente : Euro) (maggiorazioneDefinitiva : Option Euro) : Euro :=
  let magg := match maggiorazioneDefinitiva with
    | some m => m
    | none => pct maggiorazioniRichieste 50 100
  corrispettivoParteEseguita + magg + corrispettiviSAL - liquidatiDefinitivamente

/-- @fonte tu_imposte_redditi 102 3
«Ogni successiva variazione dei corrispettivi e' imputata al reddito
dell'esercizio in cui e' stata definitivamente stabilita.» -/
def esercizioVariazione (esercizioDefinizione : Anno) : Anno := esercizioDefinizione

/-- @fonte tu_imposte_redditi 102 4
Firms that account at cost and recognise fees on delivery (completed
contract) under correct accounting principles apply that method for tax. -/
def valoreCommessaCompletata (commessaCompletataInBilancio : Bool) (costo valoreArt102 : Euro) : Euro :=
  if commessaCompletataInBilancio then costo else valoreArt102

end A102

/-! ## Art. 103 — Valutazione dei titoli -/
namespace A103

/-- @fonte tu_imposte_redditi 103 1
Securities of art. 94 c. 1 c), d), e) at year-end are valued under art. 101
cc. 1, 2, 3, 4, 5 and 7, save the following commi.
@fonte tu_imposte_redditi 103 4
Art. 101 c. 5 (lower normal value) applies only to e) securities, based on the
closing valuation under correct accounting principles.
@fonte tu_imposte_redditi 103 5
IAS adopters: valuation of c) and d) under IAS «assume rilievo anche ai fini
fiscali» (derogating art. 119 c. 1 d)). Returns the fiscal value. -/
def valoreTitoli (letteraE ias letteraCoD : Bool) (valoreLifo valoreBilancio valoreNormaleQuantita : Euro) : Euro :=
  if ias && letteraCoD then valoreBilancio
  else if letteraE then min valoreLifo valoreNormaleQuantita
  else valoreLifo

/-- @fonte tu_imposte_redditi 103 2
Transfers under riporto or repo contracts with resale obligation «non
determinano variazioni delle rimanenze dei titoli». -/
def variaRimanenze (riportoOPct : Bool) : Bool := !riportoOPct

/-- @fonte tu_imposte_redditi 103 3
For homogeneous categories, value is ignored and securities of the same issuer
with equal features «si considerano della stessa natura». -/
def stessaCategoria (emittente1 emittente2 : Nat) (caratteristicheUguali : Bool) : Bool :=
  emittente1 == emittente2 && caratteristicheUguali

/-- @fonte tu_imposte_redditi 103 6
Bonus shares from capitalisation of reserves are added to those held, and the
unit value is «il costo complessivo delle azioni gia' possedute per il numero
complessivo delle azioni». -/
def valoreUnitarioDopoGratuite (costoComplessivo : Euro) (azioniPossedute azioniGratuite : Int) : Euro :=
  if azioniPossedute + azioniGratuite = 0 then 0 else costoComplessivo / (azioniPossedute + azioniGratuite)

/-- @fonte tu_imposte_redditi 103 7
Capital contributions by shareholders, and waivers of credits within the tax
value of the credit, are added to the cost of the shares; the same for
contributions by holders of similar instruments. -/
def costoAumentato (costo versamenti creditoRinunciato valoreFiscaleCredito : Euro) : Euro :=
  costo + versamenti + min creditoRinunciato valoreFiscaleCredito

/-- Goods that art. 103 may cover. -/
inductive Bene
  /-- shares of art. 94 c. 1 c), represented by securities -/
  | titoloC
  /-- similar instruments of art. 94 c. 1 d) -/
  | titoloD
  /-- bonds and mass securities of art. 94 c. 1 e) -/
  | titoloE
  /-- holdings in companies and entities not represented by securities, art. 94 c. 1 c) -/
  | quotaNonTitoloC
  | altro
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 103 1
Scope of cc. 1–7: «I titoli indicati nell'articolo 94, comma 1, lettere c), d)
ed e)».
@fonte tu_imposte_redditi 103 8
«Le disposizioni dei commi da 1 a 7 si applicano anche per la valutazione
delle quote di partecipazione in societa' ed enti non rappresentate da titoli,
indicati nell'articolo 94, comma 1, lettera c).» -/
def valutatoArt103 (b : Bene) : Bool := b != .altro

/-- c) holdings, whether or not represented by securities, are «lettera c)»
goods for c. 5 and c. 7; c. 4 (art. 101 c. 5) only for e) securities. -/
def letteraC (b : Bene) : Bool := b == .titoloC || b == .quotaNonTitoloC

end A103

/-! ## Art. 104 — Spese per prestazioni di lavoro -/
namespace A104

/-- @fonte tu_imposte_redditi 104 1
Deductible employment costs «comprendono anche quelle sostenute in denaro o in
natura a titolo di liberalita' a favore dei lavoratori, salvo il disposto
dell'articolo 109, comma 1». `capArt109c1` is the art. 109 c. 1 limit for
welfare spending. -/
def speseLavoro (retribuzioni liberalita : Euro) (liberalitaUtilitaSociale : Bool) (capArt109c1 : Euro) : Euro :=
  retribuzioni + (if liberalitaUtilitaSociale then min liberalita capArt109c1 else liberalita)

/-- Kind of accommodation cost for c. 2. -/
inductive Struttura | mensaGeneralita | alloggioTrasferta | altraRecettiva | fabbricatoDipendenti
  deriving DecidableEq

/-- @fonte tu_imposte_redditi 104 2
Costs of recreational/accommodation structures are not deductible, except
canteens for all employees and lodging for employees on temporary transfer;
buildings let to employees: deductible up to the fringe benefit of art. 53
c. 6 c), in full in the year of relocation of residence and the two following. -/
def deducibileStruttura (s : Struttura) (spesa fringeBenefitArt53 : Euro) (anniDalTrasferimento : Option Nat) : Euro :=
  match s with
  | .mensaGeneralita | .alloggioTrasferta => spesa
  | .altraRecettiva => 0
  | .fabbricatoDipendenti =>
    match anniDalTrasferimento with
    | some n => if n ≤ 2 then spesa else min spesa fringeBenefitArt53
    | none => min spesa fringeBenefitArt53

/-- @fonte tu_imposte_redditi 104 3
Board and lodging on business trips outside the municipality: «ammontare
giornaliero non superiore a euro 180,76», 258.23 abroad; own or hired car:
mileage or hire rates of cars up to 17 fiscal horsepower (20 diesel).
Returns the deductible daily board-and-lodging amount. -/
def vittoAlloggioGiornaliero (spesa : Euro) (estero : Bool) : Euro :=
  min spesa (if estero then 25823 else 18076)

/-- Fiscal-horsepower cap for car costs on trips. -/
def cavalliFiscaliMassimi (diesel : Bool) : Nat := if diesel then 20 else 17

/-- @fonte tu_imposte_redditi 104 4
Board, lodging and non-scheduled public transport (taxi, NCC) in Italy for
employee trips, and analytic refunds, are deductible within cc. 1–3 limits
only if paid by bank/postal transfer or other traceable means (art. 14 TU
versamenti). -/
def deducibileTrasfertaItalia (importoNeiLimiti : Euro) (tracciabile : Bool) : Euro :=
  if tracciabile then importoNeiLimiti else 0

/-- @fonte tu_imposte_redditi 104 5
Licensed road hauliers may deduct, instead of actual costs, «euro 59,65 al
giorno, elevate a euro 95,80 per le trasferte all'estero», net of travel costs.
@fonte tu_imposte_redditi 104 6
Same for the reddito of art. 52 c. 1 a) (member-drivers of cooperatives) if
the cooperative itself does not deduct it or the actual costs. -/
def forfaitAutotrasporto (giorniItalia giorniEstero : Int) : Euro := giorniItalia * 5965 + giorniEstero * 9580

/-- @fonte tu_imposte_redditi 104 6
The member may use the flat amount only if the cooperative does not. -/
def forfaitSocioCooperativa (cooperativaDeduce : Bool) (giorniItalia giorniEstero : Int) : Euro :=
  if cooperativaDeduce then 0 else forfaitAutotrasporto giorniItalia giorniEstero

/-- @fonte tu_imposte_redditi 104 7
Directors' fees «sono deducibili nell'esercizio in cui sono corrisposti»;
profit-sharing ones (also to promoters and founders) are deductible «anche se
non imputati al conto economico». -/
def esercizioDeduzioneAmministratori (esercizioPagamento : Anno) : Anno := esercizioPagamento

/-- @fonte tu_imposte_redditi 104 7
Directors' fees of art. 82 c. 1 companies and entities: deductible «nell'esercizio
in cui sono corrisposti» (none while unpaid); those paid as a share of profits
(also to promoters and founding members) are deductible «anche se non imputati
al conto economico», the others only if booked. Returns the year of deduction. -/
def deduzioneCompensoAmministratore (esercizioPagamento : Option Anno)
    (partecipazioneUtili imputatoContoEconomico : Bool) : Option Anno :=
  match esercizioPagamento with
  | none => none
  | some a => if partecipazioneUtili || imputatoContoEconomico then some a else none

/-- @fonte tu_imposte_redditi 104 8
Employees' and associati's profit shares are deducted in the accrual year
«indipendentemente dalla imputazione al conto economico» (save art. 118 c. 15
b)). -/
def partecipazioneUtiliDeducibile (importo : Euro) (contrattoArt118c15b : Bool) : Euro :=
  if contrattoArt118c15b then 0 else importo

/-- @fonte tu_imposte_redditi 104 9
Share-based payment costs are deductible «al momento della consegna ai
beneficiari …, in misura corrispondente alla quota di opzioni esercitate … o
al momento dell'estinzione della relativa passivita'». -/
def pagamentoBasatoSuAzioni (costoImputato : Euro) (opzioniEsercitate opzioniTotali : Int)
    (consegnaOEstinzione : Bool) : Euro :=
  if consegnaOEstinzione && opzioniTotali ≠ 0 then costoImputato * opzioniEsercitate / opzioniTotali else 0

/-- Facts for the super-deduction on new hires, cc. 10–18. -/
structure NuoveAssunzioni where
  /-- business carried on ≥ 365 days in the period in progress at 31.12.2023 -/
  giorniAttivita2023 : Nat
  inLiquidazione : Bool
  /-- permanent employees at the end of the period -/
  dipendentiIndeterminatoFine : Int
  /-- average permanent employees in the previous period -/
  mediaIndeterminatoPrecedente : Int
  /-- all employees (also fixed-term) at the end of the period -/
  dipendentiTotaliFine : Int
  /-- average of all employees in the period at 31.12.2023 (or previous one, c. 17) -/
  mediaTotaliRiferimento : Int
  /-- reductions in controlled / same-owner companies -/
  diminuzioniGruppo : Int
  /-- actual cost of the new hires (weighted by Annex G coefficients, c. 14) -/
  costoNuoviAssunti : Euro
  /-- increase of B.9 payroll cost over the reference year -/
  incrementoCostoPersonale : Euro

/-- @fonte tu_imposte_redditi 104 11
The increase counts only if permanent staff at year-end exceeds the previous
average, net of decreases in group companies. -/
def incrementoRilevante (n : NuoveAssunzioni) : Bool :=
  n.dipendentiIndeterminatoFine - n.diminuzioniGruppo > n.mediaIndeterminatoPrecedente

/-- @fonte tu_imposte_redditi 104 12
«Il costo riferibile all'incremento occupazionale e' pari al minor importo tra
il costo effettivo relativo ai nuovi assunti e l'incremento complessivo del
costo del personale risultante dal conto economico».
@fonte tu_imposte_redditi 104 13
«Nessun costo e' riferibile all'incremento occupazionale» if total employees
at year-end are ≤ the average of the reference period. -/
def costoIncremento (n : NuoveAssunzioni) : Euro :=
  if n.dipendentiTotaliFine ≤ n.mediaTotaliRiferimento || !incrementoRilevante n then 0
  else max 0 (min n.costoNuoviAssunti n.incrementoCostoPersonale)

/-- @fonte tu_imposte_redditi 104 10
For the period after the one in progress at 31.12.2023, the cost of new
permanent hires «e' maggiorato … di un importo pari al 20 per cento del costo
riferibile all'incremento occupazionale»; only for firms active ≥ 365 days in
the reference period, not in liquidation. Returns the extra deduction.
@fonte tu_imposte_redditi 104 17
Extended to the period after 31.12.2024 and the two following, measuring each
year's increase against the previous year. -/
def maggiorazione (n : NuoveAssunzioni) : Euro :=
  if n.giorniAttivita2023 ≥ 365 && !n.inLiquidazione then pct (costoIncremento n) 20 100 else 0

/-- @fonte tu_imposte_redditi 104 14
The cost of each new hire in an Annex G category «e' moltiplicato per
coefficienti di maggiorazione» (also for the B.9 increase).
@fonte tu_imposte_redditi 104 15
The ministerial coefficients must keep «la complessiva maggiorazione» within
10 % of the labour cost of those categories.
@parziale the coefficients are set by decree: input `coeff` (num/den) -/
def costoPonderato (costo : Euro) (categoriaAllegatoG : Bool) (coeff : Quota) : Euro :=
  if categoriaAllegatoG then applicaQuota costo coeff else costo

/-- The decree's coefficients respect the 10 % ceiling of c. 15. -/
def coefficienteAmmesso (costoCategorie maggiorazioneComplessiva : Euro) : Bool :=
  maggiorazioneComplessiva ≤ pct costoCategorie 10 100

/-- @fonte tu_imposte_redditi 104 16
Advance payments for the period after 31.12.2023 ignore the measure; for the
period after 31.12.2024 the previous tax is recomputed without cc. 10–15.
@fonte tu_imposte_redditi 104 18 a
For the period after 31.12.2025 and the two following, the previous tax is
computed without cc. 10–16.
@fonte tu_imposte_redditi 104 18 b
For the period after 31.12.2024 and the two following, c. 17 is ignored.
Returns the «imposta del periodo precedente» for the advance. -/
def impostaPerAcconto (impostaEffettiva impostaSenzaAgevolazione : Euro) (agevolazioneNelPrecedente : Bool) : Euro :=
  if agevolazioneNelPrecedente then impostaSenzaAgevolazione else impostaEffettiva

end A104

end LeanLeggi.Codice.ImposteRedditi.ParteB
