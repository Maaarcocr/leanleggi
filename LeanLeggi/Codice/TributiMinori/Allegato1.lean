import LeanLeggi.Codice.TributiMinori.Art001_023
/-!
# TU tributi erariali minori, allegato 1: tariffe dell'imposta sulle assicurazioni

Allegato 1 holds tabella A («Tariffa generale per le assicurazioni soggette
all'imposta in misura ordinaria», ex tariffa allegato A L. 1216/1961), tabella
B («Tariffa speciale per le assicurazioni soggette alla imposta in misura
ridotta», ex tariffa allegato B) and tabella C («Tabella delle assicurazioni e
dei contratti vitalizi esenti da imposta», ex tabella allegato C).

**Source.** Normattiva shows the three tables only as «Parte di provvedimento
in formato grafico»; the text encoded here is that of the Gazzetta Ufficiale
(S.O. n. 40/L to G.U. n. 279 of 28 November 2024, pp. 59–65), with the
amendments recorded in the Normattiva update notes applied:
* (3) L. 199/2025 art. 1 c. 61 b): art. 19 of tabella A «e' sostituito» (the
  former two sub-items 1) and 2), both at 12,50, become one item at 12,50);
* (5) D.Lgs. 141/2026 art. 5 c. 1 t)–v): wording of arts. 7 and 22 of
  tabella A and arts. 1 and 3 of tabella B («tariffa allegato A)» →
  «tariffa di cui alla tabella A», etc.), art. 4 of tabella C extended to
  «la legge 5 luglio 1961, n. 635», art. 10 of tabella C «e' abrogato», art.
  «11-bis» of tabella C renumbered «12».

Rates of tabella A are «Imposta proporzionale percentuale sul premio
comprensiva di ogni addizionale», in basis points (`PuntiBase`, 21,25 per
cento = 2125). Tabella B gives fractions of tabella A taxes (a quarter of
2,50 % is 0,625 %, not a whole number of basis points), so a rate of
allegato 1 is an `Aliquota`, a fraction of the premium.

Wired to: art. 1 cc. 1, 3, 4, 5 (`regimeArt1`, `aliquotaNavigazioneMarittima`,
see `regimeArt1Allegato1`), art. 2 c. 1 (A.19), art. 4 c. 1
(`aliquotaRiassicurazione`, see `aliquotaRiassicurazioneAllegato1`).
-/
namespace LeanLeggi.Codice.TributiMinori.Allegati
open LeanLeggi.Codice LeanLeggi.Codice.TributiMinori

/-- A rate as a fraction `num / den` of the taxable premium. -/
structure Aliquota where
  num : Int
  den : Int
  deriving DecidableEq, Repr

/-- A rate in basis points. -/
def Aliquota.diPB (p : PuntiBase) : Aliquota := ⟨p, 10000⟩

/-- Tax on a premium at this rate (truncated to the cent). -/
def Aliquota.applica (a : Aliquota) (x : Euro) : Euro := pct x a.num a.den

/-- Same rate (cross-multiplication). -/
def Aliquota.uguale (a b : Aliquota) : Bool := a.num * b.den == b.num * a.den

/-! ## Tabella A -/

/-- The items of tabella A: article of the tariff and, where it has them,
the lettera (or, for art. 3 A), the second row «Se derivanti da trasporti
ferroviari …», which carries its own rate). -/
inductive VoceA
  | a1A | a1B | a2A | a2B | a3A | a3AFerrovia | a3B | a4 | a5 | a6 | a7A | a7B
  | a8A | a8B | a8C | a8D | a9 | a10A | a10B | a10C | a11A | a11B
  | a12 | a13 | a14 | a15 | a16 | a17 | a18 | a19 | a20 | a21 | a22 | a23 | a24
  deriving DecidableEq, Repr

/-- Rates of tabella A («Imposta proporzionale percentuale sul premio
comprensiva di ogni addizionale»), in basis points.
@fonte tu_tributi_minori all.1 A.1.A
@fonte tu_tributi_minori all.1 A.1.B
@fonte tu_tributi_minori all.1 A.2.A
@fonte tu_tributi_minori all.1 A.2.B
@fonte tu_tributi_minori all.1 A.3.A
@fonte tu_tributi_minori all.1 A.3.A.ferrovia
@fonte tu_tributi_minori all.1 A.3.B
@fonte tu_tributi_minori all.1 A.4
@fonte tu_tributi_minori all.1 A.5
@fonte tu_tributi_minori all.1 A.6
@fonte tu_tributi_minori all.1 A.7.A
@fonte tu_tributi_minori all.1 A.7.B
@fonte tu_tributi_minori all.1 A.8.A
@fonte tu_tributi_minori all.1 A.8.B
@fonte tu_tributi_minori all.1 A.8.C
@fonte tu_tributi_minori all.1 A.8.D
@fonte tu_tributi_minori all.1 A.9
@fonte tu_tributi_minori all.1 A.10.A
@fonte tu_tributi_minori all.1 A.10.B
@fonte tu_tributi_minori all.1 A.10.C
@fonte tu_tributi_minori all.1 A.11.A
@fonte tu_tributi_minori all.1 A.11.B
@fonte tu_tributi_minori all.1 A.12
@fonte tu_tributi_minori all.1 A.13
@fonte tu_tributi_minori all.1 A.14
@fonte tu_tributi_minori all.1 A.15
@fonte tu_tributi_minori all.1 A.16
@fonte tu_tributi_minori all.1 A.17
@fonte tu_tributi_minori all.1 A.18
@fonte tu_tributi_minori all.1 A.19
@fonte tu_tributi_minori all.1 A.20
@fonte tu_tributi_minori all.1 A.21
@fonte tu_tributi_minori all.1 A.22
@fonte tu_tributi_minori all.1 A.23
@fonte tu_tributi_minori all.1 A.24
* 1 A), 1 B): «Soppresso dall'art. 13 D.Lgs. n. 47 del 2000» — 2,50 (the
  rate is still printed; see `soppressaA`);
* 2 A) navigation risks («navigazione marittima, fluviale, lacuale ed
  aerea», land legs included if navigation prevails; «prolungamenti delle
  dette assicurazioni rilasciati per concedere garanzia per giacenze a terra
  che non superino la durata di 60 giorni») — 7,50;
  2 B) «navi, galleggianti ed aeromobili durante la costruzione, le
  riparazioni o la demolizione» — 7,50;
* 3 A) land or mixed transport when the land risk prevails — 12,50; «Se
  derivanti da trasporti ferroviari o da trasporti promiscui per strada o
  ferrovia, quando sia prevalente il tragitto da percorrere in ferrovia» —
  12,50; 3 B) «bagagli quando non sono assunte con polizza» — 12,50;
* 4 «responsabilita' civile generale» — 21,25;
* 5 «disgrazie accidentali; … malattie; … danni di interruzione di
  esercizio o di produzione in conseguenza di disgrazie accidentali,
  mentali, malattie, morte delle persone addette» — 2,50;
* 6 «furto … rapina» — 21,25;
* 7 A) fire, lightning, explosion, «rischio locativo ed il ricorso dei
  vicini … od altre garanzie diverse da quelle previste dalla presente
  tariffa, dalla tariffa di cui alla tabella B e dalla tabella C prestate in
  accessorio ad assicurazioni contro i danni dell'incendio» (wording as
  amended by D.Lgs. 141/2026) — 21,25; 7 B) «globali incendio e furto» —
  21,25;
* 8 A) crops against bad weather before harvest, fire excluded — 2,50; 8 B)
  «mortalita', le malattie e le disgrazie accidentali del bestiame» — 2,50;
  8 C) civil liability of farms and agricultural machines — 12,50; 8 D) fire
  and like risks of rural buildings, farm equipment, woods, crops — 12,50;
* 9 machinery breakdown and erection risks — 21,25;
* 10 A) civil liability of nuclear plants, B) material damage to nuclear
  installations, C) accident, illness or crop damage from nuclear
  explosions or radiation — 2,50 each;
* 11 A) film production losses from injury, illness or death of persons
  engaged, B) «danni ai films» — 21,25 each;
* 12 «cauzioni … infedelta' dei prestatori d'opera» — 12,50;
* 13 «solvibilita' dei debitori» — 12,50;
* 14 employment risks other than death linked to the «cessione del quinto
  dello stipendio» — 2,50;
* 15 «spese legali» — 21,25;
* 16 «ritiro della patente di guida a seguito di investimento» — 12,50;
* 17 «rotture di vetri, cristalli, specchi ed altri oggetti fragili» —
  21,25;
* 18 rain risk of hoteliers, organisers of outdoor events, holidays and
  journeys — 21,25;
* 19 (as substituted by L. 199/2025 art. 1 c. 61 b)) «Assicurazioni dei
  rischi (compresi quelli di cui agli artt. 4, 5, 6, 7, 15, 17 e 24) inerenti
  al veicolo o al natante o ai danni causati dalla loro circolazione, anche
  nel caso in cui non siano assicurati con lo stesso contratto
  dell'assicurazione obbligatoria della responsabilita' civile» — 12,50
  (for contracts «stipulati o rinnovati a decorrere dal 1° gennaio 2026»,
  L. 199/2025 art. 1 c. 64: always, under the testo unico, art. 100);
* 20 global insurance of building owners and condominiums — 21,25;
* 21 global insurance of the private dwelling and head of family — 21,25;
* 22 «Assicurazioni non comprese nella presente tariffa, nella tariffa di
  cui alla tabella B e nella tabella C» (as amended) — 21,25;
* 23 «Soppresso dall'art. 13 D.Lgs. n. 47 del 2000» — 2,50;
* 24 «Assicurazioni assistenza» — 10 (no contracts indicated, no
  liquidation norm). -/
def aliquotaA : VoceA → PuntiBase
  | .a1A | .a1B => 250
  | .a2A | .a2B => 750
  | .a3A | .a3AFerrovia | .a3B => 1250
  | .a4 => 2125
  | .a5 => 250
  | .a6 | .a7A | .a7B => 2125
  | .a8A | .a8B => 250
  | .a8C | .a8D => 1250
  | .a9 => 2125
  | .a10A | .a10B | .a10C => 250
  | .a11A | .a11B => 2125
  | .a12 | .a13 => 1250
  | .a14 => 250
  | .a15 => 2125
  | .a16 => 1250
  | .a17 | .a18 => 2125
  | .a19 => 1250
  | .a20 | .a21 | .a22 => 2125
  | .a23 => 250
  | .a24 => 1000

/-- @fonte tu_tributi_minori all.1 A.1.A
@fonte tu_tributi_minori all.1 A.1.B
@fonte tu_tributi_minori all.1 A.23
«Soppresso dall'art. 13 D.Lgs. n. 47 del 2000»: no tax is due under these
items, though the table still prints «2,50». -/
def soppressaA : VoceA → Bool
  | .a1A | .a1B | .a23 => true
  | _ => false

/-- @fonte tu_tributi_minori all.1 A.24
Column «Norme per la liquidazione dell'imposta»: «L'imposta si liquida con le
norme stabilite dall'articolo 5 del testo unico» (then «Id.») for every
article but 24, where the column is empty. -/
def liquidazioneArt5 (v : VoceA) : Bool := v != .a24

/-- The rate of tabella A art. 19 (kept under its former name). -/
def aliquotaA19 : PuntiBase := aliquotaA .a19

/-! ## Tabella B -/

/-- The three articles of tabella B. -/
inductive VoceB
  /-- «Case popolari ed economiche»: «Contratti di assicurazioni sulla vita
  umana a garanzia della casa» -/
  | b1
  /-- «Impiegati dello Stato»: «Contratti relativi alle assicurazioni
  integrative degli impiegati civili e militari dello Stato» -/
  | b2
  /-- «Cooperative edilizie sovvenzionate dallo Stato»: «Assicurazioni
  contro i danni previsti dall'articolo 7 lettera a) della tariffa di cui
  alla tabella A» -/
  | b3
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori all.1 B.1
@fonte tu_tributi_minori all.1 B.2
@fonte tu_tributi_minori all.1 B.3
«MISURA DELL'IMPOSTA»: B.1 «Un quarto dell'imposta stabilita dall'art. 1
lettera a) della tariffa di cui alla tabella A»; B.2 «Id.»; B.3 «Un quinto
dell'imposta stabilita dall'art. 7 lettera a) della tariffa di cui alla
tabella A» (wording of B.1 and B.3 as amended by D.Lgs. 141/2026). Notes: «L'
imposta si liquida con le norme di cui all'articolo 5 del testo unico» (B.1),
«Id.» (B.2, B.3). Returns the tabella A item and the divisor. -/
def riferimentoB : VoceB → VoceA × Nat
  | .b1 | .b2 => (.a1A, 4)
  | .b3 => (.a7A, 5)

/-- Rate of a tabella B item: the fraction of the tabella A rate it refers
to (as printed: A.1 A) is suppressed, see `AnomalieAllegatiGU`). -/
def aliquotaB (b : VoceB) : Aliquota :=
  let (v, d) := riferimentoB b
  ⟨aliquotaA v, 10000 * (d : Int)⟩

/-- B.1 tax on a premium: a quarter of the A.1 a) tax. -/
def impostaB1 (imponibile : Euro) : Euro := (aliquotaB .b1).applica imponibile

/-- B.3 tax on a premium: a fifth of the A.7 a) tax. -/
def impostaB3 (imponibile : Euro) : Euro := (aliquotaB .b3).applica imponibile

/-! ## Tabella C -/

/-- The articles of tabella C (12 = former 11-bis, renumbered by D.Lgs.
141/2026; 10 repealed by it). -/
inductive VoceC
  | c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8 | c9 | c10 | c11 | c12
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori all.1 C.1
@fonte tu_tributi_minori all.1 C.2
@fonte tu_tributi_minori all.1 C.3
@fonte tu_tributi_minori all.1 C.4
@fonte tu_tributi_minori all.1 C.5
@fonte tu_tributi_minori all.1 C.7
@fonte tu_tributi_minori all.1 C.8
@fonte tu_tributi_minori all.1 C.9
@fonte tu_tributi_minori all.1 C.11
@fonte tu_tributi_minori all.1 C.12
Operations exempt from the insurance tax (art. 1 c. 4), by article:
* 1 operations of mutual aid societies registered under L. 3818/1886 «che
  non siano soggette alle disposizioni del decreto legislativo 7 settembre
  2005, n. 209»;
* 2 compulsory insurance against accidents at work and occupational
  diseases (D.P.R. 1124/1965, D.L. 1765/1935);
* 3 conversion of capital into life annuities by INPS (D.L. 1827/1935) and
  «ogni altra forma di assicurazione gestita dall'I.N.P.S.»;
* 4 insurance and reinsurance of export credits «stipulate ai sensi della
  legge 22 dicembre 1953, numero 955 e della legge 5 luglio 1961, n. 635»
  (the second law added by D.Lgs. 141/2026);
* 5 operations of mutual livestock insurers in Sardinia;
* 6 see `esenteC6` (ten-year limit);
* 7 insurance of art works, films and exhibition material of «La Biennale di
  Venezia», in Italy and abroad;
* 8 insurance of goods of the «Opera nazionale combattenti ed enti
  assimilati»;
* 9 insurance by the «Ente delle Tre Venezie» for its institutional
  activity;
* 10 «abrogato» (D.Lgs. 141/2026);
* 11 «Assicurazione sulla vita di qualunque specie, ivi compresi i
  contratti di rendita vitalizia e i contratti di capitalizzazione»;
* 12 (ex 11-bis) «Assicurazioni contro i danni derivanti da eventi
  calamitosi di qualunque specie relativamente a unita' immobiliari ad uso
  abitativo».
Returns whether the item exempts, the facts for art. 6 aside. -/
def esenteC : VoceC → Bool
  | .c10 => false
  | _ => true

/-- @fonte tu_tributi_minori all.1 C.6
«Contratti di assicurazione stipulati dalle societa' nazionali assuntrici di
trasporti aerei di linea, per il trasporto di cose o di persone» — note:
«L'esenzione ha la durata di dieci anni dalla data dell'atto costitutivo
delle singole societa'». `atto` = date of the company's deed of
incorporation, `d` = date of the premium payment. -/
def esenteC6 (atto d : Data) : Bool :=
  d.lt { atto with anno := atto.anno + 10 }

/-!
@nonnormativo tu_tributi_minori all.1 C.10 repealed by D.Lgs. 141/2026 art. 5 c. 1 v) n. 2
-/

/-! ## Wiring: art. 1 cc. 1, 3, 4, 5 and art. 4 -/

/-- Which item of each table a contract falls in (classification of the
contract: an input), and the facts some items need. -/
structure VociContratto where
  /-- item of tabella A; `none` = none of arts. 1–21, 23, 24, hence art. 22
  («Assicurazioni non comprese nella presente tariffa …») -/
  voceA : Option VoceA := none
  voceB : Option VoceB := none
  voceC : Option VoceC := none
  /-- C.6: date of the deed of incorporation of the airline -/
  attoCostitutivo : Data := ⟨0, 1, 1⟩
  /-- date of the premium payment -/
  dataPremio : Data := ⟨2027, 1, 1⟩
  /-- art. 1 c. 5: risks of maritime navigation of ships registered in Italy -/
  navigazioneMarittimaNaveItaliana : Bool := false
  /-- A.2 A) and art. 1 c. 5: days of on-land storage covered by an
  extension, if the contract is such an extension -/
  prolungamentoGiacenza : Option Nat := none
  deriving DecidableEq, Repr

/-- The tabella C item exempts the contract. -/
def inTabellaCVoce (v : VociContratto) : Bool :=
  match v.voceC with
  | some .c6 => esenteC6 v.attoCostitutivo v.dataPremio
  | some c => esenteC c
  | none => false

/-- The tabella A item of the contract: art. 22 when none is given; an
extension for on-land storage of more than 60 days is not in 2 A) («giacenze a
terra che non superino la durata di 60 giorni»), so it falls in art. 22. -/
def voceAEffettiva (v : VociContratto) : VoceA :=
  match v.voceA with
  | some .a2A =>
      match v.prolungamentoGiacenza with
      | some g => if g > 60 then .a22 else .a2A
      | none => .a2A
  | some a => a
  | none => .a22

/-- @fonte tu_tributi_minori 1 3
@fonte tu_tributi_minori 1 5
Rate of the contract under allegato 1: tabella B's when listed there (art. 1
c. 3), else tabella A's, reduced to 0,05 % for 2 A) maritime risks of
Italian ships (art. 1 c. 5, `aliquotaNavigazioneMarittima`); `none` for a
suppressed item. -/
def aliquotaAllegato1 (v : VociContratto) : Option Aliquota :=
  match v.voceB with
  | some b => some (aliquotaB b)
  | none =>
    let a := voceAEffettiva v
    if soppressaA a then none
    else if a == .a2A then
      match aliquotaNavigazioneMarittima v.dataPremio v.navigazioneMarittimaNaveItaliana
              v.prolungamentoGiacenza with
      | some r => some (Aliquota.diPB r)
      | none => some (Aliquota.diPB (aliquotaA a))
    else some (Aliquota.diPB (aliquotaA a))

/-- How a contract is treated under art. 1 with allegato 1. -/
inductive RegimeAllegato1
  | fuoriCampo | abbonamento | esente
  /-- the item of tabella A is «Soppresso» -/
  | soppressa
  | soggetta (aliquota : Aliquota)
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori 1 1
@fonte tu_tributi_minori 1 3
@fonte tu_tributi_minori 1 4
Art. 1 with allegato 1: `regimeArt1` decides scope, abbonamento and
exemptions (tabella C membership computed from the item, `inTabellaCVoce`);
a taxable contract pays the rate of `aliquotaAllegato1`. The fields `aliqA`,
`aliqB` of the facts are not used: the tables supply them. -/
def regimeArt1Allegato1 (a : Assicurazione) (f : FattiRegimeArt1) (v : VociContratto) :
    RegimeAllegato1 :=
  match regimeArt1 a { f with inTabellaC := f.inTabellaC || inTabellaCVoce v } with
  | .fuoriCampo => .fuoriCampo
  | .abbonamento => .abbonamento
  | .esente => .esente
  | .soggetta _ =>
    match aliquotaAllegato1 v with
    | some r => .soggetta r
    | none => .soppressa

/-- Tax on a premium payment under art. 1 and allegato 1. -/
def impostaAllegato1 (a : Assicurazione) (f : FattiRegimeArt1) (v : VociContratto)
    (imponibile : Euro) : Euro :=
  match regimeArt1Allegato1 a f v with
  | .soggetta r => r.applica imponibile
  | _ => 0

/-- @fonte tu_tributi_minori 4 1
Art. 4 c. 1 with allegato 1: reinsurance is untaxed when the original
insurance paid the tax, is «compres[a] nella tabella C» or is otherwise
exempt; else it is taxed «avuto riguardo all'oggetto dell'assicurazione
originaria, con le aliquote stabilite nella tariffa di cui all'allegato 1»
(`v` = items of the original insurance). -/
def aliquotaRiassicurazioneAllegato1 (originariaTassata originariaEsente : Bool)
    (originaria : Assicurazione) (v : VociContratto) : Option Aliquota :=
  if originariaTassata || inTabellaCVoce v || originariaEsente then none
  else if soggettaTariffa originaria then aliquotaAllegato1 v else none

/-! ## Checks -/

/-- A car insured in Italy under art. 19 of tabella A pays 12,5 %. -/
theorem auto_A19 :
    regimeArt1Allegato1 { ramo := .veicoliNaviAeromobili, immatricolatoInItalia := true } {}
      { voceA := some .a19 } = .soggetta ⟨1250, 10000⟩ := by decide

/-- Tabella A art. 19 agrees with art. 2 c. 1 («nella misura del 12,5 per
cento»), for every risk of the vehicle after 1 January 2026. -/
theorem A19_coerente_art2 :
    [RischioVeicolo.rcObbligatoria, .altroRischioVeicolo, .infortunioConducente, .assistenzaStradale].all
      (fun r => aliquotaVeicoli r ⟨2027, 1, 1⟩ == some aliquotaA19) = true := by decide

/-- A home fire policy (7 A) on 1.000 €: 212,50 €; the same for a building
cooperative subsidised by the State (B.3): a fifth, 42,50 €. -/
theorem incendio_A7_B3 :
    impostaAllegato1 { ramo := .immobiliEContenuto, immobiliInItalia := true } {}
      { voceA := some .a7A } 100000 = 21250 ∧
    impostaAllegato1 { ramo := .immobiliEContenuto, immobiliInItalia := true } {}
      { voceA := some .a7A, voceB := some .b3 } 100000 = 4250 := by decide

/-- B.3 on a 1.000 € premium: 212,50 / 5 = 42,50 €. -/
theorem B3_quinto : impostaB3 100000 = 4250 := by decide

/-- B.1: a quarter of 2,50 % of 1.000 € is 6,25 € (0,625 %). -/
theorem B1_quarto : impostaB1 100000 = 625 := by decide

/-- A contract in no item of the tariff pays art. 22, 21,25 %. -/
theorem residuale_A22 :
    regimeArt1Allegato1 { ramo := .danniAltro, contraenteCollegatoItalia := true } {} {} =
      .soggetta ⟨2125, 10000⟩ := by decide

/-- Life insurance (C.11) is exempt; a policy on dwellings against natural
disasters (C.12, ex 11-bis) too; C.10 no longer exempts. -/
theorem vita_calamita_esenti :
    regimeArt1Allegato1 { ramo := .vita, contraenteCollegatoItalia := true } {}
      { voceC := some .c11 } = .esente ∧
    regimeArt1Allegato1 { ramo := .immobiliEContenuto, immobiliInItalia := true } {}
      { voceC := some .c12 } = .esente ∧
    regimeArt1Allegato1 { ramo := .danniAltro, contraenteCollegatoItalia := true } {}
      { voceC := some .c10 } = .soggetta ⟨2125, 10000⟩ := by decide

/-- C.6: an airline incorporated on 1 March 2020 is exempt on 28 February
2030, not on 1 March 2030. -/
theorem C6_dieci_anni :
    inTabellaCVoce { voceC := some .c6, attoCostitutivo := ⟨2020, 3, 1⟩, dataPremio := ⟨2030, 2, 28⟩ } = true ∧
    inTabellaCVoce { voceC := some .c6, attoCostitutivo := ⟨2020, 3, 1⟩, dataPremio := ⟨2030, 3, 1⟩ } = false := by
  decide

/-- Art. 1 c. 5 on 2 A): hull insurance of an Italian ship pays 0,05 %, an
aircraft's 7,50 %. -/
theorem A2A_nave_italiana :
    aliquotaAllegato1 { voceA := some .a2A, navigazioneMarittimaNaveItaliana := true } = some ⟨5, 10000⟩ ∧
    aliquotaAllegato1 { voceA := some .a2A } = some ⟨750, 10000⟩ := by decide

/-- A suppressed item (A.23) bears no tax. -/
theorem A23_soppressa :
    regimeArt1Allegato1 { ramo := .vita, contraenteCollegatoItalia := true } {}
      { voceA := some .a23 } = .soppressa := by decide

/-- Reinsurance of an untaxed, non-exempt fire policy: 21,25 %; of a life
policy (C.11): none. -/
theorem riassicurazione :
    aliquotaRiassicurazioneAllegato1 false false
      { ramo := .immobiliEContenuto, immobiliInItalia := true } { voceA := some .a7A } = some ⟨2125, 10000⟩ ∧
    aliquotaRiassicurazioneAllegato1 false false
      { ramo := .vita, contraenteCollegatoItalia := true } { voceC := some .c11 } = none := by decide

end LeanLeggi.Codice.TributiMinori.Allegati
