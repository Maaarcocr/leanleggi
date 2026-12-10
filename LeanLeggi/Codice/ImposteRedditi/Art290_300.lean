import LeanLeggi.Codice.ImposteRedditi.VocabolarioD
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), artt. 290–300
Tonnage tax (artt. 290–297) and the 25 % surcharge on pornographic
material (artt. 298–300).

@nonnormativo tu_imposte_redditi 292 8 pure delegation to a ministerial decree for cc. 6–7
@nonnormativo tu_imposte_redditi 297 1 pure delegation to a ministerial decree («sono adottate le disposizioni applicative»)
@nonnormativo tu_imposte_redditi 300 1 administrative collaboration agreements may be signed; no tax rule
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteD
open LeanLeggi.Codice

/-! ## Art. 290 — Scope of the tonnage tax -/

/-- A ship operated by the company. -/
structure Nave where
  /-- ship of art. 48 c. 1 a) TU IVA -/
  naveArt48TuIva : Bool
  /-- entered in the registro internazionale (DL 457/1997) -/
  registroInternazionale : Bool
  /-- armata by the taxpayer (otherwise chartered) -/
  armataDalContribuente : Bool
  stazzaNetta : Nat
  /-- ro-ro or ro-ro pax ferry -/
  roRo : Bool := false
  /-- used on traffic between national ports (also as leg of an international voyage) -/
  cabotaggioNazionale : Bool := false
  /-- embarks only Italian or EU personnel -/
  soloPersonaleItalianoOUe : Bool := true

/-- @fonte tu_imposte_redditi 290 1
Eligible ships: art. 48 c. 1 a) TU IVA ships in the international register
operated by the company, plus chartered ships «il cui tonnellaggio non sia
superiore al 50 per cento di quello complessivamente utilizzato».
`tonnNoleggiato`/`tonnTotale` are the group totals. -/
def naveAmmissibile (n : Nave) (tonnNoleggiato tonnTotale : Nat) : Bool :=
  n.naveArt48TuIva && n.registroInternazionale &&
    (n.armataDalContribuente || 2 * tonnNoleggiato ≤ tonnTotale)

/-- State of the option in a given period. -/
structure OpzioneTonnage where
  /-- first period of the (current) decade -/
  annoInizio : Nat
  /-- years in which the taxpayer revoked at the end of a decade -/
  revocataAlTermineDi : Nat → Bool
  /-- the option covers all eligible ships of the group (art. 2359 c.c.) -/
  tutteLeNaviDelGruppo : Bool

/-- @fonte tu_imposte_redditi 290 1
«L'opzione e' irrevocabile per dieci esercizi sociali. Al termine del
decennio, l'opzione si intende tacitamente rinnovata per un altro decennio, a
meno che non sia revocata»; it must cover all ships of the group. Whether the
option is in force in period `y`. -/
def opzioneVigente (o : OpzioneTonnage) (y : Nat) : Bool :=
  o.tutteLeNaviDelGruppo && o.annoInizio ≤ y &&
    -- no revocation at the end of any earlier decade
    ((List.range ((y - o.annoInizio) / 10)).all fun k => !o.revocataAlTermineDi (o.annoInizio + 10 * (k + 1) - 1))

theorem tonnage_rinnovo : opzioneVigente ⟨2020, fun _ => false, true⟩ 2035 = true := by decide
theorem tonnage_revoca : opzioneVigente ⟨2020, fun y => y == 2029, true⟩ 2031 = false := by decide

/-- @fonte tu_imposte_redditi 290 2
«L'opzione non puo' essere esercitata e se esercitata viene meno con effetto
dal periodo d'imposta in corso» for companies in liquidation or dissolution
and companies in difficulty (art. 2 punto 18 Reg. (UE) 651/2014). -/
def opzioneEsclusa290 (liquidazioneOScioglimento impresaInDifficolta : Bool) : Bool :=
  liquidazioneOScioglimento || impresaInDifficolta

/-- Activities of c. 3. -/
inductive AttivitaNave
  | trasportoMerci | trasportoPasseggeri | assistenzaAltoMare
  /-- d) towage, with the share of the year that is maritime transport -/
  | rimorchio (quotaTrasportoPct : Nat)
  | altra
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 290 3
Ships «con un tonnellaggio superiore alle 100 tonnellate di stazza netta»
used for a)–d); towage only if «piu' del 50 per cento dell'attivita'
annuale della nave costituisca trasporto marittimo e limitatamente a tale
attivita'». -/
def attivitaAgevolata (n : Nave) (a : AttivitaNave) : Bool :=
  n.stazzaNetta > 100 && match a with
    | .trasportoMerci | .trasportoPasseggeri | .assistenzaAltoMare => true
    | .rimorchio q => q > 50
    | .altra => false

/-- @fonte tu_imposte_redditi 290 4
Connected activities (identified by the art. 297 decree) are included if
their revenues «non superino il 50 per cento delle entrate totali di ciascuna
nave»; land transport before/after the sea leg only if sold together with
it; container land transport always excluded. -/
def attivitaConnessaInclusa (entrateConnesse entrateTotaliNave : Euro) (identificataDalDecreto
    trasportoTerrestre vendutoInsieme trasportoTerrestreContainer : Bool) : Bool :=
  identificataDalDecreto && 2 * entrateConnesse ≤ entrateTotaliNave
    && (!trasportoTerrestre || vendutoInsieme) && !trasportoTerrestreContainer

/-- @fonte tu_imposte_redditi 290 5
Maximum aid «non eccede l'azzeramento delle imposte, delle tasse e dei
contributi di sicurezza sociale dei marittimi e dell'imposta sul reddito
delle societa' per le attivita' di trasporto marittimo». -/
def aiutoEntroMassimale (aiutoTotale imposteEContributiMarittimi iresTrasportoMarittimo : Euro) : Bool :=
  aiutoTotale ≤ imposteEContributiMarittimi + iresTrasportoMarittimo

/-- @fonte tu_imposte_redditi 290 6
Options communicated in the first return of the regime: «resta fermo quanto
stabilito dall'articolo 2, comma 1, del decreto-legge 2 marzo 2012, n. 16».
@parziale the content of DL 16/2012 art. 2 c. 1 is external and taken as a parameter -/
def opzioneValida290c6 (primoPeriodoValenza : Bool) (validaSecondoDl16_2012 validaOrdinaria : Bool) : Bool :=
  if primoPeriodoValenza then validaSecondoDl16_2012 else validaOrdinaria

/-- @fonte tu_imposte_redditi 290 7
The option «non e' efficace» for ro-ro and ro-ro pax ferries in the
international register on traffic between national ports that do not embark
exclusively Italian or EU personnel. -/
def opzioneEfficaceNave (n : Nave) : Bool :=
  !(n.roRo && n.registroInternazionale && n.cabotaggioNazionale && !n.soloPersonaleItalianoOUe)

/-- @fonte tu_imposte_redditi 290 8
«Resta fermo il calcolo del reddito imponibile dell'armatore in riferimento
alle navi che non incorrono nel divieto di cui al comma 7»: the ships still
eligible keep the forfait. Returns the ships to which art. 291 applies. -/
def naviForfait (navi : List Nave) : List Nave := navi.filter opzioneEfficaceNave

/-! ## Art. 291 — Flat income -/

/-- @fonte tu_imposte_redditi 291 1
Daily income per ship by net-tonnage bands, in 1/10000 of a euro: a)
0–1,000 t: 0.0090 €/t; b) 1,001–10,000: 0.0070; c) 10,001–25,000: 0.0040;
d) over 25,000: 0.0020. Applied band by band («scaglioni»). -/
def redditoGiornalieroDecimillesimi (t : Nat) : Int :=
  let a := min t 1000
  let b := min (t - 1000) 9000
  let c := min (t - 10000) 15000
  let d := t - 25000
  90 * a + 70 * b + 40 * c + 20 * d

/-- @fonte tu_imposte_redditi 291 2
Days count also idle days for maintenance, repair, modernization,
conversion, temporary lay-up or bareboat charter.
@fonte tu_imposte_redditi 291 3
«non e' ammessa alcuna deduzione». Annual flat income in euro cents for a
ship (no deductions). -/
def redditoForfettarioNave (stazza : Nat) (giorniOperativi giorniManutenzioneDisarmoOScafoNudo : Nat) : Euro :=
  redditoGiornalieroDecimillesimi stazza * (giorniOperativi + giorniManutenzioneDisarmoOScafoNudo) / 100

theorem tonnage_1000t : redditoGiornalieroDecimillesimi 1000 = 90000 := by decide
theorem tonnage_30000t : redditoGiornalieroDecimillesimi 30000 = 90000 + 630000 + 600000 + 100000 := by decide

/-! ## Art. 292 — Limits -/

/-- @fonte tu_imposte_redditi 292 1
The option cannot be exercised and lapses if «oltre la meta' delle navi
complessivamente utilizzate viene locato … a scafo nudo per un periodo …
superiore, per ciascuna unita', al 50 per cento dei giorni di effettiva
navigazione». Input: per ship, (bareboat days, sailing days). -/
def decadenzaScafoNudo (navi : List (Nat × Nat)) : Bool :=
  2 * (navi.filter fun (s, n) => 2 * s > n).length > navi.length

/-- @fonte tu_imposte_redditi 292 2
Income for the bareboat days «e' determinato in modo analitico sulla base
dei canoni realizzati e dei costi specifici», common costs per the art. 295
ratio. -/
def redditoScafoNudo (canoni costiSpecifici costiComuni ricaviNonForfait ricaviTotali : Euro) : Euro :=
  canoni - costiSpecifici - (if ricaviTotali = 0 then 0 else costiComuni * ricaviNonForfait / ricaviTotali)

/-- @fonte tu_imposte_redditi 292 3
The option lapses on failure to meet the cadet-training obligation, except
(c. 6) when the missed annual payment is below 10 % of the amount due and not
above 10,000 euro.
@fonte tu_imposte_redditi 292 6
«Il comma 3 non si applica nel caso in cui l'omesso versamento … e' inferiore
al 10 per cento di quanto dovuto e, in ogni caso, non superiore all'importo
di euro 10.000.» -/
def decadenzaCadetti (obbligoFormazioneViolato : Bool) (omesso dovuto : Euro) : Bool :=
  obbligoFormazioneViolato && !(10 * omesso < dovuto && omesso ≤ 1000000)

/-- @fonte tu_imposte_redditi 292 6
«Sull'importo dell'omesso versamento si applica la sanzione del 50 per
cento.» -/
def sanzioneOmessoCadetti (omesso : Euro) : Euro := pct omesso 50 100

/-- @fonte tu_imposte_redditi 292 4
The flat amount «non comprende i ricavi e qualsiasi altro componente
positivo non derivante in via esclusiva dall'esercizio delle navi». -/
def componenteNelForfait (derivaEsclusivamenteDalleNavi : Bool) : Bool := derivaEsclusivamenteDalleNavi

/-- @fonte tu_imposte_redditi 292 5
After a lapse, a new option «non puo' avvenire prima del decorso del
decennio originariamente previsto e, comunque, non prima del quinto periodo
d'imposta successivo a quello in cui e' venuta meno». Earliest year. -/
def primoAnnoNuovaOpzione (annoInizioDecennio annoDecadenza : Nat) : Nat :=
  max (annoInizioDecennio + 10) (annoDecadenza + 5)

/-- @fonte tu_imposte_redditi 292 7
Spontaneous regularization of the missed annual payment, if not yet
detected and no audit started, within one year of the deadline of art. 2 c.
2 DM 17.12.2008: sanction 20 % of the unpaid amount, paid together with the
amount and legal-rate interest accrued daily. Returns the total due, or none
if regularization is not available. -/
def regolarizzazioneCadetti (omesso tassoLegalePermille : Int) (giorniRitardo : Nat)
    (violazioneConstatataOAccessi : Bool) : Option Euro :=
  if violazioneConstatataOAccessi || giorniRitardo > 365 then none
  else some (omesso + pct omesso 20 100 + omesso * tassoLegalePermille * giorniRitardo / (1000 * 365))

/-- @fonte tu_imposte_redditi 292 9
cc. 6–8 «si applicano ai versamenti dovuti a decorrere dal 23 luglio 2016». -/
def regimeCadettiApplicabile (scadenza : Data) : Bool := Data.le ⟨2016, 7, 23⟩ scadenza

/-! ## Art. 293 — Bareboat tax credit -/

/-- @fonte tu_imposte_redditi 293 1
Credit «pari all'imposta calcolata sul reddito determinato in via
forfetaria … con riferimento ai giorni in cui la nave e' stata locata a scafo
nudo». `aliquota` in percent. -/
def creditoScafoNudo (stazza giorniScafoNudo : Nat) (aliquotaPct : Int) : Euro :=
  pct (redditoForfettarioNave stazza 0 giorniScafoNudo) aliquotaPct 100

/-! ## Art. 294 — Gains on ships -/

/-- @fonte tu_imposte_redditi 294 1
Gains on ships acquired under the regime are covered by the flat income.
For a ship already owned before the option, add the lower of the latent gain
(normal value − unamortized cost at the end of the year before the option)
and the gain realized under art. 95 (with pre-option tax values), but not
less than the latent gain minus the flat incomes of that ship, «fino a
concorrenza della stessa plusvalenza latente».
@fonte tu_imposte_redditi 294 2
If the art. 145 c. 66 L. 388/2000 relief applied in the year before entry,
only 20 % of that amount is added. -/
def plusvalenzaDaAggiungere (giaPossedutaPrimaOpzione agevolazione145c66 : Bool)
    (latente realizzataArt95 redditiForfaitNave : Euro) : Euro :=
  if !giaPossedutaPrimaOpzione then 0
  else
    let base := max (min latente realizzataArt95) (max 0 (latente - redditiForfaitNave))
    if agevolazione145c66 then pct base 20 100 else base

/-- @fonte tu_imposte_redditi 294 3
For ships sold as a going concern, c. 1 requires «che tali navi
rappresentino l'80 per cento del valore dell'azienda al lordo dei debiti
finanziari». -/
def cessioneAziendaNaviAmmessa (valoreNavi valoreAziendaLordo : Euro) : Bool :=
  100 * valoreNavi ≥ 80 * valoreAziendaLordo

/-! ## Art. 295 — Separate accounts -/

/-- @fonte tu_imposte_redditi 295 1
Income from other business activities is outside the forfait and is
determined under parte I, titolo II, capo II, sezione I.
@fonte tu_imposte_redditi 295 4
Common costs «sono deducibili per la parte corrispondente al rapporto tra
l'ammontare complessivo dei ricavi … non ricompresi … e l'ammontare
complessivo di tutti i ricavi». -/
def costiComuniDeducibili (costiComuni ricaviNonForfait ricaviTotali : Euro) : Euro :=
  if ricaviTotali = 0 then 0 else costiComuni * ricaviNonForfait / ricaviTotali

/-- @fonte tu_imposte_redditi 295 2
Costs count for the ordinary income only «se e nella misura in cui si
riferiscano ad attivita' o beni da cui derivano ricavi … diversi»; separate
accounts are kept.
@fonte tu_imposte_redditi 295 3
Separate accounts are also required to check the 50 % ceiling of art. 290
c. 4. -/
def obbligoContabilitaSeparata (altreAttivita attivitaConnesseArt290c4 : Bool) : Bool :=
  altreAttivita || attivitaConnesseArt290c4

/-! ## Art. 296 — Further effects -/

/-- @fonte tu_imposte_redditi 296 1
Tonnage companies cannot opt for the national or worldwide consolidation
(sezioni III and IV) «ne' in qualita' di controllanti, ne' in qualita' di
controllati». -/
def consolidatoAmmesso (opzioneTonnage : Bool) : Bool := !opzioneTonnage

/-- @fonte tu_imposte_redditi 296 2
Transactions between tonnage companies and other enterprises, even
resident, are valued at market value (art. 9). -/
def valoreTransazione296 (tonnageCoinvolta : Bool) (corrispettivo valoreMercato : Euro) : Euro :=
  if tonnageCoinvolta then valoreMercato else corrispettivo

/-- @fonte tu_imposte_redditi 297 2
«Per tutto quanto non disciplinato nel presente capo si applicano le
disposizioni di cui alla parte I, titolo II, capo II, sezione I.» -/
def regolaResiduale297 (disciplinatoDalCapo : Bool) (regolaCapo regolaOrdinaria : α) : α :=
  if disciplinatoDalCapo then regolaCapo else regolaOrdinaria

/-! ## Artt. 298–299 — Surcharge on pornographic material -/

/-- Revenues of a business or professional for the surcharge. -/
structure RicaviAddizionale where
  /-- production, distribution, sale, performance of pornographic material
  (as defined by DPCM) or incitement to violence -/
  ricaviPorno : Euro
  /-- art. 299: TV programmes of the same content -/
  ricaviTv : Euro
  /-- art. 299: TV broadcasts soliciting popular credulity through paid numbers -/
  ricaviCredulita : Euro
  ricaviTotali : Euro

/-- @fonte tu_imposte_redditi 299 1
From the period in progress at 29.11.2008 the surcharge also applies to
income from TV programmes of the same content and to TV broadcasts
soliciting popular credulity through pay-per-call numbers. Revenues
subject to the surcharge. -/
def ricaviSoggetti (r : RicaviAddizionale) (periodoDal2008 : Bool) : Euro :=
  r.ricaviPorno + (if periodoDal2008 then r.ricaviTv + r.ricaviCredulita else 0)

/-- @fonte tu_imposte_redditi 298 1
«addizionale … nella misura del 25 per cento», on the share of net total
income proportional to the revenues from that material over total
revenues; non-deductible; mixed costs split by the same revenue ratio (input
`redditoNetto` is already computed so).
@parziale the definition of «materiale pornografico» depends on a DPCM; procedural rules follow the income taxes -/
def addizionale298 (redditoNetto : Euro) (r : RicaviAddizionale) (periodoDal2008 : Bool) : Euro :=
  if r.ricaviTotali ≤ 0 then 0
  else pct (max 0 redditoNetto * ricaviSoggetti r periodoDal2008 / r.ricaviTotali) 25 100

theorem addizionale_meta : addizionale298 10000 ⟨500, 0, 0, 1000⟩ false = 1250 := by decide

end LeanLeggi.Codice.ImposteRedditi.ParteD
