import LeanLeggi.Codice.ImposteRedditi.Art361_370
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), artt. 371–377
Temporary building-bonus rules (sismabonus, ecobonus, recupero edilizio),
transitional rules, authentic interpretation, repeals, application date.

@nonnormativo tu_imposte_redditi 372 6 renvoi to the definitions of D.Lgs. 192/2005 and delegation to a ministerial decree
@nonnormativo tu_imposte_redditi 372 16 administrative: ENEA monitoring and reporting
@nonnormativo tu_imposte_redditi 372 17 delegation to ministerial decrees on technical requirements and ENEA portal adjustments
@nonnormativo tu_imposte_redditi 376 1 pure repeal list
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteD
open LeanLeggi.Codice

/-! ## Art. 371 — Sismabonus -/

/-- Seismic zone (OPCM 3274/2003). -/
inductive ZonaSismica | z1 | z2 | z3 | z4
  deriving DecidableEq, Repr

/-- Facts on a seismic intervention. -/
structure InterventoSismico where
  /-- art. 17 c. 1 i) works, authorization started after 6.6.2013 or title issued -/
  ammissibile : Bool
  zona : ZonaSismica
  abitazioneOAttivitaProduttiva : Bool
  /-- risk classes reduced (0, 1, 2 or more) -/
  classiRidotte : Nat
  condominio : Bool
  dataSpesa : Data
  /-- main home, owner or holder of a real right (cc. 8) -/
  abitazionePrincipaleTitolare : Bool

/-- @fonte tu_imposte_redditi 371 1
2017–2024, zones 1–2: 50 % on up to 96,000 euro per unit per year (with
continued works, earlier years' expenses count toward the cap).
@fonte tu_imposte_redditi 371 2
Also zone 3 from 2017 to 2024.
@fonte tu_imposte_redditi 371 3
One class less: 70 %; two classes: 80 %.
@fonte tu_imposte_redditi 371 4
Condominium common parts: 75 % / 85 %, cap 96,000 × units.
@fonte tu_imposte_redditi 371 8
2025–2026: 36 % (50 % main home of the owner); 2027: 30 % (36 %), fixed for
all interventions. Rate in percent, or none. -/
def aliquotaSismabonus (i : InterventoSismico) : Option Nat :=
  let y := i.dataSpesa.anno
  if !(i.ammissibile && i.abitazioneOAttivitaProduttiva && i.zona != .z4) then none
  else if 2017 ≤ y && y ≤ 2024 then
    some (match i.classiRidotte, i.condominio with
      | 0, _ => 50
      | 1, false => 70
      | 1, true => 75
      | _, false => 80
      | _, true => 85)
  else if y == 2025 || y == 2026 then some (if i.abitazionePrincipaleTitolare then 50 else 36)
  else if y == 2027 then some (if i.abitazionePrincipaleTitolare then 36 else 30)
  else none

/-- @fonte tu_imposte_redditi 371 1
Cap 96,000 euro per unit per year, counting expenses of earlier years
already relieved when works merely continue; condominium cap × units
(c. 4). -/
def speseAmmesseSismabonus (spese speseAnniPrecedentiStessiLavori : Euro) (unita : Nat) : Euro :=
  max 0 (min spese (9600000 * (max 1 unita) - speseAnniPrecedentiStessiLavori))

/-- @fonte tu_imposte_redditi 371 1
Five equal annual shares from the year of expense;
@fonte tu_imposte_redditi 371 9
ten equal shares for expenses from the period in progress at 29.5.2024 (also
for artt. 119 and 119-ter DL 34/2020). Number of shares. -/
def quoteSismabonus (dataSpesa : Data) : Nat := if dataSpesa.anno ≥ 2024 then 10 else 5

/-- @fonte tu_imposte_redditi 371 5
From 1.1.2017 the expenses for seismic classification and verification are
deductible within the interventions of cc. 2–4. -/
def spesaClassificazioneAmmessa (dataSpesa : Data) : Bool := Data.le ⟨2017, 1, 1⟩ dataSpesa

/-- @fonte tu_imposte_redditi 371 6
@fonte tu_imposte_redditi 372 14
Also IACP and equivalent in-house entities existing at 31.12.2013 (on public
housing they own or manage) and undivided housing cooperatives (on units
assigned to members). -/
def beneficiarioSocialeAmmesso (iacpOInHouseAl2013 edilizioResidenzialePubblico cooperativaIndivisa assegnatoSoci : Bool) : Bool :=
  (iacpOInHouseAl2013 && edilizioResidenzialePubblico) || (cooperativaIndivisa && assegnatoSoci)

/-- @fonte tu_imposte_redditi 371 7
Demolition and reconstruction in zones 1–3 (OPCM 3519/2006) by building
companies selling within 30 months of completion: the buyer gets 75 % /
85 % of the price in the deed, max 96,000 euro per unit. -/
def detrazioneAcquirente (classiRidotte : Nat) (prezzo : Euro) (mesiDallaFineLavori : Nat) (zona : ZonaSismica) : Euro :=
  if zona == .z4 || mesiDallaFineLavori > 30 || classiRidotte == 0 then 0
  else pct (min prezzo 9600000) (if classiRidotte == 1 then 75 else 85) 100

/-! ## Art. 372 — Ecobonus -/

/-- Historic 2007 interventions, cc. 1–4. -/
inductive Intervento2007
  | riqualificazioneGlobale   -- c. 1: −20 % primary energy, max 100,000
  | involucro                 -- c. 2: max 60,000, U-values of L. 296/2006 tab. 3
  | solareTermico             -- c. 3: max 60,000
  | caldaiaCondensazione      -- c. 4: max 30,000
  | scaldacquaPompaCalore     -- c. 4 second period: max 30,000, ten shares
  deriving DecidableEq, Repr

/-- Maximum deduction (cents) and number of shares. -/
def regime2007 : Intervento2007 → Euro × Nat
  | .riqualificazioneGlobale => (10000000, 3)
  | .involucro => (6000000, 3)
  | .solareTermico => (6000000, 3)
  | .caldaiaCondensazione => (3000000, 3)
  | .scaldacquaPompaCalore => (3000000, 10)

/-- @fonte tu_imposte_redditi 372 1
@fonte tu_imposte_redditi 372 2
@fonte tu_imposte_redditi 372 3
@fonte tu_imposte_redditi 372 4
Expenses by 31.12.2007: 55 % of the cost borne, up to the maximum deduction
(100,000 / 60,000 / 60,000 / 30,000), in three equal shares (ten for heat
pump water heaters); requirements (−20 % primary energy, U-values) as
inputs.
@fonte tu_imposte_redditi 372 5
Granted with the modalities of art. 1 L. 449/1997 and DM 41/1998, if a) the
technician's sworn statement and b) the energy certificate or qualification
attestation are obtained (their cost is deductible). Returns (deduction,
shares). -/
def detrazione2007 (i : Intervento2007) (spesa : Euro) (dataSpesa : Data) (requisitiTecnici asseverazione certificazione : Bool) : Euro × Nat :=
  let (tetto, n) := regime2007 i
  if Data.le dataSpesa ⟨2007, 12, 31⟩ && requisitiTecnici && asseverazione && certificazione then
    (min (pct spesa 55 100) tetto, n)
  else (0, n)

/-- Ecobonus interventions from 2013 (cc. 7–12, 18–19). -/
inductive InterventoEco
  | generico                                    -- c. 7
  | condominioParti                             -- c. 8 a)
  | schermatureSolari                           -- c. 8 b), c. 9 (50 % from 2018)
  | microcogeneratore (pesPct : Nat)            -- c. 8 c)
  | finestre                                    -- c. 9: 50 %
  | caldaiaCondensazione (classeA evoluta : Bool) -- c. 9
  | ibridoOGeneratoreAria                       -- c. 9: 65 %
  | biomassa                                    -- c. 10: 50 %
  | condominioInvolucro25                       -- c. 11: 70 %
  | condominioQualitaMedia                      -- c. 11: 75 %
  | domotica                                    -- c. 19
  | caldaiaUnicaFossile                         -- excluded from 2025 (c. 18)
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 372 7
65 % (art. 1 c. 48 L. 220/2010) for expenses 6.6.2013–31.12.2024.
@fonte tu_imposte_redditi 372 8
65 % for condominium works (2013–2024), solar shading (2015–2024, max
60,000), micro-CHP replacing plants with PES ≥ 20 % (2020–2024, max
100,000).
@fonte tu_imposte_redditi 372 9
50 % from 2018 for windows, shading and class A condensing boilers; boilers
below class A excluded; 65 % for class A + advanced thermoregulation,
hybrid systems, condensing air heaters.
@fonte tu_imposte_redditi 372 10
50 % for biomass heating 2021–2024, max 30,000.
@fonte tu_imposte_redditi 372 11
Condominiums: 70 % if the envelope works affect > 25 % of the gross
dispersing surface; 75 % if they reach medium quality (DM 26.6.2015); cap
40,000 × units.
@fonte tu_imposte_redditi 372 18
2025–2026: 36 % (50 % main home of the owner), 2027: 30 % (36 %), fixed;
single fossil-fuel boilers excluded.
@fonte tu_imposte_redditi 372 19
Also remote-control devices that a) show consumption, b) show operating
state and set temperature, c) allow remote on/off and weekly programming.
Returns (rate %, maximum deduction if any), or none if not eligible. -/
def aliquotaEcobonus (i : InterventoEco) (dataSpesa : Data) (abitazionePrincipaleTitolare
    domoticaRequisitiABC : Bool) : Option (Nat × Option Euro) :=
  let y := dataSpesa.anno
  if y ≥ 2025 then
    if y > 2027 || i == .caldaiaUnicaFossile || (i == .domotica && !domoticaRequisitiABC) then none
    else some (if y ≤ 2026 then (if abitazionePrincipaleTitolare then 50 else 36)
               else (if abitazionePrincipaleTitolare then 36 else 30), none)
  else if !Data.le ⟨2013, 6, 6⟩ dataSpesa then none
  else match i with
    | .generico | .condominioParti => some (65, none)
    | .schermatureSolari => if y < 2015 then none else some (if y ≥ 2018 then 50 else 65, some 6000000)
    | .microcogeneratore pes => if y ≥ 2020 && pes ≥ 20 then some (65, some 10000000) else none
    | .finestre => some (if y ≥ 2018 then 50 else 65, none)
    | .caldaiaCondensazione classeA evoluta =>
        if y < 2018 then some (65, none)
        else if !classeA then none
        else some (if evoluta then 65 else 50, none)
    | .ibridoOGeneratoreAria => some (65, none)
    | .biomassa => if y ≥ 2021 then some (50, some 3000000) else none
    | .condominioInvolucro25 => if y ≥ 2017 then some (70, none) else none
    | .condominioQualitaMedia => if y ≥ 2017 then some (75, none) else none
    | .domotica => if domoticaRequisitiABC then some (65, none) else none
    | .caldaiaUnicaFossile => none  -- not a category before 2025: use `caldaiaCondensazione`

/-- @fonte tu_imposte_redditi 372 11
Condominium cap: 40,000 euro × number of units. -/
def tettoCondominioEco (unita : Nat) : Euro := 4000000 * unita

/-- @fonte tu_imposte_redditi 372 12
Common parts in zones 1–3 for joint seismic and energy works: instead of c.
11 and art. 371 c. 4, 80 % (one class) or 85 % (two classes), in ten
shares, cap 136,000 × units. -/
def detrazioneSismaEco (spese : Euro) (unita classiRidotte : Nat) (zona : ZonaSismica) : Euro :=
  if zona == .z4 || classiRidotte == 0 then 0
  else pct (min spese (13600000 * unita)) (if classiRidotte == 1 then 80 else 85) 100

/-- @fonte tu_imposte_redditi 372 13
Conditions of c. 11 are certified by professionals (APE per DM 26.6.2015);
ENEA checks; a false certificate «comporta la decadenza dal beneficio».
@parziale the ENEA spending authorization (2017–2021) is not a tax rule -/
def beneficioC11Spettante (attestazioneVeritiera : Bool) : Bool := attestazioneVeritiera

/-- @fonte tu_imposte_redditi 372 15
The cc. 7–18 deduction is split into ten equal annual shares (art. 1 c. 24
L. 244/2007 applies). -/
def quotaAnnuaEcobonus (detrazione : Euro) : Euro := detrazione / 10

/-! ## Art. 373 — Recupero edilizio 2025–2027 -/

/-- @fonte tu_imposte_redditi 373 1
Art. 17 c. 1 works, expenses 2025–2027 (excluding single fossil-fuel
boilers): 36 % (2025–2026) and 30 % (2027) on up to 96,000 euro per unit;
50 % / 36 % for the owner's main home. -/
def detrazioneRecupero (spesa : Euro) (anno : Nat) (abitazionePrincipaleTitolare caldaiaFossile : Bool) : Euro :=
  if caldaiaFossile || anno < 2025 || anno > 2027 then 0
  else
    let r := if anno ≤ 2026 then (if abitazionePrincipaleTitolare then 50 else 36)
             else (if abitazionePrincipaleTitolare then 36 else 30)
    pct (min spesa 9600000) r 100

theorem recupero_2026 : detrazioneRecupero 10000000 2026 true false = 4800000 := by decide

/-! ## Art. 374 — Transitional provisions -/

/-- @fonte tu_imposte_redditi 374 1
For holdings already owned at the start of the first period of the 2003
reform, the art. 96 c. 1 b) requirement holds if they were classified as
financial fixed assets in the accounts of the second period before; for
those acquired in the period before entry into force, if so classified in
that period's accounts. -/
def requisitoImmobilizzazioneTransitorio (acquisitaNelPeriodoPrecedente classificataSecondoPeriodoPrecedente
    classificataPeriodoPrecedente : Bool) : Bool :=
  if acquisitaNelPeriodoPrecedente then classificataPeriodoPrecedente else classificataSecondoPeriodoPrecedente

/-- @fonte tu_imposte_redditi 374 2
Art. 105 c. 5 (carry-forward) also applies to interest not deducted at the
end of 2018 under the old art. 96. -/
def interessiRiportabili (riportoNuovo nonDedottiAl2018 : Euro) : Euro := riportoNuovo + nonDedottiAl2018

/-- @fonte tu_imposte_redditi 374 3
For EBITDA (art. 105 c. 4): a) items booked up to 2018 already in the old
EBITDA and gaining tax relevance later are ignored; b) later opposite-sign
corrections of such items are taken at book value. -/
def componenteRolTransitorio (rilevatoFinoAl2018NelVecchioRol rilevanzaFiscaleSuccessiva : Bool)
    (valoreFiscale valoreContabile : Euro) (rettificaDiVociAnte2018 : Bool) : Euro :=
  if rilevatoFinoAl2018NelVecchioRol && rilevanzaFiscaleSuccessiva then 0
  else if rettificaDiVociAnte2018 then valoreContabile else valoreFiscale

/-- @fonte tu_imposte_redditi 374 4
From 2019, interest on loans agreed before 17.6.2016 (not later changed in
term or amount) is deductible up to the sum of a) 30 % of the unused EBITDA
from 2010 to 2018 under the old art. 96 and b) the art. 105 amount.
@fonte tu_imposte_redditi 374 5
The taxpayer chooses which of a) and b) to use first. Returns (deducted,
remaining a)). -/
def deduzioneInteressiGrandfathering (interessi rolResiduoA deducibileArt105 : Euro) (prioritaA : Bool) : Euro × Euro :=
  let capA := max 0 rolResiduoA
  if prioritaA then
    let uA := min interessi capA
    (uA + min (interessi - uA) deducibileArt105, capA - uA)
  else
    let uB := min interessi deducibileArt105
    let uA := min (interessi - uB) capA
    (uB + uA, capA - uA)

/-- @fonte tu_imposte_redditi 374 6
Art. 56 c. 1 second period also has effect for periods before 2024 if the
filed returns comply with it; final assessments stay. -/
def art56c1Retroattivo (dichiarazioneConforme accertamentoDefinitivo : Bool) : Bool :=
  dichiarazioneConforme && !accertamentoDefinitivo

/-- @fonte tu_imposte_redditi 374 7
Art. 9 D.Lgs. 192/2024 and artt. 276, 277 cc. 1–2 apply from the period after
2023, when a) artt. 7-bis c. 3 and 13 D.Lgs. 38/2005 (divergences from the
art. 13 option taxed in five equal shares), b) art. 15 cc. 1–12-bis DL
185/2008 (cc. 10–12 not for operations from 1.1.2024), c) art. 13-bis cc.
5–8 DL 244/2016 (old rules for existing derivatives until extinguished),
d) art. 1 c. 48 L. 244/2007 cease. Share of the a) divergences taxed in
year `y` (first year `y0` = period after 2023). -/
def quotaDivergenzeD38 (divergenze : Euro) (y0 y : Nat) : Euro :=
  if y0 ≤ y && y < y0 + 5 then divergenze / 5 else 0

/-- The provisions that cease under c. 7 a)–d). -/
inductive DisposizioneCessata374
  /-- a) artt. 7-bis c. 3 and 13 D.Lgs. 38/2005 -/
  | dlgs38_2005
  /-- b) art. 15 cc. 1–12-bis DL 185/2008, other than cc. 10–12 -/
  | dl185_2008
  /-- b) art. 15 cc. 10–12 DL 185/2008 -/
  | dl185_2008_c10a12
  /-- c) art. 13-bis cc. 5–8 DL 244/2016 -/
  | dl244_2016
  /-- d) art. 1 c. 48 L. 244/2007 -/
  | l244_2007
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 374 7
Whether a provision listed in c. 7 a)–d) still applies: none applies from
the period after the one in progress at 31.12.2023 (`periodoDopo2023`),
except that the c) valuation of derivatives under the old art. 13-bis c. 5
third period continues until they are extinguished; b) cc. 10–12 apply in
no case to operations from 1.1.2024, even within earlier periods. -/
def disposizioneCessataApplicabile (d : DisposizioneCessata374) (periodoDopo2023 : Bool)
    (dataOperazione : Data) (derivatoValutatoArt13bisC5Esistente : Bool) : Bool :=
  match d with
  | .dl185_2008_c10a12 => !periodoDopo2023 && Data.lt dataOperazione ⟨2024, 1, 1⟩
  | .dl244_2016 => !periodoDopo2023 || derivatoValutatoArt13bisC5Esistente
  | _ => !periodoDopo2023

/-- @fonte tu_imposte_redditi 374 8
For art. 97 c. 3 b) proceeds collected by the end of 2023, the pre-D.Lgs.
192/2024 rules apply.
@fonte tu_imposte_redditi 374 9
Same for works and services of artt. 101 c. 6 and 102 c. 4 still in progress
at the end of 2023. -/
def regolePrevigenti (fattoEntroFine2023 : Bool) : Bool := fattoEntroFine2023

/-- @fonte tu_imposte_redditi 374 10
The foreign-currency valuation of credits and debts in the 2023 accounts
under old art. 110 c. 3 TUIR enters the taxable income of the following
period. -/
def periodoValutazioneCambi2023 : Nat := 2024

/-- @fonte tu_imposte_redditi 374 11
Artt. 277 c. 3 and 176 c. 4 apply to operations from 1.1.2024; earlier
2023 operations keep the old art. 176 c. 2-ter option. -/
def nuovaDisciplinaRiallineamento (dataOperazione : Data) : Bool := Data.le ⟨2024, 1, 1⟩ dataOperazione

/-- @fonte tu_imposte_redditi 374 12
The substitute tax paid for realignment at the start of the period after
2023 under DM 30.7.2009 art. 1 cc. 2 and 4 reduces the art. 277 tax if that
option is exercised in the next return; otherwise refund or offset (art. 3
TU versamenti). Returns (art. 277 tax due, refundable). -/
def scomputoSostitutivaRiallineamento (sostitutivaVersata dovutaArt277 : Euro) (opzioneArt277 : Bool) : Euro × Euro :=
  if opzioneArt277 then (max 0 (dovutaArt277 - sostitutivaVersata), max 0 (sostitutivaVersata - dovutaArt277))
  else (dovutaArt277, sostitutivaVersata)

/-! ## Art. 375 — Authentic interpretation -/

/-- @fonte tu_imposte_redditi 375 1 a
Illegal proceeds (art. 6 c. 4) not fitting a category of art. 6 c. 1 are
redditi diversi. -/
def categoriaProventoIllecito (categoriaPropria : Option Categoria) : Categoria :=
  categoriaPropria.getD .diversi

/-- @fonte tu_imposte_redditi 375 1 b
Gifts to populations hit by calamities (also abroad) through the subjects of
DPCM 20.6.2000 are deductible charges under art. 14 c. 4. -/
def erogazioneCalamitaDetraibile (tramiteSoggettiDpcm2000 : Bool) : Bool := tramiteSoggettiDpcm2000

/-- @fonte tu_imposte_redditi 375 1 c
Art. 53 c. 2 f) also covers works and services granted under national,
interconfederal or territorial collective agreements. -/
def welfareContrattuale (daRegolamentoOContratto : Bool) : Bool := daRegolamentoOContratto

/-- @fonte tu_imposte_redditi 375 1 d
Art. 53 c. 8 («trasfertisti») applies only when 1) no workplace in the
contract, 2) continuous mobility, 3) fixed allowance regardless of actual
trips.
@fonte tu_imposte_redditi 375 1 e
Otherwise the travel-allowance rules of art. 53 c. 7 apply. -/
inductive RegimeTrasferta | trasfertistiArt53c8 | trasferteArt53c7
  deriving DecidableEq, Repr

def regimeTrasferta (senzaSede mobilitaContinua indennitaFissa : Bool) : RegimeTrasferta :=
  if senzaSede && mobilitaContinua && indennitaFissa then .trasfertistiArt53c8 else .trasferteArt53c7

/-- @fonte tu_imposte_redditi 375 1 f
Pay of staff of DPR 18/1967 art. 152 and D.Lgs. 64/2017 artt. 31–33 is
income at 50 %; social contributions from 1.4.2018 on the whole pay.
Returns (taxable income, contribution base). -/
def retribuzioneEstero (retribuzione : Euro) (dataContributi : Data) : Euro × Euro :=
  (retribuzione / 2, if Data.le ⟨2018, 4, 1⟩ dataContributi then retribuzione else retribuzione / 2)

/-- @fonte tu_imposte_redditi 375 1 g
Income requirements for any benefit also count the income of art. 3 c. 3 f). -/
def redditoPerRequisiti (reddito redditiArt3c3f : Euro) : Euro := reddito + redditiArt3c3f

/-- @fonte tu_imposte_redditi 375 1 h
Art. 53 c. 11 also covers continuous work abroad for more than 183 days in
12 months, returning home weekly. -/
def retribuzioniConvenzionali (giorniEsteroIn12Mesi : Nat) (continuativoEdEsclusivo : Bool) : Bool :=
  continuativoEdEsclusivo && giorniEsteroIn12Mesi > 183

/-- @fonte tu_imposte_redditi 375 1 i
For sales of property and businesses, a higher price «non e' presumibile
soltanto sulla base del valore» declared or assessed for registration
taxes. -/
def maggiorCorrispettivoPresumibile (_valoreRegistroSuperiore altriElementiProbatori : Bool) : Bool :=
  altriElementiProbatori

/-- @fonte tu_imposte_redditi 375 1 l
Granting usufruct or other real rights on property: reddito diverso under
art. 76 c. 1 p) if the grantor keeps a real right; capital gain under b),
c) if he strips himself of every right. -/
inductive QualificaUsufrutto | redditoDiversoP | plusvalenzaBC
  deriving DecidableEq, Repr

def qualificaCostituzioneDiritto (disponenteMantieneDiritto : Bool) : QualificaUsufrutto :=
  if disponenteMantieneDiritto then .redditoDiversoP else .plusvalenzaBC

/-- @fonte tu_imposte_redditi 375 1 l-bis
Art. 93 c. 3: a transfer of the majority of votes also occurs when shares of
a company controlling (art. 2359 c. 1 n. 1 and c. 2 c.c.) the loss company
are transferred. -/
def trasferimentoMaggioranzaPerdite (diretto controllanteTrasferita : Bool) : Bool := diretto || controllanteTrasferita

/-- @fonte tu_imposte_redditi 375 1 m
Public incentive funds set up by State or regional law, even if managed by
third parties, fall within art. 97 c. 1 (State and public bodies). -/
def fondoPubblicoArt97 (istituitoPerLegge : Bool) : Bool := istituitoPerLegge

/-- @fonte tu_imposte_redditi 375 1 n
Sums paid to execute ECHR judgments, friendly settlements or unilateral
declarations with a tax-exemption clause are untaxed, and not taxable
indemnities under art. 97 c. 3 a). -/
def sommeCedu (clausolaEsenzione : Bool) (importo : Euro) : Euro := if clausolaEsenzione then 0 else importo

/-- @fonte tu_imposte_redditi 375 1 o
Debt reductions in liquidation-type composition procedures are not
sopravvenienze attive under art. 97 c. 7 first period; those in
continuity-type procedures (concordato minore in continuità, omologated
restructuring agreements, attested plans published, restructuring plans)
fall under its second period; no refund for taxes paid under other
readings. -/
inductive ProceduraCrisi | liquidatoria | continuita | altra
  deriving DecidableEq, Repr

def periodoArt97c7 : ProceduraCrisi → Option Nat
  | .liquidatoria => some 1
  | .continuita => some 2
  | .altra => none

/-- @fonte tu_imposte_redditi 375 1 p
Interest on loans to buy the property of art. 99 c. 1 is not among the
non-deductible costs of art. 99 c. 2. -/
def interessiImmobiliPatrimonioIndeducibili (interessiAcquisto : Bool) : Bool := !interessiAcquisto

/-- @fonte tu_imposte_redditi 375 1 q
Write-downs of small credits or credits against debtors in insolvency
(or restructuring), not deducted when deductible, are deductible in the
year the credit is derecognized. -/
def esercizioDeduzioneSvalutazione (annoCancellazione : Nat) (giaDedotta : Bool) : Option Nat :=
  if giaDedotta then none else some annoCancellazione

/-- @fonte tu_imposte_redditi 375 1 r
Art. 177 c. 4: c. 3 applies if 1) the thresholds are met by the holdings of
the contributed company directly in non-financial entities or indirectly
through controlled holding companies, and 2) the net equity of the
holdings above the thresholds (looking through the chain) prevails in the
total. -/
def conferimentoArt177c3 (soglieRispettate patrimoniSopraSogliaPrevalenti : Bool) : Bool :=
  soglieRispettate && patrimoniSopraSogliaPrevalenti

/-- @fonte tu_imposte_redditi 375 1 s
Art. 185 c. 1 admits both treaty-covered foreign taxes and other foreign
income taxes; when the nature is uncertain a ruling may be requested. -/
def impostaEsteraAccreditabile (coperteConvenzione altreImposteSulReddito : Bool) : Bool :=
  coperteConvenzione || altreImposteSulReddito

/-- @fonte tu_imposte_redditi 375 1 t
Art. 185 c. 10 also covers tax credits on income of art. 53 c. 11. -/
def creditoEsteroArt185c10 (redditoArt53c11 altrimenti : Bool) : Bool := redditoArt53c11 || altrimenti

/-- @fonte tu_imposte_redditi 375 1 u
The repeal of the relief for university post-graduate research grants (art.
1-bis c. 4 DL 45/2025) applies only to grants conferred from 7.6.2025;
earlier grants keep the relief for their whole duration. -/
def borsaRicercaAgevolata (conferimento : Data) : Bool := Data.lt conferimento ⟨2025, 6, 7⟩

/-- @fonte tu_imposte_redditi 375 1 v
In art. 286 cc. 3 and 7 «gli investimenti qualificati» read as «gli impegni
vincolanti a realizzare … investimenti qualificati»: the VC test of
`redditoEsente286` is run on binding commitments. -/
def redditoEsente286Interpretato (y : Nat) (daPartecipazioneQualificata : Bool) (impegniVcEsPrec impegniPanieraEsPrec : Euro) : Bool :=
  redditoEsente286 y daPartecipazioneQualificata impegniVcEsPrec impegniPanieraEsPrec

/-! ## Artt. 376–377 -/

/-- @fonte tu_imposte_redditi 376 2
References to provisions repealed by c. 1 are to the corresponding
provisions of this code, unless otherwise provided or repealed by
incompatibility. -/
def rinvioDisposizioneAbrogata (abrogataDalC1 diversamentePrevisto incompatibilita : Bool) (vecchia nuova : α) : α :=
  if abrogataDalC1 && !diversamentePrevisto && !incompatibilita then nuova else vecchia

/-- @fonte tu_imposte_redditi 377 1
«Le disposizioni del presente testo unico si applicano a decorrere dal 1°
gennaio 2027.» -/
def testoUnicoApplicabile (d : Data) : Bool := Data.le ⟨2027, 1, 1⟩ d

end LeanLeggi.Codice.ImposteRedditi.ParteD
