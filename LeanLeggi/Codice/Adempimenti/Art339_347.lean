import LeanLeggi.Codice.Adempimenti.VocabolarioB
/-!
# TU adempimenti e accertamento, artt. 339–347
Suspensions and extensions of terms; remissione in bonis; accertamento con
adesione (general rules and effects).
-/
namespace LeanLeggi.Codice.Adempimenti.ParteB
open LeanLeggi.Codice

/-- `d` falls between 1 August and 4 September (inclusive). -/
def inSospensioneEstiva (d : Data) : Bool :=
  (d.mese == 8) || (d.mese == 9 && d.giorno ≤ 4)

/-! ## Artt. 339–340 -/

/-- @fonte tu_adempimenti 339 1
@fonte tu_adempimenti 340 1
Payment terms of artt. 292 cc. 2, 6 and 244, and terms to send documents
requested by the Agenzia or other bodies (except during accesses,
inspections, audits and VAT refund procedures), are suspended from 1 August
to 4 September. Returns the deadline given the unsuspended number of days.
The suspension (35 days) is applied once if the window is crossed. -/
def termineConSospensione (decorrenza : Data) (giorni : Nat) (esclusoArt340 : Bool := false) : Data :=
  let base := decorrenza.addGiorni giorni
  if esclusoArt340 then base
  else
    let inizioFinestra : Data := ⟨decorrenza.anno, 8, 1⟩
    let fineFinestra : Data := ⟨decorrenza.anno, 9, 4⟩
    if Data.le decorrenza fineFinestra && Data.le inizioFinestra base then
      -- days of the window not yet elapsed at decorrenza
      let start := if Data.lt decorrenza inizioFinestra then inizioFinestra else decorrenza.addGiorni 1
      base.addGiorni (Data.giorniTra start fineFinestra + 1)
    else base

theorem sospensione_esempio : termineConSospensione ⟨2026, 7, 15⟩ 60 = ⟨2026, 10, 18⟩ := by decide

/-! ## Art. 341 — Eventi eccezionali -/

/-- @fonte tu_adempimenti 341 1
@fonte tu_adempimenti 341 3
Suspension of payment terms for exceptional events also suspends, for the
same period, procedural and other deadlines and limitation/lapse terms in
favour of the tax bodies and collection agents; suspended payments are made
within the month after the suspension ends (save other rules); no payment
notices are served during the suspension. -/
def termineVersamentoSospeso (fineSospensione : Data) : Data :=
  let m := fineSospensione.addMesi 1
  ⟨m.anno, m.mese, Data.giorniMese m.anno m.mese⟩

def notificaCartellaAmmessa (inSospensione : Bool) : Bool := !inSospensione

/-- @fonte tu_adempimenti 341 2
Limitation and lapse terms of offices in (or concerning debtors domiciled
in) affected municipalities, expiring by 31 Dec of the suspension year(s),
are extended to 31 Dec of the second year after the end of the suspension. -/
def proroga341 (scadenza : Data) (annoUltimoSospensione : Int) (interessato : Bool) : Data :=
  if interessato && scadenza.anno ≤ annoUltimoSospensione then Data.fineAnno (annoUltimoSospensione + 2)
  else scadenza

/-! ## Art. 342 — Vittime di estorsione e usura -/

/-- @fonte tu_adempimenti 342 1
For applicants for the l. 44/1999 benefit, tax deadlines falling within one
year of the harmful event are extended by three years. -/
def prorogaVittime (evento scadenza : Data) (richiestaElargizione : Bool) : Data :=
  if richiestaElargizione && Data.le evento scadenza && Data.le scadenza (evento.addAnni 1) then
    scadenza.addAnni 3 else scadenza

/-! ## Art. 343 — Festivi -/

/-- @fonte tu_adempimenti 343 1
Deadlines for MEF/Agenzie matters falling on Saturday or a holiday move to
the next working day. -/
def prorogaFestivi (scadenza : Data) (festivo : Data → Bool) : Data :=
  (List.range 10).foldl (fun d _ => if d.giornoSettimana == 5 || festivo d then d.addGiorni 1 else d) scadenza

set_option maxRecDepth 100000 in
theorem sabato_proroga : prorogaFestivi ⟨2026, 12, 12⟩ (fun d => d.giornoSettimana == 6) = ⟨2026, 12, 14⟩ := by decide

/-! ## Art. 344 — Remissione in bonis -/

/-- Facts for the remissione in bonis. -/
structure RemissioneInBonis where
  violazioneConstatataOAccessiNoti : Bool
  requisitiSostanziali : Bool                  -- a)
  adempimento : Data
  terminePrimaDichiarazioneUtile : Data        -- b)
  sanzioneMinimaVersataSenzaCompensazione : Bool  -- c)

/-- @fonte tu_adempimenti 344 1 a
@fonte tu_adempimenti 344 1 b
@fonte tu_adempimenti 344 1 c
A benefit or option subject to a prior communication not made in time is
not lost if the violation was not ascertained (nor audits known) and the
taxpayer a) meets the substantive requirements, b) complies by the deadline
of the first useful return, c) pays the minimum art. 36 c. 1 penalty
without set-off. -/
def remissioneInBonis (r : RemissioneInBonis) : Bool :=
  !r.violazioneConstatataOAccessiNoti && r.requisitiSostanziali &&
  Data.le r.adempimento r.terminePrimaDichiarazioneUtile && r.sanzioneMinimaVersataSenzaCompensazione

/-- @fonte tu_adempimenti 344 2 a
@fonte tu_adempimenti 344 2 b
@fonte tu_adempimenti 344 2 c
From financial year 2012, entities that missed the 5-per-mille deadlines may
still join if a) they meet substantive requirements, b) apply and complete
documents by 30 September (of the financial year of the share), c) pay the
minimum penalty without set-off. -/
def cinquePerMilleTardivo (esercizio : Int) (requisiti : Bool) (domanda : Data) (sanzioneVersata : Bool) : Bool :=
  esercizio ≥ 2012 && requisiti && Data.le domanda ⟨esercizio, 9, 30⟩ && sanzioneVersata

theorem cinquePerMille_fuori_anno : cinquePerMilleTardivo 2026 true ⟨2027, 9, 1⟩ true = false := by decide

/-! ## Art. 345 — Adesione: ambito -/

/-- Taxes covered by adesione. -/
inductive TributoAdesione
  | redditi | iva | recuperoCompensazioni          -- c. 1
  | successioni | registro | ipotecaria | catastale  -- c. 2
  | altro
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 345 1
@fonte tu_adempimenti 345 2
Income tax, VAT and recovery of unduly offset credits can be settled by
adesione; succession, registration, mortgage and cadastral taxes even with
the adhesion of only one of the obligated persons. -/
def adesioneAmmessa : TributoAdesione → Bool
  | .altro => false
  | _ => true

def adesioneAncheUnSoloObbligato : TributoAdesione → Bool
  | .successioni | .registro | .ipotecaria | .catastale => true
  | _ => false

/-- @fonte tu_adempimenti 345 3
The draft act for the prior hearing (art. 6-bis c. 3 Statuto) invites to
observations and, alternatively, to apply for adesione; the invitation is in
any case in notices and recovery acts not subject to the hearing. -/
def invitoAdesioneNecessario (schemaContraddittorio avvisoSenzaContraddittorio : Bool) : Bool :=
  schemaContraddittorio || avvisoSenzaContraddittorio

/-! ## Art. 346 — Effetti redditi/IVA -/

/-- @fonte tu_adempimenti 346 1
Income-tax settlement also covers VAT on the higher positive components, at
the average rate: (tax on taxable operations − tax on depreciable assets −
flat deductible tax) / (turnover + non-taxable operations and those without
return duty). VAT-only items may also be settled. -/
def ivaDaAdesione (maggioriComponenti impostaImponibili impostaBeniAmmortizzabili detraibileForfettaria
    volumeAffari operazioniNonSoggette : Euro) : Euro :=
  let den := volumeAffari + operazioniNonSoggette
  if den = 0 then 0 else
  maggioriComponenti * (impostaImponibili - impostaBeniAmmortizzabili - detraibileForfettaria) / den

theorem iva_media : ivaDaAdesione 1000 220 0 0 1000 0 = 220 := by decide

/-- @fonte tu_adempimenti 346 2
The synthetic determination of net total income may also be settled. -/
def sinteticoDefinibile : Bool := true

/-- @fonte tu_adempimenti 346 3
@fonte tu_adempimenti 347 4
A settled assessment cannot be appealed, nor supplemented or modified by the
office; it has no non-tax effect except for social contributions based on
income tax. -/
structure EffettiAdesione where
  impugnabile : Bool
  modificabileUfficio : Bool
  rilevanzaExtratributaria : Bool

def effettiAdesione (contributiPrevidenziali : Bool) : EffettiAdesione :=
  { impugnabile := false, modificabileUfficio := false, rilevanzaExtratributaria := contributiPrevidenziali }

/-- Facts on later assessment after adesione (c. 4). -/
structure UlterioreAzione where
  nuoviElementi : Bool
  maggiorReddito : Euro
  redditoDefinito : Euro
  definizioneParziale : Bool          -- b)
  redditiPartecipazione : Bool        -- c)
  azioneVersoSocieta : Bool           -- d)

/-- @fonte tu_adempimenti 346 4 a
@fonte tu_adempimenti 346 4 b
@fonte tu_adempimenti 346 4 c
@fonte tu_adempimenti 346 4 d
Further assessment within the art. 293 terms remains possible: a) on new
elements showing higher income above 50% of the settled income and not
below 77,468.53 euro; b) for partial assessments; c) for participation
income (art. 5 entities, spousal businesses); d) against those entities. -/
def ulterioreAzioneAmmessa (u : UlterioreAzione) : Bool :=
  (u.nuoviElementi && 2 * u.maggiorReddito > u.redditoDefinito && u.maggiorReddito ≥ 7746853) ||
  u.definizioneParziale || u.redditiPartecipazione || u.azioneVersoSocieta

/-- @fonte tu_adempimenti 346 5
@fonte tu_adempimenti 346 6
Penalties after settlement follow art. 69-viciessepties TU sanzioni; no
penalties or interest on social contributions of c. 3; the article applies
to withholding agents as far as compatible. Returns (penalty, interest) on
contributions. -/
def sanzioniInteressiContributi (_contributi : Euro) : Euro × Euro := (0, 0)

/-! ## Art. 347 — Altre imposte indirette -/

/-- @fonte tu_adempimenti 347 1
@fonte tu_adempimenti 347 2
Settlement covers all c. 2 taxes on the goods in each act, binds the office
on the value for those taxes; no partial adhesion on single goods of the
same act; independent provisions in one act are settled as separate acts.
Returns whether an adhesion on a subset of goods is admissible. -/
def adesioneIndirettaAmmessa (beniAtto beniAdesione : List String) (disposizioniAutonome : Bool) : Bool :=
  disposizioniAutonome || beniAtto.all (beniAdesione.contains ·)

/-- @fonte tu_adempimenti 347 3
Penalties after settlement: art. 69-viciesocties TU sanzioni (wired in
`Collegamenti.AdempimentiSanzioni`). -/
def regolaSanzioniAdesioneIndiretta : String := "art. 69-viciesocties TU sanzioni"

end LeanLeggi.Codice.Adempimenti.ParteB
