import LeanLeggi.Codice.Iva.TabellaA_Parte4
import LeanLeggi.Codice.Iva.Art078_085
import LeanLeggi.Codice.Iva.Art169_171
/-!
# TU IVA (D.Lgs. 10/2026): the annexed tables applied to the articles

The articles take the tables as inputs: art. 34 a `Tabella` code, art. 35 a
`BeneOrdinario`, art. 58 a `BeneArt58`, art. 133 a `tabellaA : Bool`, artt. 10,
142, 143, 148 the membership of tables C and D as a fact. This file computes
those inputs from the encoded tables (`TabellaA_Parte1`–`4`, `TabelleBCD`).
-/
namespace LeanLeggi.Codice.Iva.Allegati
open LeanLeggi.Codice

/-- An entry of tabella A with a rate (parts II, III, IV). -/
inductive VoceTabellaA
  | parteII (v : VoceParteII)
  | parteIII (v : VoceParteIII)
  | parteIV (v : VoceParteIV)
  deriving DecidableEq, Repr

/-- Rate of a tabella A entry, `none` if the facts fall outside it. -/
def aliquotaTabellaA : VoceTabellaA → Option Int
  | .parteII v => aliquotaParteII v
  | .parteIII v => aliquotaParteIII v
  | .parteIV v => aliquotaParteIV v

/-! ## Art. 34 — rates -/

/-- The art. 34 code (`Iva.Tabella`) of a good or service, from its table A
entry (`none`: not listed) and whether it is a tabella B good. -/
def tabellaDi (v : Option VoceTabellaA) (beneTabellaB : Option BeneTabellaB := none) : Tabella :=
  match beneTabellaB.map inTabellaB with
  | some true => .b
  | _ =>
    match v with
    | some (.parteII x) => if (aliquotaParteII x).isSome then .aParteII else .nessuna
    | some (.parteIII x) => if (aliquotaParteIII x).isSome then .aParteIII else .nessuna
    | some (.parteIV x) => if (aliquotaParteIV x).isSome then .aParteIV else .nessuna
    | none => .nessuna

/-- Art. 35 c. 1 e) for a tabella B good. -/
def beneOrdinarioTabellaB (b : BeneTabellaB) : Option BeneOrdinario :=
  if inTabellaB b then some .e_tabellaB else none

/-- The IVA rate of an operation (art. 34 cc. 1–2 with art. 35 c. 1): the
art. 35 c. 1 goods (tabella B included) at the ordinary rate, otherwise the
rate of the table A entry, otherwise 22 %. -/
def aliquotaIva (v : Option VoceTabellaA) (beneTabellaB : Option BeneTabellaB := none)
    (ordinarioArt35 : Option BeneOrdinario := none) : Int :=
  let art35 := match ordinarioArt35 with
    | some b => some b
    | none => beneTabellaB.bind beneOrdinarioTabellaB
  aliquotaEffettiva (tabellaDi v beneTabellaB) art35

/-- Art. 34 c. 3: works contracts and leases take the rate of the goods. -/
def aliquotaServizioSuBeniVoce (beniProdotti : Option VoceTabellaA) : Int :=
  aliquotaServizioSuBeni (tabellaDi beniProdotti)

/-- Art. 34 c. 4: intra-EU acquisitions take the rate of the goods. -/
def aliquotaAcquistoIntraVoce (beni : Option VoceTabellaA) (beneTabellaB : Option BeneTabellaB := none) : Int :=
  aliquotaAcquistoIntra (tabellaDi beni beneTabellaB)

theorem aliquotaIva_tabellaA_coerente (v : VoceTabellaA) :
    aliquotaIva (some v) = (aliquotaTabellaA v).getD aliquotaOrdinaria := by
  cases v with
  | parteII x =>
    simp only [aliquotaIva, aliquotaEffettiva, tabellaDi, aliquotaTabellaA, Option.map, Option.bind]
    cases h : aliquotaParteII x <;> simp [aliquota] <;> (cases x <;> simp_all [aliquotaParteII] <;> (try split at h) <;> simp_all)
  | parteIII x =>
    simp only [aliquotaIva, aliquotaEffettiva, tabellaDi, aliquotaTabellaA, Option.map, Option.bind]
    cases h : aliquotaParteIII x <;> simp [aliquota] <;> (cases x <;> simp_all [aliquotaParteIII] <;> (try split at h) <;> simp_all)
  | parteIV x =>
    simp only [aliquotaIva, aliquotaEffettiva, tabellaDi, aliquotaTabellaA, Option.map, Option.bind]
    cases h : aliquotaParteIV x <;> simp [aliquota] <;> (cases x <;> simp_all [aliquotaParteIV] <;> (try split at h) <;> simp_all)

theorem aliquotaIva_esempi :
    aliquotaIva (some (.parteII .n12_margarina)) = 4 ∧
    aliquotaIva (some (.parteIII .n5_tartufiFreschiRefrigerati)) = 5 ∧
    aliquotaIva (some (.parteIV .n99_pannolini)) = 10 ∧
    aliquotaIva (some (.parteIV (.n89_legnaArdere true))) = 22 ∧
    aliquotaIva none (some (.d_motociclo true 500)) = 22 ∧
    aliquotaIva none = 22 := by decide

/-- Art. 35 c. 1 d): dog and cat food sold retail is at 22 % «anche se nella
tabella A, parte II, numero 18)». -/
theorem cani_gatti_ordinaria :
    aliquotaIva (some (.parteII (.n18_mangimi .sempliceVegetale))) none (some .d_alimentiCaniGatti) = 22 ∧
    aliquotaIva (some (.parteII (.n18_mangimi .sempliceVegetale))) = 4 := by decide

/-! ## Art. 35 cc. 3–4, art. 36 -/

/-- Art. 35 c. 3 applied to tabella A, parte II, n. 33): 4 % only under the
decree's conditions, otherwise ordinary. -/
def aliquotaSussidiTecnici (condizioniDMRispettate : Bool) : Int :=
  if condizioniDMRispettate then (aliquotaParteII .n33_sussidiTecniciInformatici).getD aliquotaOrdinaria
  else aliquotaOrdinaria

theorem sussidiTecnici_art35c3 (c : Bool) : aliquotaSussidiTecnici c = aliquotaTabAII33 c := by
  cases c <;> rfl

/-- Art. 35 c. 4 applied to tabella A, parte IV, n. 121): the tax on the
significant goods of a recovery work, if the work is in the entry (10 % up to
the value of the work net of those goods, 22 % on the excess); outside the
entry, 22 % on the whole. -/
def impostaBeniSignificativiIV121 (l : LetteraArt3DPR380) (prevalenteAbitativoPrivato : Bool)
    (valorePrestazione valoreBeniSignificativi : Euro) : Euro :=
  if (aliquotaParteIV (.n121_recuperoPatrimonioEdilizio l prevalenteAbitativoPrivato)).isSome then
    impostaBeniSignificativi valorePrestazione valoreBeniSignificativi
  else imposta valoreBeniSignificativi aliquotaOrdinaria

theorem beniSignificativi_IV121 :
    impostaBeniSignificativiIV121 .b true 1000000 600000 = 84000 ∧
    impostaBeniSignificativiIV121 .e true 1000000 600000 = 132000 := by decide

/-- Art. 36 c. 1 with tabella A, parte IV, n. 107): the annual 480 m³ limit is
per supply contract, whatever the number of dwellings. Returns (m³ at 10 %,
m³ at the ordinary rate). -/
def metanoPerContratto (consumoAnnuoMc unitaImmobiliari : Nat) : Nat × Nat :=
  let agevolati := mcAgevolatiPerContratto consumoAnnuoMc unitaImmobiliari
  (agevolati, consumoAnnuoMc - agevolati)

theorem metano_art36_coerente (c u : Nat) : metanoPerContratto c u = ripartizioneMetano c := rfl

/-! ## Art. 37 — exemptions named by tabella A, parte IV, nn. 101) and 112) -/

/-- @fonte tu_iva tab.A IV.101
@collega tu_iva 37 1 u
@collega tu_iva 37 1 t
«prestazioni di ricovero e cura, comprese le prestazioni di maggiore comfort
alberghiero, diverse da quelle esenti ai sensi dell'articolo 37, comma 1,
lettere t) e u)»: the exemption computed by `esenteU` (provider of the stay)
and `esenteT` (health service by a supervised profession, if the stay is billed
as one). -/
def aliquotaRicoveroIV101C (e : ErogatoreU) (prestazioneT : Option PrestazioneSanitaria) : Option Int :=
  aliquotaParteIV (.n101_alloggioRicovero
    (.ricoveroCura (esenteU e true false || (prestazioneT.map esenteT).getD false)))

theorem aliquotaRicoveroIV101C_eq (e : ErogatoreU) (p : Option PrestazioneSanitaria) :
    aliquotaRicoveroIV101C e p = aliquotaParteIV (.n101_alloggioRicovero
      (.ricoveroCura (esenteU e true false || (p.map esenteT).getD false))) := rfl

/-- @fonte tu_iva tab.A IV.101
@collega tu_iva 37 1 u
«prestazioni di alloggio rese agli accompagnatori delle persone ricoverate dai
soggetti di cui all'articolo 37, comma 1, lettera u), e da case di cura non
convenzionate»: the provider is a u) subject (one whose stays `esenteU`
exempts) or a non-contracted clinic. -/
def aliquotaAccompagnatoriIV101C (e : ErogatoreU) : Option Int :=
  aliquotaParteIV (.n101_alloggioRicovero
    (.alloggioAccompagnatori (esenteU e true false || e == .clinicaOCasaDiCura false)))

theorem aliquotaAccompagnatoriIV101C_eq (e : ErogatoreU) :
    aliquotaAccompagnatoriIV101C e = aliquotaParteIV (.n101_alloggioRicovero
      (.alloggioAccompagnatori (esenteU e true false || e == .clinicaOCasaDiCura false))) := rfl

/-- @fonte tu_iva tab.A IV.112
@collega tu_iva 37 1 q
«prestazioni di trasporto di persone ... escluse ... quelle esenti a norma
dell'articolo 37, comma 1, lettera q)»: the taxi exemption computed by
`esenteQ`. -/
def aliquotaTrasportoIV112C (urbanoViaAcquaIII3 veicoloDaPiazza stessoComune : Bool) (distanzaKm : Nat) :
    Option Int :=
  aliquotaParteIV (.n112_trasportoPersone urbanoViaAcquaIII3 (esenteQ veicoloDaPiazza stessoComune distanzaKm))

theorem aliquotaTrasportoIV112C_eq (u v s : Bool) (d : Nat) :
    aliquotaTrasportoIV112C u v s d = aliquotaParteIV (.n112_trasportoPersone u (esenteQ v s d)) := rfl

theorem collegamenti_IV101_IV112 :
    aliquotaRicoveroIV101C (.clinicaOCasaDiCura true) none = none ∧
    aliquotaRicoveroIV101C (.clinicaOCasaDiCura false) none = some 10 ∧
    aliquotaAccompagnatoriIV101C (.clinicaOCasaDiCura false) = some 10 ∧
    aliquotaAccompagnatoriIV101C .altro = none ∧
    aliquotaTrasportoIV112C false true false 60 = some 10 ∧
    aliquotaTrasportoIV112C false true false 40 = none := by decide

/-! ## Art. 24 c. 5 — chargeability of pharmacists' supplies -/

/-- Art. 24 c. 5: supplies by pharmacists of the products of tabella A, parte
IV, n. 97) have deferred chargeability. -/
def esigibilitaDifferitaFarmacista (v : VoceParteIV) (cedenteFarmacista : Bool) : EsigibilitaDifferita :=
  if v == .n97_medicinali && cedenteFarmacista then .farmaci else .nessuna

/-! ## Art. 58 c. 1 b), c) — deduction on tabella B goods and vehicles -/

/-- Art. 58 c. 1: a tabella B good is in letter b); road vehicles other than
those of tabella B, d) are in letter c). `veicoloStradale`: the good is a road
motor vehicle within the c) limits. -/
def beneArt58 (b : Option BeneTabellaB) (veicoloStradale : Bool) : BeneArt58 :=
  match b.map inTabellaB with
  | some true => .b_tabellaBDiporto
  | _ => if veicoloStradale then .c_veicolo else .altro

theorem moto_tabellaB_art58 :
    beneArt58 (some (.d_motociclo true 600)) true = .b_tabellaBDiporto ∧
    beneArt58 (some (.d_motociclo true 125)) true = .c_veicolo := ⟨rfl, rfl⟩

/-! ## Art. 10 c. 5 and art. 142 — tabella C -/

/-- Art. 10 c. 5: free tickets are excluded only for the shows and activities
of tabella C. -/
def omaggioNonImponibileTabC (a : AttivitaTabellaC) (e : EmittenteOmaggio) (entroContingenteDM : Bool)
    (omaggiSettore postiSettore : Nat) : Bool :=
  inTabellaC a && omaggioNonImponibile e entroContingenteDM omaggiSettore postiSettore

/-- Art. 142 c. 1: for tabella C services the operation is effected when the
event begins (subscriptions: at payment); `none` when the activity is not in
tabella C (general rules of art. 9). -/
def momentoSpettacoloTabC (a : AttivitaTabellaC) (inizio pagamento : ParteB.Data) (abbonamento : Bool) :
    Option ParteB.Data :=
  if inTabellaC a then some (ParteB.momentoSpettacolo inizio pagamento abbonamento) else none

/-- Art. 142 c. 4: prior notice for occasional tabella C activities. -/
def comunicazionePreventivaTabC (a : AttivitaTabellaC) (saltuarioOccasionale : Bool) : Bool :=
  inTabellaC a && ParteB.comunicazionePreventiva saltuarioOccasionale

/-- Art. 142 c. 5: the flat regime applies to travelling shows and to the other
tabella C activities. -/
def regimeForfettarioTabC (a : AttivitaTabellaC) (viaggiante : Bool)
    (volumePrecedente corrispettivi detraibile : Euro) (entL398 opzioneOrdinaria : Bool) : Euro × Euro :=
  if inTabellaC a then
    ParteB.regimeForfettarioSpettacoli viaggiante volumePrecedente corrispettivi detraibile entL398 opzioneOrdinaria
  else (corrispettivi, detraibile)

/-! ## Artt. 143 and 148 — margin scheme, tabella D -/

/-- Goods admitted to the margin scheme: used movables, or tabella D objects. -/
inductive BeneMargine
  | usato (suscettibileReimpiego : Bool)
  | tabellaD (o : OggettoTabellaD)
  deriving DecidableEq, Repr

def beneAmmessoMargine : BeneMargine → Bool
  | .usato r => r
  | .tabellaD o => inTabellaD o

/-- Art. 143 c. 1 restricted to its goods: the margin and tax, `none` for goods
outside used movables and tabella D. -/
def margineTabD (b : BeneMargine) (prezzoVendita prezzoAcquisto spese : Euro) (aliquota : Int) :
    Option (Euro × Euro) :=
  if beneAmmessoMargine b then some (ParteB.margine prezzoVendita prezzoAcquisto spese aliquota) else none

/-- Art. 148 c. 1 restricted to its goods: the auction margin. -/
def margineAstaTabD (b : BeneMargine)
    (aggiudicazione commissioneAcquirente speseAcquirente commissioneCommittente : Euro) : Option Euro :=
  if beneAmmessoMargine b then
    some (ParteB.margineAsta aggiudicazione commissioneAcquirente speseAcquirente commissioneCommittente)
  else none

/-- Tabella A, parte III, n. 8) with art. 143 c. 2: the 5 % rate applies to the
supply of a tabella D object not under the margin scheme; the importer or
dealer who received it at that reduced rate cannot opt for the scheme. -/
def opzioneMargineArteImportata (o : OggettoTabellaD) (importatoODaAutore acquistatoAliquotaRidotta : Bool) : Bool :=
  inTabellaD o && ParteB.opzioneArt143c2Ammessa importatoODaAutore acquistatoAliquotaRidotta

theorem margine_antiquariato :
    margineTabD (.tabellaD (.c_antiquariato 120)) 12200 0 0 22 = some (12200, 2200) ∧
    margineTabD (.tabellaD (.c_antiquariato 80)) 12200 0 0 22 = none := by decide

/-! ## Art. 133 — agricultural special regime, tabella A, parte I -/

/-- Art. 133 c. 1 with tabella A, parte I: a sale under the special regime,
the `tabellaA` flag computed from the product. -/
def cessioneAgricola (v : VoceParteI) (imponibile : Euro) (aliquotaPropria percentualeCompensazione : Int)
    (acquistoNonImponibileDaOrdinario versoCoopORegimeEsonero : Bool := false) : ParteB.CessioneAgricola :=
  { imponibile, tabellaA := inParteI v, aliquotaPropria, percentualeCompensazione,
    acquistoNonImponibileDaOrdinario, versoCoopORegimeEsonero }

theorem agricola_vino_forte :
    ParteB.regimeSpecialeAgricolo (cessioneAgricola (.n37_vini false 230) 100000 10 10) = (10000, 0) ∧
    ParteB.regimeSpecialeAgricolo (cessioneAgricola (.n37_vini false 130) 100000 10 10) = (10000, 10000) := by decide

/-! ## Art. 169 — interpretations of tabella A entries -/

/-- Art. 169 c. 1 qq) on tabella A, parte II, n. 29): the 4 % is the entry's rate. -/
theorem mensa_169qq : ParteB.aliquotaMensaAziendale true = aliquotaParteII .n29_menseAziendaliScolasticheIndigenti := rfl

/-- Art. 169 c. 1 vv) on tabella A, parte IV, n. 97): heading 3004 medical
devices are in the entry. -/
def voceDispositivoMedico (voceNC : Nat) : Option VoceParteIV :=
  if voceNC == 3004 then some .n97_medicinali else none

theorem dispositivi_169vv (n : Nat) :
    ParteB.aliquotaDispositiviMedici n = (voceDispositivoMedico n).bind aliquotaParteIV := by
  unfold ParteB.aliquotaDispositiviMedici voceDispositivoMedico
  split <;> rfl

/-- Art. 169 c. 1 ddd) on tabella A, parte III, n. 6): the transitional limit on
winter-sports and mountaineering courses. -/
def aliquotaCorsiSportivi (data decorrenzaL234 : ParteB.Data) (rientraArt3c4 impartitiDaIscrittiAlbi esente : Bool) :
    Option Int :=
  if ParteB.tabellaAIII6Applicabile data decorrenzaL234 rientraArt3c4 then
    aliquotaParteIII (.n6_corsiSportInvernaliAlpinismo impartitiDaIscrittiAlbi esente)
  else none

end LeanLeggi.Codice.Iva.Allegati
