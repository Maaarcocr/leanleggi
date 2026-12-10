import LeanLeggi.Codice.Iva.CollegamentiA
/-!
# TU IVA (D.Lgs. 10/2026): links for articles 86–171

The files for artt. 86–171 (namespace `ParteB`) were written without
importing artt. 1–85, so every reference back (art. 8 c. 4 «mezzi di trasporto
nuovi», art. 34 rates, art. 62 «volume d'affari», art. 64 debtor, art. 72
invoices, art. 27 base, …) is a parameter there. This file computes those
parameters from the encodings of artt. 1–85 (and links inside 86–171).
Each wired definition carries the `@fonte` of the declaration it wires and a
line `@collega <act> <art> <comma>`.

Inventory: `data/collegamenti/iva.tsv`.
-/
namespace LeanLeggi.Codice.Iva.Collegamenti
open LeanLeggi.Codice LeanLeggi.Codice.Iva

/-! ## Artt. 86–88 — registers -/

/-- @fonte tu_iva 86 1
@collega tu_iva 72 4 b
The invoices «di cui all'articolo 72, comma 4, lettera b)» are those issued
under the triangular regime of art. 72 c. 4 b). -/
def terminiRegistrazioneFatturaC (effettuazione emissione : ParteB.Data) (t : TempoFattura) :
    ParteB.Data × ParteB.Mese :=
  ParteB.terminiRegistrazioneFattura effettuazione emissione (t == .b_triangolare)

theorem terminiRegistrazioneFatturaC_es :
    terminiRegistrazioneFatturaC ⟨2027, 3, 20⟩ ⟨2027, 4, 30⟩ .b_triangolare = (⟨2027, 5, 15⟩, ⟨2027, 4⟩) ∧
    terminiRegistrazioneFatturaC ⟨2027, 3, 20⟩ ⟨2027, 3, 25⟩ .immediata = (⟨2027, 4, 15⟩, ⟨2027, 3⟩) := by decide

/-- @fonte tu_iva 86 2
@fonte tu_iva 86 3
@collega tu_iva 64 2
@collega tu_iva 72 6
@collega tu_iva 72 7
The counterparty facts of the entry: «nelle ipotesi di cui all'articolo 64,
comma 2» from the art. 64 c. 2 debtor rule, and the «operazioni di cui
all'articolo 72, commi 6 e 7» from the notes those commi require. -/
def controparteEmessaC (cedenteNonResidente : Bool) (c : FattiCommittente) (s : FattiStabilimento)
    (impresaSocietaEnte : Bool) (c6 : Option OperazioneC6) (debitoreAltroStatoUE fuoriUE finanziariaEsclusa : Bool) :
    ParteB.ControparteEmessa :=
  { autofatturaArt64c2 := debitoreNonResidenteC cedenteNonResidente c s == .cessionario,
    impresaSocietaEnte,
    operazioneArt72c6o7 := ((c6.bind annotazioneC6).isSome ||
      (annotazioneC7 debitoreAltroStatoUE fuoriUE finanziariaEsclusa).isSome) }

/-- @fonte tu_iva 86 4
@collega tu_iva 24 5
«Nell'ipotesi di cui all'articolo 24, comma 5»: any deferred chargeability of
that comma.
@parziale modalities and deadlines are set by ministerial decree -/
def registraAncheDestinatarioC (e : EsigibilitaDifferita) : Bool :=
  ParteB.registraAncheDestinatario (e != .nessuna)

/-- @fonte tu_iva 87 1
@collega tu_iva 81 1
The «soggetti di cui all'articolo 81» are those with an art. 81 c. 1 activity
(or one extended by the c. 2 decree). -/
def puoAnnotareCorrispettiviC (a : Option AttivitaMinuto) : Bool :=
  ParteB.puoAnnotareCorrispettivi a.isSome

/-- @fonte tu_iva 88 3
@collega tu_iva 72 6
@collega tu_iva 72 7
Purchase entries for operations «di cui all'articolo 72, commi 6 e 7». -/
def annotazioneAcquistoCompletaArt72C (c6 : Option OperazioneC6) (debitoreAltroStatoUE fuoriUE fin : Bool)
    (a : ParteB.AnnotazioneAcquisto) : Bool :=
  ParteB.annotazioneAcquistoCompletaArt72
    ((c6.bind annotazioneC6).isSome || (annotazioneC7 debitoreAltroStatoUE fuoriUE fin).isSome) a

/-! ## Artt. 92–93 — variations, receipt books -/

/-- @fonte tu_iva 92 10
@collega tu_iva 64 2
@collega tu_iva 66 1
@collega tu_iva 139 7
Customers «debitori dell'imposta ai sensi degli articoli 64 o 66 ovvero 139». -/
def variazioneCessionarioDebitoreC (d64o66 : Debitore) (rottame : Option ParteB.BeneRottame)
    (cessionarioSoggetto presuppostiC2 : Bool) : Bool :=
  ParteB.variazioneCessionarioDebitore
    (d64o66 == .cessionario ||
      (rottame.map fun b => ParteB.debitoreRottami b cessionarioSoggetto == .cessionarioCommittente).getD false)
    presuppostiC2

/-- @fonte tu_iva 93 1
@collega tu_iva 62 1
@collega tu_iva 62 2
The previous year's «volume d'affari» computed by art. 62. -/
def ammessoBollettarioC (opsAnnoPrecedente : List OperazioneVA) (aliquota : Int)
    (attivita : List ParteB.TipoAttivita) (annotazioneDistinta : Bool) (volumeServizi volumeAltre : Euro) : Bool :=
  ParteB.ammessoBollettario (volumeAffariC opsAnnoPrecedente aliquota) attivita annotazioneDistinta
    volumeServizi volumeAltre

/-! ## Artt. 97–101 — intra-EU obligations -/

/-- The art. 97 regime of an intra-EU acquisition, from the art. 42 regime and
the art. 53 c. 5 a) introduction into an IVA warehouse. -/
def regimeAcquistoUEDi (r : Regime) (introduzioneDepositoIva : Bool) : ParteB.RegimeAcquistoUE :=
  if introduzioneDepositoIva then .senzaPagamento
  else match r with
    | .imponibile => .imponibile
    | .nonImponibile => .nonImponibile
    | .esente | .fuoriCampo => .esente

/-- @fonte tu_iva 97 1
@collega tu_iva 34 4
@collega tu_iva 42 1
@collega tu_iva 53 5 a
The integration tax at the art. 34 c. 4 rate of the goods, with the regime
from art. 42 (non-taxable/exempt acquisitions) and art. 53 c. 5 a). -/
def impostaIntegrazioneC (regimeInterno : Regime) (e : Option Esportazione) (o48 : Option OperazioneArt48)
    (introduzioneDepositoIva : Bool) (baseEuro : Euro) (voce : Option Allegati.VoceTabellaA)
    (beneTabellaB : Option Allegati.BeneTabellaB := none) : Option Euro :=
  ParteB.impostaIntegrazione (regimeAcquistoUEDi (regimeAcquistoIntraC regimeInterno e o48 none) introduzioneDepositoIva)
    baseEuro (Allegati.aliquotaAcquistoIntraVoce voce beneTabellaB)

theorem impostaIntegrazioneC_es :
    impostaIntegrazioneC .imponibile none none false 100000 (some (.parteIV .n99_pannolini)) = some 10000 ∧
    impostaIntegrazioneC .esente none none false 100000 none = none ∧
    impostaIntegrazioneC .imponibile none none true 100000 none = none := by decide

/-- @fonte tu_iva 98 2
@collega tu_iva 81 1
Art. 81 subjects record intra-EU purchases in the art. 87 register. -/
def registroAcquistoUEC (a : Option AttivitaMinuto) : ParteB.Registro :=
  ParteB.registroAcquistoUEArt81 a.isSome

/-- @fonte tu_iva 98 5
@collega tu_iva 8 4
«mezzi di trasporto nuovi, di cui all'articolo 8, comma 4». -/
def applicaArt98c1e4C (m : Option Mezzo) (soggettoPassivoItalianoParte : Bool) : Bool :=
  ParteB.applicaArt98c1e4 ((m.map mezzoNuovo).getD false) soggettoPassivoItalianoParte

/-- @fonte tu_iva 100 3
@collega tu_iva 8 5
@collega tu_iva 8 6 c
Excise goods (art. 8 c. 5) bought by the art. 8 c. 6 c) persons. -/
def ivaConAccisaC (p : Prodotto) (fe : FattiEsclusioneIntra) : Bool :=
  ParteB.ivaConAccisa (soggettoAccisa p) fe.soggettoSottosoglia

/-- @fonte tu_iva 101 5
@collega tu_iva 9 1
@collega tu_iva 40 1
Goods moved under the call-off regimes «di cui agli articoli 9 e 40». -/
def registroCallOffC (entrata : Option CallOff) (uscita : Option CallOffUscita) : Bool :=
  ParteB.registroCallOff ((entrata.map regimeCallOff).getD false || (uscita.map regimeCallOffUscita).getD false)

/-- @fonte tu_iva 101 6
@collega tu_iva 17 2
The «soggetti di cui all'articolo 17, comma 2, lettere b) e c)».
@parziale simplification measures are left to a provvedimento -/
def elenchiDovutiC (contribuente : Bool) (c : FattiCommittente) : List ParteB.TipoElenco :=
  ParteB.elenchiDovuti contribuente (c.enteArt3c4 || c.enteIdentificato)

/-! ## Art. 109 — every art. 34 rate can be netted out -/

/-- Art. 109 c. 2 lists the divisors 104, 105, 110, 122; art. 34 cc. 1–2 have
the rates 22, 4, 5, 10. Every art. 34 rate is accepted by the art. 109
encoding (the art. 133 compensation percentages are not art. 34 rates). -/
theorem scorporo_copre_art34 (t : Tabella) (c : Euro) : (ParteB.scorporo c (aliquota t)).isSome = true := by
  cases t <;> rfl

/-! ## Art. 112 — non-commercial entities -/

/-- @fonte tu_iva 112 1
@collega tu_iva 17 2
@collega tu_iva 64 2
Subjects of art. 17 c. 2 b), c) for purchases taxed by reverse charge under
art. 64 c. 2. -/
def seguonoArt98e100C (c : FattiCommittente) (attivitaNonCommerciale cedenteNonResidente : Bool)
    (s : FattiStabilimento) : Bool :=
  ParteB.seguonoArt98e100 (c.enteArt3c4 || c.enteIdentificato) attivitaNonCommerciale
    (debitoreNonResidenteC cedenteNonResidente c s == .cessionario)

/-! ## Artt. 121–129 — VAT group -/

/-- @fonte tu_iva 121 1
@collega tu_iva 122 1
@collega tu_iva 122 2
@collega tu_iva 122 3
@collega tu_iva 122 4
The links «di cui all'articolo 122» computed (financial, economic,
organisational, with the presumptions and rulings of cc. 5–7). -/
def puoPartecipareC (p : ParteB.Partecipante) (f : ParteB.FattiControllo) (anno : Int) (e : ParteB.FattiEconomici)
    (dirittoCapoIX fatto : Bool) (i1 i2 i3 : ParteB.Interpello) : Bool :=
  ParteB.puoPartecipare p (ParteB.vincoliCongiunti f anno e dirittoCapoIX fatto i1 i2 i3)

/-- @fonte tu_iva 129 1
@collega tu_iva 121 1
The option is ineffective for a subject without «i requisiti di cui
all'articolo 121»: computed by art. 121. -/
def opzioneEfficaceSoggettoC (p : ParteB.Partecipante) (f : ParteB.FattiControllo) (anno : Int)
    (e : ParteB.FattiEconomici) (dirittoCapoIX fatto : Bool) (i1 i2 i3 : ParteB.Interpello) : Bool :=
  ParteB.opzioneEfficaceSoggetto (puoPartecipareC p f anno e dirittoCapoIX fatto i1 i2 i3)

/-- @fonte tu_iva 124 4
@fonte tu_iva 124 5
@collega tu_iva 37 2
@collega tu_iva 57 1
«il regime disciplinato dall'articolo 37, comma 2»: the consortium exemption,
with the c. 5 percentages (consortium member before the group, the group
after) computed by art. 57 from each year's operations, and the art. 37 c. 2
cost condition («a condizione che i corrispettivi … non superino i costi»),
which the art. 124 encoding leaves out. -/
def regimeConsorziC (consorzioNonMembro committenteConsorziatoNelGruppo : Bool) (annoGruppo anno : Int)
    (opsConsorziato opsGruppo : Int → OperazioniAnno) (corrispettivi costi : Euro) : Bool :=
  consorzioNonMembro && committenteConsorziatoNelGruppo &&
    consorzioEsente [(ParteB.percentualiTriennio annoGruppo [anno - 3, anno - 2, anno - 1]
      (fun y => percentualeDetrazione (opsConsorziato y)) (fun y => percentualeDetrazione (opsGruppo y))).map Int.toNat]
      corrispettivi costi

/-- The wired regime agrees with the art. 124 encoding when the fees do not
exceed the costs, and is stricter otherwise. -/
theorem regimeConsorziC_vs_124 :
    let bassa : Int → OperazioniAnno := fun _ => ⟨5, 95, 0, 0⟩
    regimeConsorziC true true 2026 2028 bassa bassa 100 100 = true ∧
    ParteB.regimeConsorzi true true 2026 2028 (fun y => percentualeDetrazione (bassa y))
      (fun y => percentualeDetrazione (bassa y)) = true ∧
    regimeConsorziC true true 2026 2028 bassa bassa 101 100 = false := by decide

/-- @fonte tu_iva 124 11
@collega tu_iva 27 1
@collega tu_iva 27 3
@collega tu_iva 28 1
The base of operations between a group and its foreign seats, «in presenza
di un corrispettivo», per art. 27 cc. 1 and 3: the contractual consideration
with its charges (c. 1), replaced by the art. 28 normal value in the c. 3
cases. -/
def baseImponibileSediC (corrispettivo : Option Euro) (oneriSpese debitiAccollati integrazioniTerzi : Euro)
    (prezzoComparabile : Option Euro) (beni : Bool) (prezzoAcquisto : Option Euro) (costo spese : Euro)
    (gruppo : Bool) (opsCessionario opsCedente : Option OperazioniAnno) (esente : Bool) : Option Euro :=
  ParteB.baseImponibileSedi corrispettivo
    (baseConValoreNormaleC (baseImponibile (corrispettivo.getD 0) oneriSpese debitiAccollati integrazioniTerzi)
      prezzoComparabile beni prezzoAcquisto costo spese gruppo opsCessionario opsCedente esente false)

theorem baseImponibileSediC_es :
    baseImponibileSediC (some 10000) 500 0 0 none true none 0 0 false none none false = some 10500 ∧
    baseImponibileSediC none 500 0 0 none true none 0 0 false none none false = none := by decide

/-! ## Artt. 139–144 — special sectors -/

/-- @fonte tu_iva 67 6
@collega tu_iva 139 7
@collega tu_iva 139 8
Imports «di beni indicati nell'articolo 139, commi 7 e 8» (the reverse-charge
scrap and semi-finished goods) follow c. 5. -/
def importArt139ReverseChargeC (b : ParteB.BeneRottame) (soggettoPassivoItalia : Bool) : Bool :=
  importArt139ReverseCharge (ParteB.reverseChargeRottami b) soggettoPassivoItalia

/-- @fonte tu_iva 142 5
@collega tu_iva 62 1
The previous year's «volume d'affari» computed by art. 62. -/
def regimeForfettarioSpettacoliC (viaggiante : Bool) (opsAnnoPrecedente : List OperazioneVA) (aliquota : Int)
    (corrispettivi detraibile : Euro) (entL398 opzioneOrdinaria : Bool) : Euro × Euro :=
  ParteB.regimeForfettarioSpettacoli viaggiante (volumeAffariC opsAnnoPrecedente aliquota) corrispettivi detraibile
    entL398 opzioneOrdinaria

/-- @fonte tu_iva 143 1
@collega tu_iva 34 2
The margin tax at the art. 34 rate of the good (art. 143 c. 1 takes «l'imposta
… relativa» to the margin at the rate of the good). -/
def margineC (prezzoVendita prezzoAcquisto spese : Euro) (voce : Option Allegati.VoceTabellaA)
    (beneTabellaB : Option Allegati.BeneTabellaB := none) : Euro × Euro :=
  ParteB.margine prezzoVendita prezzoAcquisto spese (Allegati.aliquotaIva voce beneTabellaB)

/-- @fonte tu_iva 143 10
@collega tu_iva 8 4
A used means of transport: «non nuovo» under art. 8 c. 4. -/
def mezzoUsatoUEC (m : Mezzo) : Bool := ParteB.mezzoUsatoUE (!mezzoNuovo m)

/-- @fonte tu_iva 144 1
@collega tu_iva 45 1
@collega tu_iva 48 1
@collega tu_iva 52 1
The margin is non-taxable on supplies «ai sensi degli articoli 45 e 48 … 50,
51 e 52»: artt. 45, 48 and 52 computed, artt. 50–51 as flags. -/
def margineNonImponibileC (e : Option Esportazione) (o48 : Option OperazioneArt48)
    (b52 : Option (BeneficiarioArt52 × Euro × Bool × Bool)) (art50o51 : Bool) : Bool :=
  ParteB.margineNonImponibile ((e.map esportazioneNonImponibile).getD false ||
    (o48.map assimilataEsportazione).getD false ||
    (b52.map fun (b, i, a, ea) => nonImponibileArt52 b i a ea).getD false || art50o51)

/-! ## Artt. 154–161 -/

/-- @fonte tu_iva 154 1
@collega tu_iva 8 4
@collega tu_iva 34 2
Refund on a private intra-EU sale of a «mezzo di trasporto nuovo» (art. 8
c. 4), capped at the tax at the art. 34 rate of the vehicle. -/
def rimborsoMezzoNuovoC (m : Mezzo) (destinatarioAltroStato speditoInAltroStato : Bool)
    (impostaAcquisto prezzoCessione : Euro) (voce : Option Allegati.VoceTabellaA) : Euro :=
  if mezzoNuovo m then
    ParteB.rimborsoMezzoNuovo true destinatarioAltroStato speditoInAltroStato impostaAcquisto prezzoCessione
      (Allegati.aliquotaIva voce)
  else 0

theorem rimborsoMezzoNuovoC_es :
    rimborsoMezzoNuovoC { tipo := .veicolo, cilindrataCc := 1200, mesiDaImmatricolazione := 2 } true true
      500000 2000000 none = 440000 ∧
    rimborsoMezzoNuovoC { tipo := .veicolo, cilindrataCc := 1200, kmPercorsi := 7000, mesiDaImmatricolazione := 8 }
      true true 500000 2000000 none = 0 := by decide

/-- @fonte tu_iva 156 7
@collega tu_iva 34 1
@collega tu_iva 34 2
«aliquota ordinaria» of art. 34 c. 1; on the ordinary procedure, the reduced
rate of the goods' table entry. -/
def aliquotaImportazioneSpecialeC (voce : Option Allegati.VoceTabellaA) (proceduraOrdinaria : Bool) : Int :=
  let r := Allegati.aliquotaIva voce
  ParteB.aliquotaImportazioneSpeciale aliquotaOrdinaria (if r < aliquotaOrdinaria then some r else none)
    proceduraOrdinaria

theorem aliquotaImportazioneSpecialeC_es :
    aliquotaImportazioneSpecialeC (some (.parteIV .n99_pannolini)) false = 22 ∧
    aliquotaImportazioneSpecialeC (some (.parteIV .n99_pannolini)) true = 10 := by decide

/-- @fonte tu_iva 161 1
@collega tu_iva 73 3
«anche se di ammontare complessivo superiore al limite indicato nel
medesimo articolo 73, comma 1»: the limit computed by art. 73 (c. 3 decree). -/
def fatturaSemplificataFranchigiaC (inFranchigia : Bool) (importo : Euro) (limiteDecreto : Option Euro)
    (settoreSenzaLimite : Bool) : Bool :=
  match limiteSemplificata limiteDecreto settoreSenzaLimite with
  | some l => ParteB.fatturaSemplificataAmmessa inFranchigia importo l
  | none => true

/-! ## Art. 169 — authentic interpretations -/

/-- @fonte tu_iva 169 1 v
@collega tu_iva 37 1 q
The transport «esente ai sensi dell'articolo 37, comma 1, lettera q)». -/
def esenzioneTrasportoTerzoContraenteC (veicoloDaPiazza stessoComune : Bool) (distanzaKm : Nat)
    (contraenteDiverso : Bool) : Bool :=
  ParteB.esenzioneTrasportoTerzoContraente (esenteQ veicoloDaPiazza stessoComune distanzaKm) contraenteDiverso

/-! ## Art. 64 c. 8 against art. 171 -/

/-- Art. 64 c. 8 TU IVA: «Le disposizioni di cui al comma 6, lettere e), f),
g), h) e i), si applicano alle operazioni effettuate fino al 31 dicembre
2026.» Art. 171 c. 1: «Le disposizioni del presente testo unico si applicano a
decorrere dal 1° gennaio 2027.» Read together, the reverse charge of c. 6
e)–i) (mobile phones, consoles/tablets/laptops/chips, emission allowances,
other certificates, gas and power to resellers) never applies under the TU:
on every date from which the TU applies (yyyymmdd ≥ 20270101, the first day
of `ParteB.testoUnicoApplicabile`) the test is false, whatever the other
facts. -/
theorem art64c8_vs_art171 (data : Nat) (h : 20270101 ≤ data) (cessionarioItalia autorizzazioneUE : Bool) :
    reverseCharge .e_telefoniCellulari cessionarioItalia autorizzazioneUE data = false ∧
    reverseCharge .f_consoleTabletLaptopChip cessionarioItalia autorizzazioneUE data = false ∧
    reverseCharge .g_quoteEmissione cessionarioItalia autorizzazioneUE data = false ∧
    reverseCharge .h_altreUnitaCertificati cessionarioItalia autorizzazioneUE data = false ∧
    reverseCharge .i_gasEnergiaRivenditore cessionarioItalia autorizzazioneUE data = false := by
  have hd : ¬ data ≤ 20261231 := by omega
  simp [reverseCharge, termineC6eI, hd]

/-- The yyyymmdd bound used above is the first day of art. 171. -/
theorem art171_primo_giorno :
    ParteB.testoUnicoApplicabile ⟨2027, 1, 1⟩ = true ∧ ParteB.testoUnicoApplicabile ⟨2026, 12, 31⟩ = false := by
  decide

/-- @fonte tu_iva 169 1 i
@collega tu_iva 34 1
Mooring and movement of pleasure craft in ports: taxable from 1 January 1989
«con l'aliquota ordinaria», the rate of art. 34 c. 1. -/
def aliquotaDiportoC (effettuazione : ParteB.Data) : Option Int :=
  ParteB.aliquotaDiporto effettuazione aliquotaOrdinaria

theorem aliquotaDiportoC_eq (d : ParteB.Data) :
    aliquotaDiportoC d = ParteB.aliquotaDiporto d aliquotaOrdinaria := rfl

theorem aliquotaDiportoC_es :
    aliquotaDiportoC ⟨2027, 3, 1⟩ = some 22 ∧ aliquotaDiportoC ⟨1988, 12, 31⟩ = none := by decide

end LeanLeggi.Codice.Iva.Collegamenti
