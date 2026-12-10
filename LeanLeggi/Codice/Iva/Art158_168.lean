import LeanLeggi.Codice.Iva.Art152_157
/-!
# TU IVA (D.Lgs. 10/2026), artt. 158–168: franchigia transfrontaliera
(SME scheme, Dir. 2020/285) e istituzione dell'imposta
-/
namespace LeanLeggi.Codice.Iva.ParteB
open LeanLeggi.Codice

/-! ## Art. 158 — Definizioni -/

/-- A supply relevant for the cross-border franchise volumes. -/
structure OperazioneFranchigia where
  stato : String
  anno : Int
  importoNetto : Euro
  /-- sale of tangible or intangible capital goods -/
  beneInvestimento : Bool := false
  /-- exempt under art. 37 c. 1; letter, e.g. "a", "n" -/
  esenteArt37 : Option String := none
  accessoria : Bool := false
  deriving Repr

/-- @fonte tu_iva 158 3
Excluded from the volume: capital goods, and exempt operations of art. 37 c. 1
«escluse quelle di cui alle lettere a), b), c), d), h), i) e m), salvo che non
abbiano carattere accessorio», and the operations of letter n). Read (as in
art. 288 Dir. 2006/112): capital goods out; exempt operations of other letters
out; those of letters a)–d), h), i), m) count unless ancillary; letter n) out.
@parziale the sentence is ambiguous; see findings -/
def contaNelVolume (o : OperazioneFranchigia) : Bool :=
  !o.beneInvestimento &&
  match o.esenteArt37 with
  | none => true
  | some l =>
    if l == "n" then false
    else if ["a", "b", "c", "d", "h", "i", "m"].contains l then !o.accessoria
    else false

/-- @fonte tu_iva 158 1 b
«volume d'affari annuo dell'Unione europea»: total net value of supplies made
in the EU in a calendar year. -/
def volumeUE (ops : List OperazioneFranchigia) (anno : Int) : Euro :=
  ((ops.filter fun o => o.anno == anno && contaNelVolume o).map (·.importoNetto)).foldl (· + ·) 0

/-- @fonte tu_iva 158 1 c
«volume d'affari annuo dello Stato membro»: same, in one Member State. -/
def volumeStato (ops : List OperazioneFranchigia) (stato : String) (anno : Int) : Euro :=
  volumeUE (ops.filter (·.stato == stato)) anno

/-- @fonte tu_iva 158 1 a
«regime di franchigia»: for EU-established subjects under turnover
thresholds, no charging of tax (rivalsa) and no deduction. Returns (rivalsa,
deduction) under the regime. -/
def effettiFranchigia (inFranchigia : Bool) (impostaOperazione detraibile : Euro) : Euro × Euro :=
  if inFranchigia then (0, 0) else (impostaOperazione, detraibile)

/-- @fonte tu_iva 158 1 d
«soggetto stabilito»: seat of economic activity in a Member State (PEs not
relevant); e) «Stato di stabilimento»; f) «Stato di esenzione» (another State
where admission is sought); g) «numero di identificazione EX». -/
def statoDiStabilimento (sedeAttivitaEconomica : String) : String := sedeAttivitaEconomica

def numeroEX (partitaIva : String) : String := partitaIva ++ "EX"

/-- @fonte tu_iva 158 2
The franchise does not cover supplies of new means of transport sent to
another Member State, nor other supplies excluded by the exemption State. -/
def coperteDaFranchigia (mezzoNuovoVersoAltroStato esclusaDalloStato : Bool) : Bool :=
  !mezzoNuovoVersoAltroStato && !esclusaDalloStato

/-- @fonte tu_iva 158 4
Non-euro States convert thresholds at the ECB rate of 18 January 2018;
amounts in other currencies use the rate of the first day of the calendar year
(or next publication day). -/
def dataCambioSoglie : Data := ⟨2018, 1, 18⟩

def cambioPrimoGiorno (tassi : Data → Option Int) (anno : Int) : Option Int :=
  cambioOSS tassi ⟨anno, 1, 1⟩

/-! ## Art. 159 — Ammissione (soggetti stabiliti altrove, franchigia in Italia) -/

/-- Facts of an EU-established natural person seeking the franchise in Italy. -/
structure FattiAmmissioneItalia where
  personaFisica : Bool
  volumeUEAnnoPrecedente : Euro
  volumeItaliaAnnoPrecedente : Euro
  /-- lower threshold of TU redditi art. 232 c. 1, if any -/
  sogliaArt232 : Option Euro
  volumeUEAnnoCorrentePrimaNotifica : Euro
  comunicatoAlloStatoStabilimento : Bool
  identificatoEXSoloNelloStatoStabilimento : Bool
  -- c. 2
  prevalentiFabbricatiTerreniMezziNuovi : Bool
  partecipazioniRiconducibili : Bool
  speseLavoroAnnoPrecedente : Euro
  prevalentementeVersoExDatori : Bool
  inizioDopoPraticaObbligatoria : Bool
  redditiLavoroDipendente : Euro
  rapportoCessato : Bool

/-- @fonte tu_iva 159 1
Conditions a)–e): EU volume previous year ≤ 100,000; Italian volume previous
year ≤ 85,000 (or the lower TU redditi art. 232 threshold); current-year EU
volume before notification ≤ 100,000; prior notice to the State of
establishment; EX number only there. -/
def condizioniAmmissioneItalia (f : FattiAmmissioneItalia) : Bool :=
  f.personaFisica &&
  f.volumeUEAnnoPrecedente ≤ euro 100000 &&
  f.volumeItaliaAnnoPrecedente ≤ min (euro 85000) (f.sogliaArt232.getD (euro 85000)) &&
  f.volumeUEAnnoCorrentePrimaNotifica ≤ euro 100000 &&
  f.comunicatoAlloStatoStabilimento &&
  f.identificatoEXSoloNelloStatoStabilimento

/-- @fonte tu_iva 159 2
Excluded if in Italy: a) mainly sells buildings, building land or new vehicles;
b) holds partnerships/associations/family businesses or controls srl or
associazioni in partecipazione in related activities; c) spent over 20,000
euro gross on staff the year before; d) works mainly for current or recent
(two prior periods) employers, save after compulsory traineeship;
e) earned over 30,000 euro of employment income the year before (irrelevant if
the employment ended). -/
def causeOstativeItalia (f : FattiAmmissioneItalia) : Bool :=
  f.prevalentiFabbricatiTerreniMezziNuovi ||
  f.partecipazioniRiconducibili ||
  f.speseLavoroAnnoPrecedente > euro 20000 ||
  (f.prevalentementeVersoExDatori && !f.inizioDopoPraticaObbligatoria) ||
  (f.redditiLavoroDipendente > euro 30000 && !f.rapportoCessato)

def ammessoFranchigiaItalia (f : FattiAmmissioneItalia) : Bool :=
  condizioniAmmissioneItalia f && !causeOstativeItalia f

/-! ## Art. 160 — Decorrenza -/

/-- @fonte tu_iva 160 1
The regime applies from the date the EX number is communicated by the State of
establishment; an existing Italian VAT number (artt. 64 c. 3 or 70) is
suspended for the franchise period. Returns (start date, Italian number
active during franchise). -/
def decorrenzaFranchigiaItalia (comunicazioneEX : Data) (_partitaIvaItaliana : Option String) : Data × Bool :=
  (comunicazioneEX, false)

/-! ## Art. 161 — Adempimenti -/

/-- @fonte tu_iva 161 1
Exempt from all IVA duties in Italy except certification of takings and
keeping documents; invoices may be simplified (art. 73) whatever the amount. -/
def adempimentiFranchigiaItalia : List String := ["certificazione dei corrispettivi", "conservazione dei documenti"]

def fatturaSemplificataAmmessa (inFranchigia : Bool) (importo limiteArt73 : Euro) : Bool :=
  inFranchigia || importo ≤ limiteArt73

/-- @fonte tu_iva 161 2
A non-established subject who did not send its quarterly reports to its State
must register in Italy and file the IVA return. -/
def obbligoIdentificazioneItalia (comunicazioniTrimestraliInviate : Bool) : Bool := !comunicazioniTrimestraliInviate

/-! ## Art. 162 — Cessazione (in Italia) -/

/-- First day of the quarter after the one containing `d`, or (if `d` is in
the last month of its quarter) first day of the second month of the next
quarter. -/
def inizioDopoComunicazione (d : Data) : Data :=
  let t := trimestreDi d.mese
  let primoProssimo := (Mese.mk d.anno (ultimoMeseTrimestre t)).add 1
  if d.mese == ultimoMeseTrimestre t then (primoProssimo.add 1).giorno 1 else primoProssimo.giorno 1

/-- Causes of cessation in Italy (c. 1). -/
inductive CessazioneItalia
  | a_rinuncia (ricezioneStatoStabilimento : Data)
  | b_condizioniVenuteMeno (anno : Int)
  | c_sogliaSuperata (operazioneSuperamento : Data)
  | d_exDisattivato (data : Data)

/-- @fonte tu_iva 162 1
Cessation: a) on notice to the State of establishment, from the next quarter
(or second month of the next quarter if received in the last month); b) when
art. 159 c. 1 b) or c. 2 conditions fail, from the next calendar year; c) when
the 100,000 euro threshold «di volume d'affari dello Stato» is exceeded, from
the operation that exceeds it (tax due and registration from then); d) when
the EX number is deactivated, from then. Returns the date the regime stops. -/
def fineFranchigiaItalia : CessazioneItalia → Data
  | .a_rinuncia d => inizioDopoComunicazione d
  | .b_condizioniVenuteMeno a => ⟨a + 1, 1, 1⟩
  | .c_sogliaSuperata d => d
  | .d_exDisattivato d => d

def sogliaCessazioneItalia : Euro := euro 100000

/-- @fonte tu_iva 162 1 c
Trigger of letter c) as written: the regime ends when «e' superata la soglia
di 100.000 euro di volume d'affari dello Stato», i.e. the current-year volume
realised in Italy (not the Union volume). -/
def cessazioneSogliaStatoSuperata (volumeStatoAnnoCorrente : Euro) : Bool :=
  volumeStatoAnnoCorrente > sogliaCessazioneItalia

/-- @fonte tu_iva 162 2
The Agenzia promptly notifies electronically to the State of establishment the
date the regime ceased in Italy. -/
def notificaCessazione (c : CessazioneItalia) : Data := fineFranchigiaItalia c

/-! ## Art. 163 — Ammissione (soggetti stabiliti in Italia, franchigia altrove) -/

/-- Facts of an Italian subject seeking the franchise in other States. -/
structure FattiAmmissioneEstero where
  volumeUEAnnoPrecedente : Euro
  volumeUEAnnoCorrente : Euro
  volumeStatoEsenzione : Euro
  sogliaStatoEsenzione : Euro
  comunicazionePreventiva : Bool
  identificatoSoloInItalia : Bool

/-- @fonte tu_iva 163 1
Conditions a)–e): EU volume ≤ 100,000 in the previous year and in the current
year before notice; volume in the exemption State within its threshold; prior
notice to the Agenzia; identified for the franchise only in Italy. -/
def ammessoFranchigiaEstero (f : FattiAmmissioneEstero) : Bool :=
  f.volumeUEAnnoPrecedente ≤ euro 100000 && f.volumeUEAnnoCorrente ≤ euro 100000 &&
  f.volumeStatoEsenzione ≤ f.sogliaStatoEsenzione && f.comunicazionePreventiva && f.identificatoSoloInItalia

/-- Content of the notice (c. 2 a)–f)). -/
structure ComunicazioneFranchigia where
  anagrafica : Bool                              -- a)
  identificativi : Bool                          -- b)
  statiEsenzione : List String                   -- c)
  valoriDueAnniPrecedenti : List (String × Euro) -- d) per State (incl. Italy)
  valoriAnnoCorrente : List (String × Euro)      -- e)
  ulterioriInfo : Bool                           -- f)
  /-- c. 3: per-sector breakdown, for States with sector thresholds -/
  perSettore : List (String × List (String × Euro)) := []

/-- @fonte tu_iva 163 2
The notice shows a) identity, activity, legal form, residence/domicile; b) VAT
number, tax code, other ids; c) exemption States; d) values in Italy and each
Member State in the two previous years; e) the same for the current year;
f) further data by provvedimento. -/
def comunicazioneCompleta (c : ComunicazioneFranchigia) : Bool :=
  c.anagrafica && c.identificativi && !c.statiEsenzione.isEmpty &&
  !c.valoriDueAnniPrecedenti.isEmpty && !c.valoriAnnoCorrente.isEmpty && c.ulterioriInfo

/-- @fonte tu_iva 163 3
For exemption States with sector thresholds, d) and e) are given per sector. -/
def settoriCompleti (statiConSoglieSettoriali : List String) (c : ComunicazioneFranchigia) : Bool :=
  statiConSoglieSettoriali.all fun s => (c.perSettore.find? (·.1 == s)).isSome

/-- @fonte tu_iva 163 4
Changes (incl. new exemption States or stopping in some) are notified in
advance with the VAT number with suffix EX. -/
def aggiornamentoValido (numeroIndicato partitaIva : String) (preventivo : Bool) : Bool :=
  preventivo && numeroIndicato == numeroEX partitaIva

/-! ## Art. 164 — Suffisso EX -/

/-- @fonte tu_iva 164 1
The Agenzia assigns the EX suffix for the States that admitted the subject
«non oltre trentacinque giorni lavorativi» from the notice or update, unless
the exemption State asked for more time. `lavorativo` is an input. -/
def termineSuffissoEX (lavorativo : Data → Bool) (ricezione : Data) (proroga : Option Data) : Data :=
  match proroga with
  | some p => p
  | none =>
    let giorni := ((List.range 80).map fun (i : Nat) => ricezione.addGiorni (Int.ofNat i + 1)).filter lavorativo
    (giorni.drop 34).head?.getD (ricezione.addGiorni 49)

/-- @fonte tu_iva 164 2
Within the same term the Agenzia notifies the exemption State's refusal and
its reasons. -/
def termineNotificaRifiuto (lavorativo : Data → Bool) (ricezione : Data) (proroga : Option Data) : Data :=
  termineSuffissoEX lavorativo ricezione proroga

/-! ## Art. 165 — Decorrenza -/

/-- @fonte tu_iva 165 1
The regime applies in the exemption State from the date the Agenzia
communicates the EX suffix (or its confirmation or update). -/
def decorrenzaFranchigiaEstero (comunicazioneAgenzia : Data) : Data := comunicazioneAgenzia

/-! ## Art. 166 — Adempimenti -/

/-- Quarterly report. -/
structure ComunicazioneTrimestrale where
  valoreItalia : Option Euro              -- a) (0 = no operations)
  valoriAltriStati : List (String × Euro) -- b) in euro

/-- @fonte tu_iva 166 1
By the last day of the month after each calendar quarter: a) total supplies in
Italy (or none), b) total in euro in each other Member State (or none). -/
def termineComunicazioneTrimestrale (anno : Int) (trimestre : Nat) : Data :=
  termineDichiarazioneOSS anno trimestre

def comunicazioneTrimestraleCompleta (c : ComunicazioneTrimestrale) : Bool := c.valoreItalia.isSome

/-- @fonte tu_iva 166 2
Per-sector breakdown for exemption States with sector thresholds. -/
def trimestraleSettori (statiConSoglieSettoriali : List String) (perSettore : List (String × List (String × Euro))) : Bool :=
  statiConSoglieSettoriali.all fun s => (perSettore.find? (·.1 == s)).isSome

/-- @fonte tu_iva 166 3
Exceeding 100,000 euro of EU volume must be notified, with the date, within
fifteen working days, together with the value from the start of the quarter to
that date. -/
def termineComunicazioneSuperamento (lavorativo : Data → Bool) (superamento : Data) : Data :=
  let giorni := ((List.range 40).map fun (i : Nat) => superamento.addGiorni (Int.ofNat i + 1)).filter lavorativo
  (giorni.drop 14).head?.getD (superamento.addGiorni 21)

/-! ## Art. 167 — Cessazione (all'estero) -/

/-- Causes of cessation in an exemption State. -/
inductive CessazioneEstero
  | a_rinuncia (ricezioneAgenzia : Data)
  | b_sogliaStatoOCondizioni (dataEsclusioneComunicata : Data)
  | c2_sogliaUE (superamento : Data)

/-- @fonte tu_iva 167 1
Cessation in an exemption State: a) on notice, from the next quarter (second
month of the next quarter if in the last month); b) when that State's
threshold is exceeded or it notifies loss of conditions, from the exclusion
date it gives. -/
def fineFranchigiaEstero : CessazioneEstero → Data
  | .a_rinuncia d => inizioDopoComunicazione d
  | .b_sogliaStatoOCondizioni d => d
  | .c2_sogliaUE d => d

/-- @fonte tu_iva 167 2
Exceeding 100,000 euro of EU volume during the year ends the regime in all
exemption States from that moment. Returns the States where it still applies. -/
def statiFranchigiaResidui (stati : List String) (volumeUECorrente : Euro) : List String :=
  if volumeUECorrente > euro 100000 then [] else stati

/-- @fonte tu_iva 167 3
The Agenzia deactivates the EX suffix when the regime ceases, on cessation of
activity or when it can be inferred; it adapts the data if the franchise
continues in some States. -/
def suffissoEXAttivo (statiResidui : List String) (attivitaCessata cessazioneDesumibile : Bool) : Bool :=
  !statiResidui.isEmpty && !attivitaCessata && !cessazioneDesumibile

/-! ## Art. 168 — Istituzione e decorrenza dell'imposta -/

/-- @fonte tu_iva 168 1
IVA, instituted from 1 January 1973, applies to supplies made after 31
December 1972 and to imports whose final declaration is accepted after that
date. -/
def operazioneNelCampoTemporale (effettuazioneOAccettazione : Data) : Bool :=
  decide (Data.mk 1972 12 31 < effettuazioneOAccettazione)

/-!
@nonnormativo tu_iva 158 5 delegation to a provvedimento of the Agenzia for implementing modalities
-/

theorem es162 : inizioDopoComunicazione ⟨2026, 3, 10⟩ = ⟨2026, 5, 1⟩ := by decide
theorem es162b : inizioDopoComunicazione ⟨2026, 2, 10⟩ = ⟨2026, 4, 1⟩ := by decide
theorem es168 : operazioneNelCampoTemporale ⟨1973, 1, 1⟩ = true := by decide

end LeanLeggi.Codice.Iva.ParteB
