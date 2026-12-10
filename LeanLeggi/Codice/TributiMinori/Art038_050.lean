import LeanLeggi.Codice.TributiMinori.VocabolarioA
/-!
# TU tributi erariali minori, Titoli III–V: aerotaxi e aeromobili privati (artt. 38–40), IVIE (art. 41), imposta sulle transazioni finanziarie (artt. 42–50)

@nonnormativo tu_tributi_minori 40 1 mere delegation of implementing terms to a provvedimento
@nonnormativo tu_tributi_minori 50 1 mere delegation to a ministerial decree and provvedimenti
-/
namespace LeanLeggi.Codice.TributiMinori
open LeanLeggi.Codice

/-! ## Art. 38 — Aerotaxi -/

/-- @fonte tu_tributi_minori 38 1 a
«euro 10 in caso di tragitto non superiore a 100 chilometri». -/
def aerotaxi_a : Euro := 1000

/-- @fonte tu_tributi_minori 38 1 b
«euro 100 in caso di tragitto superiore a 100 chilometri e non superiore a
1.500 chilometri». -/
def aerotaxi_b : Euro := 10000

/-- @fonte tu_tributi_minori 38 1 c
«euro 200 in caso di tragitto superiore a 1.500 chilometri». -/
def aerotaxi_c : Euro := 20000

/-- @fonte tu_tributi_minori 38 1
From 29 April 2012, tax on aerotaxi flights (helicopters included), borne by
the passenger and paid by the carrier, «dovuta per ciascun passeggero e
all'effettuazione di ciascuna tratta». Tax for one leg. -/
def impostaAerotaxi (dataVolo : Data) (km : Nat) (passeggeri : Nat) : Euro :=
  if dataVolo.lt ⟨2012, 4, 29⟩ then 0
  else (passeggeri : Int) * (if km ≤ 100 then aerotaxi_a else if km ≤ 1500 then aerotaxi_b else aerotaxi_c)

theorem aerotaxi_es : impostaAerotaxi ⟨2027, 1, 1⟩ 300 2 = 20000 := by decide

/-! ## Art. 39 — Aeromobili privati -/

inductive TipoAeromobile | aeroplano | elicottero | alianteMotoalianteAerostato
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori 39 1 a
Aeroplanes, by maximum take-off weight, euro per kg: up to 1.000 kg 0,75; to
2.000 kg 1,25; to 4.000 kg 4,00; to 6.000 kg 5,00; to 8.000 kg 6,65; to
10.000 kg 7,10; over 10.000 kg 7,60. The bracket rate applies to the whole
weight (as the text reads: «euro … al kg»). Cents per kg. -/
def tariffaKg (kg : Nat) : Int :=
  if kg ≤ 1000 then 75 else if kg ≤ 2000 then 125 else if kg ≤ 4000 then 400
  else if kg ≤ 6000 then 500 else if kg ≤ 8000 then 665 else if kg ≤ 10000 then 710 else 760

def impostaAeroplano (kg : Nat) : Euro := (kg : Int) * tariffaKg kg

/-- @fonte tu_tributi_minori 39 1 b
Helicopters: the aeroplane amount for the same weight «maggiorata del 50 per
cento». -/
def impostaElicottero (kg : Nat) : Euro := impostaAeroplano kg * 3 / 2

/-- @fonte tu_tributi_minori 39 1 c
«alianti, motoalianti e aerostati: euro 450». -/
def impostaAliante : Euro := 45000

/-- @fonte tu_tributi_minori 39 1
From 6 December 2011, annual tax on private aircraft (art. 744 cod. nav.)
registered in the ENAC register. -/
def impostaAnnuaAeromobile : TipoAeromobile → Nat → Euro
  | .aeroplano, kg => impostaAeroplano kg
  | .elicottero, kg => impostaElicottero kg
  | .alianteMotoalianteAerostato, _ => impostaAliante

theorem aeroplano_1000 : impostaAeroplano 1000 = 75000 := by decide
theorem aeroplano_1001 : impostaAeroplano 1001 = 125125 := by decide

/-- Who appears in the public registers. -/
inductive TitoloAeromobile | proprietario | usufruttuario | acquirenteRiservatoDominio | locatarioFinanziario | altro
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori 39 2
Debtor: whoever appears in the public registers as owner, usufructuary,
buyer under retention of title or financial lessee; paid on request of
issue or renewal of the airworthiness certificate for its whole validity;
validity under a year: «un dodicesimo … per ciascun mese di validita'».
Returns (debtor?, amount). -/
def debitoreAeromobile (t : TitoloAeromobile) : Bool := t != .altro

def impostaCertificato (annua : Euro) (mesiValidita : Nat) : Euro :=
  if mesiValidita < 12 then annua * mesiValidita / 12
  else annua * (mesiValidita / 12 : Nat) + annua * (mesiValidita % 12 : Nat) / 12

/-- Exempt aircraft, art. 39 c. 3. -/
inductive EsenzioneAeromobile
  /-- @fonte tu_tributi_minori 39 3 a
  state aircraft and those assimilated -/
  | diStato
  /-- @fonte tu_tributi_minori 39 3 b
  owned or operated by licensees of scheduled and non-scheduled services and
  aerial work (cod. nav. parte II, libro I, titolo VI, capi I–III) -/
  | licenziatariServizi
  /-- @fonte tu_tributi_minori 39 3 c
  owned or operated by registered organisations (OR), training schools (FTO)
  and type-rating training centres (TRTO) -/
  | organizzazioniAddestramento
  /-- @fonte tu_tributi_minori 39 3 d
  owned or operated by Aero club d'Italia, local aero clubs and ANPd'I -/
  | aeroClub
  /-- @fonte tu_tributi_minori 39 3 e
  registered in the name of manufacturers awaiting sale -/
  | costruttoriInAttesaVendita
  /-- @fonte tu_tributi_minori 39 3 f
  exclusively for air ambulance and rescue -/
  | soccorso
  /-- @fonte tu_tributi_minori 39 3 g
  historic: see `storico` (first registered more than forty years ago) -/
  | storico
  /-- @fonte tu_tributi_minori 39 3 h
  amateur-built -/
  | costruzioneAmatoriale
  /-- @fonte tu_tributi_minori 39 3 i
  ultralight leisure and sport flying devices (L. 106/1985) -/
  | volodiporto
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori 39 3 g
Historic aircraft: «immatricolati per la prima volta in registri nazionali o
esteri, civili o militari, da oltre quarant'anni». -/
def storico (primaImmatricolazione oggi : Data) : Bool :=
  (primaImmatricolazione.piuMesi (40 * 12)).lt oggi

/-- @fonte tu_tributi_minori 39 3
«Sono esenti» the aircraft in a)–i). -/
def aeromobileEsente (e : Option EsenzioneAeromobile) : Bool := e.isSome

/-- @fonte tu_tributi_minori 39 4
Aircraft not in the ENAC register staying in Italy, even discontinuously,
more than six months in twelve: due from the month the limit is exceeded; if
the stay is under a year, one twelfth per month up to the month of departure;
paid before leaving. Aircraft of foreign states (military included) and those
of c. 3 are exempt. Months are absolute; `partenza = none` = stay of a year
or more. -/
def impostaNonImmatricolato (annua : Euro) (mesiPermanenzaIn12 : Nat) (meseSuperamento : MeseAss)
    (partenza : Option MeseAss) (statoEstero : Bool) (esenzione : Option EsenzioneAeromobile) : Euro :=
  if statoEstero || aeromobileEsente esenzione || mesiPermanenzaIn12 ≤ 6 then 0
  else match partenza with
    | some p => annua * ((p + 1 - meseSuperamento : Nat) : Int) / 12
    | none => annua

/-! ## Art. 40 — Attuazione -/

/-- @fonte tu_tributi_minori 40 2
Omitted or insufficient payment of the artt. 38 and 39 c. 1 taxes: the TU
sanzioni applies; the unpaid amount is computed here, the sanction in
`Collegamenti.sanzioneAeromobiliC`. -/
def omessoVersamentoAeromobili (dovuto versato : Euro) : Euro := max 0 (dovuto - versato)

/-- @fonte tu_tributi_minori 40 3
Guardia di finanza and airport authorities supervise compliance. -/
def organiVigilanzaAeromobili : List String := ["Guardia di finanza", "autorita' aeroportuali"]

/-! ## Art. 41 — IVIE -/

/-- A foreign property held by a resident. -/
structure ImmobileEstero where
  /-- c. 3: cost from the purchase deed or contracts; otherwise market value -/
  costoAcquisto : Option Euro
  valoreMercato : Euro
  /-- in an EU state or an EEA state with adequate exchange of information -/
  ueOSeeConScambio : Bool
  /-- cadastral value as determined and revalued abroad for wealth or income taxes -/
  valoreCatastaleEstero : Option Euro
  /-- ownership share (num, den) -/
  quota : Int × Int
  /-- months of possession, counting a month with at least 15 days as whole -/
  giorniPossessoPerMese : List Nat
  abitazionePrincipaleOCasaConiugale : Bool
  /-- would be A/1, A/8 or A/9 -/
  categoriaLusso : Bool
  /-- months used as main residence (for the deduction) -/
  mesiDestinazione : Nat
  /-- share of the main-residence use, when several taxpayers live there -/
  quotaDestinazione : Int × Int
  impostaPatrimonialeEstera : Euro
  /-- EU/EEA: wealth and income taxes on the property not already credited under TUIR art. 185 -/
  impostePatrimonialiReddituali : Euro

/-- @fonte tu_tributi_minori 41 1
From 2012 a tax on the value of real estate abroad, whatever its use, held
by residents. -/
def ivieApplicabile (anno : Nat) (residente : Bool) : Bool := anno ≥ 2012 && residente

/-- @fonte tu_tributi_minori 41 2
Taxpayers: the persons of TU adempimenti art. 58 c. 1 who own or hold another
real right; tax proportional to the share and to the months of possession,
«il mese durante il quale il possesso si e' protratto per almeno quindici
giorni e' computato per intero». The intermediaries' duty is in
`adempimentoIntermediarioIvie`. -/
def mesiPossesso (i : ImmobileEstero) : Nat := (i.giorniPossessoPerMese.filter (· ≥ 15)).length

def ragguaglio (i : ImmobileEstero) (x : Euro) : Euro :=
  x * i.quota.1 * (mesiPossesso i : Int) / (i.quota.2 * 12)

/-- What the intermediary does, art. 41 c. 2. -/
inductive AdempimentoIntermediarioIvie | nessuno | applicaEVersa | segnalazioneNominativa
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori 41 2
In the exemption cases of TU adempimenti art. 58 c. 2, the intermediaries
«devono applicare e versare l'imposta dovuta dal contribuente, ricevendo
apposita provvista»; if the taxpayer does not provide the funds, they make
nominative reports through the withholding-agent returns. -/
def adempimentoIntermediarioIvie (esoneroArt58c2 provvistaFornita : Bool) : AdempimentoIntermediarioIvie :=
  if !esoneroArt58c2 then .nessuno
  else if provvistaFornita then .applicaEVersa else .segnalazioneNominativa

/-- @fonte tu_tributi_minori 41 3
Value: cost from deed or contracts, else local market value; in EU/EEA
states the foreign cadastral value, else the cost. -/
def valoreIvie (i : ImmobileEstero) : Euro :=
  let base := i.costoAcquisto.getD i.valoreMercato
  if i.ueOSeeConScambio then i.valoreCatastaleEstero.getD base else base

/-- @fonte tu_tributi_minori 41 4
Main residence and the marital home assigned on separation or divorce are
outside the tax, except units that «in Italia risultano classificate» A/1,
A/8, A/9: reduced rate 0,4% and a deduction of 200 euro pro-rated to the
period of that use and split by share among co-users. Returns
`none` = excluded, or (rate, deduction). -/
def regimeAbitazione (i : ImmobileEstero) : Option (Option (PuntiBase × Euro)) :=
  if !i.abitazionePrincipaleOCasaConiugale then some none
  else if i.categoriaLusso then
    some (some (40, 20000 * (i.mesiDestinazione : Int) * i.quotaDestinazione.1 / (12 * i.quotaDestinazione.2)))
  else none

/-- @fonte tu_tributi_minori 41 3
Rate «dello 1,06 per cento del valore». Gross tax of one property, after
the c. 2 pro-rating and the c. 4 regime. -/
def ivieLorda (i : ImmobileEstero) : Euro :=
  match regimeAbitazione i with
  | none => 0
  | some none => ragguaglio i (applicaPB (valoreIvie i) 106)
  | some (some (aliq, detr)) => max 0 (ragguaglio i (applicaPB (valoreIvie i) aliq) - detr)

/-- @fonte tu_tributi_minori 41 6
Credit, «fino a concorrenza del suo ammontare», for the wealth tax paid in
the state of location; in EU/EEA states, for wealth and income taxes on the
property not already credited under TUIR art. 185. -/
def creditoIvie (i : ImmobileEstero) : Euro :=
  if i.ueOSeeConScambio then i.impostePatrimonialiReddituali else i.impostaPatrimonialeEstera

def ivieNetta (i : ImmobileEstero) : Euro := ivieLorda i - min (ivieLorda i) (creditoIvie i)

/-- @fonte tu_tributi_minori 41 3
«L'imposta non e' dovuta se l'importo … non supera euro 200», read here on
the gross amount of the taxpayer's properties before the c. 6 credits. -/
def ivieDovuta (immobili : List ImmobileEstero) : Euro :=
  if somma (immobili.map ivieLorda) ≤ 20000 then 0 else somma (immobili.map ivieNetta)

/-- @fonte tu_tributi_minori 41 5
For the c. 4 properties and unlet properties subject to IVIE, TUIR art. 79
c. 2 does not apply. -/
def esclusoArt79c2 (immobileComma4 nonLocatoSoggettoIvie : Bool) : Bool :=
  immobileComma4 || nonLocatoSoggettoIvie

/-- @fonte tu_tributi_minori 41 7
Payment, liquidation, assessment, collection, sanctions, refunds and disputes
follow the income-tax rules, including advance and balance. @parziale renvoi
to the income-tax rules; the split into acconto and saldo is an input. -/
def versamentiIvie (dovuta accontoVersato : Euro) : Euro := dovuta - accontoVersato

/-! ## Art. 42 — Imposta sulle transazioni finanziarie (azioni) -/

/-- A transfer of shares or participating instruments. -/
structure Trasferimento where
  /-- shares or art. 2346 c. 6 c.c. instruments of Italian-resident issuers,
  or certificates representing them (whatever the issuer's residence) -/
  strumentoRilevante : Bool
  perSuccessioneODonazione : Bool := false
  emissioneOAnnullamento : Bool := false
  conversioneInNuoveAzioni : Bool := false
  /-- temporary acquisitions of reg. (CE) 1287/2006 art. 2 point 10 -/
  acquisizioneTemporanea : Bool := false
  /-- the transfer takes place on a regulated market or MTF (art. 44) -/
  inMercatoRegolamentato : Bool := false
  /-- the shares are traded on a regulated market or MTF (small-cap exclusion:
  «azioni negoziate in mercati regolamentari»), wherever the transfer occurs -/
  azioniNegoziateInMercato : Bool := false
  /-- average capitalisation of the issuer in November of the previous year -/
  capitalizzazioneMediaNovembre : Euro
  /-- net daily balance of same-day settled transactions, or consideration paid -/
  valore : Euro

/-- @fonte tu_tributi_minori 42 1
Tax «con l'aliquota dello 0,4 per cento sul valore della transazione»
(transfers from 1 January 2026), halved on regulated markets and MTFs; also
on conversion of bonds into shares; regardless of place of conclusion and
residence of the parties. Not due on succession or donation, issue and
cancellation, conversion into new shares, temporary acquisitions, and
transfers of shares traded on regulated markets or MTFs (the transfer itself
may take place off-market) of companies with average November
capitalisation below 500 million euro. -/
def escluso42 (t : Trasferimento) : Bool :=
  !t.strumentoRilevante || t.perSuccessioneODonazione || t.emissioneOAnnullamento ||
    t.conversioneInNuoveAzioni || t.acquisizioneTemporanea ||
    (t.azioniNegoziateInMercato && t.capitalizzazioneMediaNovembre < 50000000000)

def aliquota42 (t : Trasferimento) : PuntiBase := if t.inMercatoRegolamentato then 20 else 40

def imposta42 (t : Trasferimento) : Euro :=
  if escluso42 t then 0 else applicaPB t.valore (aliquota42 t)

theorem itf_otc : imposta42 { strumentoRilevante := true, capitalizzazioneMediaNovembre := 0, valore := 1000000 } = 4000 := by decide

/-! ## Art. 43 — Derivati -/

/-- @fonte tu_tributi_minori 43 1
Transactions on derivatives (TUF art. 1 c. 2-ter) and securities (art. 1 c.
1-bis lett. c) whose underlying or value is mainly art. 42 instruments pay at
conclusion a fixed tax from the table of allegato 3 (here an input; encoded in
`Allegati.imposta43Allegato3`, Allegato3.lean), regardless of
place and residence; if settled by delivery, the transfer also pays art. 42;
on regulated markets and MTFs the fixed tax is «ridotta a un quinto».
@parziale the per-lot determination is left to the decree of art. 50. -/
def imposta43 (sottostantePrevalente42 : Bool) (importoTabella3 : Euro) (inMercatoRegolamentato : Bool) : Euro :=
  if !sottostantePrevalente42 then 0
  else if inMercatoRegolamentato then importoTabella3 / 5 else importoTabella3

def regolamentoFisicoTassato (t : Trasferimento) : Euro := imposta42 t

/-! ## Art. 44 — Mercati -/

/-- @fonte tu_tributi_minori 44 1
Regulated markets and MTFs are those of directive 2014/65/UE art. 4(1)
points 21–22 in EU/EEA states, included in the list of TU versamenti art. 71
c. 4 lett. c). -/
def mercatoRegolamentato (mifidPunti21o22 statoUEOSEE inLista : Bool) : Bool :=
  mifidPunti21o22 && statoUEOSEE && inLista

/-! ## Art. 45 — Debitore -/

inductive RuoloOperazione | cessionario | cedente | controparteDerivato | interposto
  deriving DecidableEq, Repr

/-- Exclusions of art. 45 (fifth part). -/
inductive EsclusioneITF
  /-- @fonte tu_tributi_minori 45 1 a
  market-making activity (reg. UE 236/2012 art. 2(1)(k)), limited to it -/
  | supportoScambi
  /-- @fonte tu_tributi_minori 45 1 b
  liquidity provision for the issuer under accepted market practices (reg.
  UE 596/2014) -/
  | liquiditaEmittente
  /-- @fonte tu_tributi_minori 45 1 c
  compulsory social-security bodies, supplementary pension schemes (D.Lgs.
  252/2005) and PEPP -/
  | previdenza
  /-- @fonte tu_tributi_minori 45 1 d
  between companies in a control relationship (art. 2359 cc. 1 nn. 1–2 and 2
  c.c.) or reorganisations under the art. 50 decree -/
  | infragruppo
  /-- @fonte tu_tributi_minori 45 1 e
  ethical or socially responsible products (TUF art. 117-ter) -/
  | etici
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori 45 1
Art. 42 tax is due by the transferee; art. 43 tax by each counterparty; not
by intermediaries who interpose. Paid by banks, trust companies, investment
firms and anyone executing (non-resident included) — by the one receiving
the order from the buyer or final counterparty — otherwise by the taxpayer;
«entro il giorno 16 del mese successivo». Exempt: counterparties EU, ECB, EU
central banks, other central banks and reserve managers, international
bodies; not applicable in cases a)–e). @parziale the optional fiscal
representative of non-resident intermediaries (TU versamenti art. 33) is not
encoded. -/
def debitore (art42 : Bool) (r : RuoloOperazione) : Bool :=
  match r with
  | .cessionario => true
  | .controparteDerivato => !art42
  | .cedente => !art42
  | .interposto => false

inductive Versante | intermediarioCheRiceveOrdine | contribuente
  deriving DecidableEq, Repr

def versante (intervengonoIntermediari : Bool) : Versante :=
  if intervengonoIntermediari then .intermediarioCheRiceveOrdine else .contribuente

def termineVersamentoITF (operazione : Data) : Data :=
  let m := operazione.mAss + 1
  ⟨annoDi m, meseDi m, 16⟩

def esenteITF (controparteIstituzionale : Bool) (esclusione : Option EsclusioneITF) : Bool :=
  controparteIstituzionale || esclusione.isSome

/-! ## Art. 46 — Alta frequenza -/

/-- @fonte tu_tributi_minori 46 1
High-frequency trading on the Italian market: algorithmic orders sent,
modified or cancelled with a minimum interval below the decree's value (at
most half a second); tax «dello 0,04 per cento sul controvalore degli ordini
annullati o modificati» that in a trading day exceed the decree threshold
(at least 60% of orders transmitted). Inputs: decree interval (ms) and
threshold (% of orders); output: tax for the day (`none` if the decree
values break the statutory bounds). -/
def impostaAltaFrequenza (intervalloDecretoMs : Nat) (sogliaPct : Nat) (intervalloMinimoMs : Nat)
    (ordiniTrasmessi : Nat) (ordiniModificatiAnnullati : List Euro) : Option Euro :=
  if intervalloDecretoMs > 500 || sogliaPct < 60 then none
  else if intervalloMinimoMs ≥ intervalloDecretoMs then some 0
  else
    let soglia := ordiniTrasmessi * sogliaPct / 100
    let eccedenti := ordiniModificatiAnnullati.drop soglia
    some (applicaPB (somma eccedenti) 4)

/-! ## Art. 47 — Debitore alta frequenza -/

/-- @fonte tu_tributi_minori 47 1
Due by the person on whose behalf the orders are executed; payment follows
art. 45 «in quanto compatibili». -/
def debitoreAltaFrequenza (perContoDelQuale : Bool) : Bool := perContoDelQuale

/-- @fonte tu_tributi_minori 47 1
Who pays over the HFT tax: art. 45 applied «in quanto compatibili»: the
intermediary receiving the order from the person for whom the orders are
executed, otherwise that person; by the 16th of the month after the trading
day. -/
def versamentoAltaFrequenza (intervengonoIntermediari : Bool) (giornata : Data) : Versante × Data :=
  (versante intervengonoIntermediari, termineVersamentoITF giornata)

/-! ## Art. 48 — Decorrenza -/

inductive OperazioneITF | trasferimento42 | derivato43 | altaFrequenzaSu42 | altaFrequenzaSuDerivati
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori 48 1
Applies to transactions from 1 March 2013 (art. 42 and HFT on them) and from
1 September 2013 (art. 43 and HFT on derivatives and securities). -/
def decorrenzaITF : OperazioneITF → Data
  | .trasferimento42 | .altaFrequenzaSu42 => ⟨2013, 3, 1⟩
  | .derivato43 | .altaFrequenzaSuDerivati => ⟨2013, 9, 1⟩

/-! ## Art. 49 — Indeducibilità -/

/-- @fonte tu_tributi_minori 49 1
The taxes of artt. 42, 43, 46 «non e' deducibile» for income taxes and IRAP. -/
def quotaDeducibileITF (_imposta : Euro) : Euro := 0

end LeanLeggi.Codice.TributiMinori
