import LeanLeggi.Codice.Iva.Art158_168
/-!
# TU IVA (D.Lgs. 10/2026), artt. 169–171: interpretazione autentica e
coordinamento, abrogazioni, decorrenza

Art. 169 c. 1 is one comma with letters a)–eee); each letter is rendered by
its own declaration. Many letters close with «non si fa luogo a rimborsi»
and/or «ne' e' consentita la variazione di cui all'articolo 92»: those
effects are returned as `EffettiPregressi`.
-/
namespace LeanLeggi.Codice.Iva.ParteB
open LeanLeggi.Codice

/-- Effects on past periods of an interpretive rule. -/
structure EffettiPregressi where
  rimborsoAmmesso : Bool := false
  variazioneArt92Ammessa : Bool := false
  /-- earlier non-conforming conduct is saved («fatti salvi i comportamenti») -/
  comportamentiSalvi : Bool := false
  deriving DecidableEq, Repr

/-- @fonte tu_iva 169 1 a
«resta ferma l'applicazione della disciplina dei conferimenti delle societa'
che hanno optato per il regime speciale per le societa' di investimento
immobiliare quotate» (L. 296/2006 c. 119–141-bis). -/
def disciplinaConferimentiSIIQ (conferimentoASIIQ : Bool) : Option String :=
  if conferimentoASIIQ then some "L. 296/2006, art. 1, cc. 119-141-bis" else none

/-- @fonte tu_iva 169 1 b
Payments by public bodies for activities of art. 4 a)–c) D.M. 9 May 1989
(D.L. 408/1988) are not consideration for services nor subject to withholding;
no refunds. Returns (consideration, withholding, effects). -/
def versamentiEntiPubbliciDM1989 (attivitaArt4abc : Bool) : Bool × Bool × EffettiPregressi :=
  if attivitaArt4abc then (false, false, {}) else (true, true, { rimborsoAmmesso := true })

/-- @fonte tu_iva 169 1 c
Training for staffing agencies (art. 4 D.Lgs. 276/2003) by bodies financed by
the bilateral fund (art. 12 c. 4) is taxable; conduct before L. 207/2024 came
into force is saved absent final acts; no refunds. Returns (taxable, past
conduct saved). -/
def formazioneSomministrazione (finanziataFondoBilaterale : Bool) (effettuazione entrataL207 : Data)
    (attoDefinitivo : Bool) : Bool × Bool :=
  (finanziataFondoBilaterale, finanziataFondoBilaterale && decide (effettuazione < entrataL207) && !attoDefinitivo)

/-- @fonte tu_iva 169 1 d
Contributions of the Province of Bolzano (L.P. 13/1998 art. 87 c. 9) for
primary urbanisation and connections by assignees of subsidised-housing areas
are not relevant consideration. -/
def contributoBolzanoCorrispettivo (contributoArt87c9LP13 : Bool) : Bool := !contributoArt87c9LP13

/-- @fonte tu_iva 169 1 e
Transfers to municipalities of areas or urbanisation works in lieu of
urbanisation contributions or under subdivision agreements are not relevant
for IVA, «neppure agli effetti delle limitazioni del diritto alla detrazione». -/
def cessioneComuneRilevante (aScomputoOConvenzioneLottizzazione : Bool) : Bool := !aScomputoOConvenzioneLottizzazione

/-- Floating units of letter f). -/
inductive Galleggiante
  | antincendio | gruMobile | pontoneSollevamento | pontonePosatubiPosacavi | chiatta
  | ricercaSfruttamentoSuoloMarino | piattaformaAncorataIdrocarburi | altro
  deriving DecidableEq, Repr

/-- @fonte tu_iva 169 1 f
For art. 48, commercial ships include fire-fighting floats, mobile floating
cranes, lifting and pipe/cable-laying pontoons, barges and mobile or
submersible floats for seabed research and exploitation; no refunds nor
art. 92 variation; not for platforms anchored to the seabed for hydrocarbons. -/
def naveCommercialeArt48 : Galleggiante → Bool
  | .piattaformaAncorataIdrocarburi | .altro => false
  | _ => true

/-- Kinds of service in ports, airports, border stations. -/
inductive ServizioPortuale
  | funzionamentoManutenzione | movimentoBeni
  | rifacimentoAmpliamentoAmmodernamento | movimentoPersone | assistenzaMezzi | art49c1f
  | altro
  deriving DecidableEq, Repr

/-- @fonte tu_iva 169 1 g
Services in ports, airports, inland ports and border rail stations under art.
49 c. 1 g) include renovation, completion, extension, modernisation and
requalification of existing installations (even relocated within the area),
and, within those places, movement of persons, assistance to means of
transport and art. 49 c. 1 f) services, regardless of the goods' customs
destination. -/
def servizioArt49c1g (s : ServizioPortuale) (neiLuoghi : Bool) : Bool :=
  neiLuoghi && s != .altro

/-- @fonte tu_iva 169 1 h
Works in existing ports foreseen by the port plan (or its variants) or
qualified as technical-functional adjustments are extension/modernisation. -/
def operaPortualeQualificata (portoEsistente previstaPianoOAdeguamento : Bool) : Bool :=
  portoEsistente && previstaPianoOAdeguamento

/-- @fonte tu_iva 169 1 i
Services for mooring or movement of pleasure craft in ports are taxable from 1
January 1989 at the standard rate. Returns the rate (none = not taxable). -/
def aliquotaDiporto (effettuazione : Data) (aliquotaOrdinaria : Int) : Option Int :=
  if decide (Data.mk 1989 1 1 ≤ effettuazione) then some aliquotaOrdinaria else none

/-- @fonte tu_iva 169 1 l
Art. 31 applies to transport of vehicles accompanying passengers, accessory to
passenger transport taxed at 5% or 10% (Table A III 3, IV 112) and, until 31
December 2016, exempt under art. 37 c. 1 q). Returns the treatment of the
vehicle transport: same as the passenger transport. -/
def trasportoVeicoloAlSeguito {α : Type} (trattamentoTrasportoPersone : α) : α := trattamentoTrasportoPersone

/-- @fonte tu_iva 169 1 m
The exempt operations of art. 37 c. 1 c) are «in ogni caso prestazioni di
servizi». -/
def naturaArt37c1c : String := "prestazione di servizi"

/-- @fonte tu_iva 169 1 n
Art. 37 c. 1 v) covers board and lodging for university students by regional
right-to-study bodies; earlier divergent conduct saved until L. 96/2017;
no refund of tax wrongly charged nor recovery of tax wrongly deducted; the
deduction adjustment of art. 59 cc. 1–2 applies. -/
def vittoAlloggioStudentiEsente (enteRegionaleDirittoStudio : Bool) : Bool := enteRegionaleDirittoStudio

def effettiStudenti : EffettiPregressi := { comportamentiSalvi := true }

/-- @fonte tu_iva 169 1 o
Services closely linked to sport (incl. teaching and training) to people
practising sport, by non-profit bodies incl. amateur sports bodies (art. 6
D.Lgs. 36/2021), are exempt; teaching and training before L. 112/2023 fall
under art. 37 c. 1 v). -/
def sportEsente (strettamenteConnesso senzaFineDiLucro versoPraticanti : Bool) : Bool :=
  strettamenteConnesso && senzaFineDiLucro && versoPraticanti

/-- @fonte tu_iva 169 1 p
Charges of art. 9 c. 1 L. 392/1978 re-billed to the tenant are accessory to
the lease (art. 31), unless the services are, by nature, a specific business
of the landlord and the object of a separate contract. -/
def oneriAccessoriLocazione (attivitaSpecificaEContrattoAutonomo : Bool) : Bool := !attivitaSpecificaEContrattoAutonomo

/-- @fonte tu_iva 169 1 q
Reimbursements of wages and contributions actually borne by the staffing
agency (art. 33 c. 2 D.Lgs. 81/2015) are not in the art. 27 base; past
treatment stands, no refund or art. 92 variation. Returns the base. -/
def baseSomministrazione (corrispettivo rimborsoOneriEffettivi : Euro) : Euro := corrispettivo - rimborsoOneriEffettivi

/-- @fonte tu_iva 169 1 r
Contributions under art. 12 cc. 1–2 D.Lgs. 276/2003 follow letter q)
(outside the base). -/
def baseConContributiArt12 (corrispettivo contributi : Euro) : Euro := baseSomministrazione corrispettivo contributi

/-- @fonte tu_iva 169 1 s
In real-estate finance leases, IMU reimbursed to the lessor is not in the
art. 27 base. -/
def baseLeasingImmobiliare (canone imuRimborsata : Euro) : Euro := canone - imuRimborsata

/-- @fonte tu_iva 169 1 t
Services producing goods (art. 34 c. 3) include assembly, modification,
adaptation or finishing, also of semi-finished goods or parts. -/
def produzioneBeniArt34c3 (montaggioAssiemaggioModificaAdattamentoPerfezionamento : Bool) : Bool :=
  montaggioAssiemaggioModificaAdattamentoPerfezionamento

/-- @fonte tu_iva 169 1 u
Art. 37 c. 1 q) and Table A III 3, IV 112 apply also for tourist-recreational
purposes, whoever the provider, if only passenger transport (plus art. 31
accessories); not to mere vehicle rental. -/
def trasportoTuristicoAgevolato (soloTrasportoPersoneEAccessori meroNoleggio : Bool) : Bool :=
  soloTrasportoPersoneEAccessori && !meroNoleggio

/-- @fonte tu_iva 169 1 v
The art. 37 c. 1 q) exemption applies even if the carrier contracts with
someone other than the passenger. -/
def esenzioneTrasportoTerzoContraente (trasportoEsenteArt37c1q _contraenteDiversoDalViaggiatore : Bool) : Bool :=
  trasportoEsenteArt37c1q

/-- @fonte tu_iva 169 1 z
Repurchase agreements on securities or currency are a single financing service,
with base the difference between forward and spot price; past treatment stands. -/
def baseProntiControTermine (prezzoTermine prezzoPronti : Euro) : Euro := prezzoTermine - prezzoPronti

/-- @fonte tu_iva 169 1 aa
Services of the occupational physician (D.Lgs. 81/2008) are health services
of art. 37 c. 1 t). -/
def medicoCompetenteSanitario (prestazioneMedicoCompetente : Bool) : Bool := prestazioneMedicoCompetente

/-- @fonte tu_iva 169 1 bb
Art. 52 c. 1 b) includes water, energy, and housing-related supplies needed
for the bodies' institutional functions, also to their staff if the bodies
bear the cost; the bodies issue a specific attestation. -/
def agevolazioneArt52c1b (necessariaFunzioniIstituzionali oneriACaricoEnte attestazione : Bool) : Bool :=
  necessariaFunzioniIstituzionali && oneriACaricoEnte && attestazione

/-- @fonte tu_iva 169 1 cc
In art. 56 c. 2 «beni o servizi utilizzati per l'effettuazione di
manifestazioni a premio» means only the prizes. -/
def indetraibileManifestazioniPremio (premioMessoInPalio : Bool) : Bool := premioMessoInPalio

/-- @fonte tu_iva 169 1 dd
Training bodies receiving public contributions may deduct tax on goods and
services bought with them if used for taxable or deduction-giving operations. -/
def detrazioneFormazioneContributi (utilizzatiPerOperazioniConDetrazione : Bool) (imposta : Euro) : Euro :=
  if utilizzatiPerOperazioniConDetrazione then imposta else 0

/-- @fonte tu_iva 169 1 ee
The bodies of art. 60 c. 3 include State administrations. -/
def enteArt60c3 (amministrazioneStato altroEnteElencato : Bool) : Bool := amministrazioneStato || altroEnteElencato

/-- @fonte tu_iva 169 1 ff
The IVA rules on medical-device payback (art. 9 D.L. 34/2023) stay. -/
def disciplinaPayback (paybackDispositiviMedici : Bool) : Option String :=
  if paybackDispositiviMedici then some "art. 9 D.L. 34/2023" else none

/-- @fonte tu_iva 169 1 gg
Ordinary bakery products include crackers, rusks and products with the
ingredients of title III L. 580/1967, only dextrose and sucrose as sugars,
lawful industrial fats and oils, whole grains and seeds, oilseeds, common
herbs and spices; no refund nor art. 92 c. 2 variation. -/
def panetteriaOrdinaria (crackerOFetteBiscottate ingredientiL580 soloDestrosioSaccarosio : Bool) : Bool :=
  crackerOFetteBiscottate || (ingredientiL580 && soloDestrosioSaccarosio)

/-- @fonte tu_iva 169 1 hh
For art. 114 c. 2 a) the refund is due when the average rate on registered
operations (excluding depreciable goods) is lower than that on purchases and
imports (excluding depreciable goods and general expenses). Rates in basis
points. Note: no +10% margin here, unlike art. 114 c. 2 a). -/
def rimborsoAliquoteMedieHH (mediaOperazioni mediaAcquisti : Int) : Bool := mediaOperazioni < mediaAcquisti

/-- @fonte tu_iva 169 1 ii
For art. 139 c. 1 b) the return allowance applies also to subscription copies;
supporti integrativi are tapes, discs, videocassettes and similar sold at a
single price in one package with newspapers, books and periodicals, if the
support's cost ≤ three quarters of the retail price. -/
def supportoIntegrativoII (prezzoIndistintoUnicaConfezione : Bool) (costoSupporto prezzoPubblico : Euro) : Bool :=
  prezzoIndistintoUnicaConfezione && costoSupporto * 4 ≤ prezzoPubblico * 3

/-- Copies on which the flat return allowance is computed: delivered or
shipped, subscriptions included. -/
def copieBaseResa (consegnateOSpedite inAbbonamento : Int) : Int := consegnateOSpedite + inAbbonamento

/-- @fonte tu_iva 169 1 ll
Under art. 310 Dir. 2006/112 (as interpreted by the CJEU), art. 141 c. 3 means
that tax on third-party supplies to non-EU travel agencies for the travellers'
benefit is not refundable; refunds made before D.L. 69/2013 stand and sums
already recovered are not returned. -/
def rimborsabileAgenziaExtraUE (agenziaExtraUE : Bool) (giaRimborsatoPrimaDL69 : Bool) : Bool :=
  !agenziaExtraUE || giaRimborsatoPrimaDL69

/-- @fonte tu_iva 169 1 mm
For art. 141, intermediation services paid by commission are not «a diretto
vantaggio del cliente». -/
def aDirettoVantaggio (intermediazioneConProvvigione : Bool) (altrimenti : Bool) : Bool :=
  !intermediazioneConProvvigione && altrimenti

/-- @fonte tu_iva 169 1 nn
Art. 53 c. 5 g) services on goods delivered to the depositary are
introduction into the VAT warehouse without minimum stay or unloading, also in
adjacent spaces; storage and custody are deemed performed; on release for
consumption, if art. 53 c. 7 is complied with, tax is definitively paid. -/
def introduzioneDepositoIva (consegnataAlDepositario inDepositoOSpaziLimitrofi : Bool) : Bool :=
  consegnataAlDepositario && inDepositoOSpaziLimitrofi

def impostaDefinitivamenteAssolta (estrazioneConformeArt53c7 : Bool) : Bool := estrazioneConformeArt53c7

/-- @fonte tu_iva 169 1 oo
For Table A II 16, newspapers, news, agency dispatches, books and periodicals
are all publications with ISBN or ISSN, on any medium or electronically. -/
def pubblicazioneAgevolata (isbnOIssn : Bool) : Bool := isbnOIssn

/-- @fonte tu_iva 169 1 pp
Table A II 28 includes radio broadcasting for public transport and hire with
driver. -/
def radiodiffusioneTrasportoInclusa (perTrasportoPubblicoONoleggio : Bool) : Bool := perTrasportoPubblicoONoleggio

/-- @fonte tu_iva 169 1 qq
The 4% rate of Table A II 29 for company canteens applies also under
substitute-canteen contracts (incl. appalto) commissioned by employers. -/
def aliquotaMensaAziendale (commessaDaDatoreLavoro : Bool) : Option Int :=
  if commessaDaDatoreLavoro then some 4 else none

/-- @fonte tu_iva 169 1 rr
School meals by local authorities «nelle scuole di ogni ordine e grado, nonche'
nelle scuole materne e negli asili nido» fall in Table A II 29; past treatment
stands, no refund nor art. 92 variation. Returns (within Table A II 29,
past effects). -/
def mensaScolasticaEnteLocale (enteLocale scuolaDiOgniOrdineMaternaONido : Bool) : Bool × EffettiPregressi :=
  (enteLocale && scuolaDiOgniOrdineMaternaONido, {})

/-- @fonte tu_iva 169 1 ss
Food preparations of Table A IV 78 include ready dishes and meals cooked or
otherwise prepared for immediate consumption, home delivery or takeaway. -/
def preparazioneAlimentare (prontoPerConsumoConsegnaAsporto : Bool) : Bool := prontoPerConsumoConsegnaAsporto

/-- @fonte tu_iva 169 1 tt
The urbanisation-works rate (Table A IV 109) applies to cemetery buildings of
art. 56 D.P.R. 285/1990, burial structures and cemetery areas; concessions of
areas, niches and burial structures are not commercial; past treatment stands.
Returns (reduced rate applies, commercial). -/
def cimiteri (immobileArt56DPR285 concessione : Bool) : Bool × Bool :=
  (immobileArt56DPR285, !concessione)

/-- @fonte tu_iva 169 1 uu
Table A IV 112 passenger transport includes local public transport under
service contracts (art. 19 D.Lgs. 422/1997) and infrastructure management
(art. 11 D.Lgs. 112/2015), even by separate entities; no recovery or refund. -/
def trasportoPubblicoLocaleIncluso (contrattoServizioOGestioneInfrastruttura : Bool) : Bool :=
  contrattoServizioOGestioneInfrastruttura

/-- @fonte tu_iva 169 1 vv
Table A IV 97 (10%) includes medical devices based on substances used for
treatment, prevention or medical/veterinary care, heading 3004 CN. -/
def aliquotaDispositiviMedici (voceNC : Nat) : Option Int := if voceNC == 3004 then some 10 else none

/-- @fonte tu_iva 169 1 zz
Table A IV 121 and D.M. 29 Dec 1999: significant goods are identified by
functional autonomy; their value is the contractual one, including materials
and labour, not below their purchase price; the invoice names the service and
the significant goods; prior conduct saved until L. 205/2017; no refund.
Returns the value to use for the significant good. -/
def valoreBeneSignificativo (valoreContrattuale prezzoAcquisto : Euro) : Euro := max valoreContrattuale prezzoAcquisto

def fatturaRecuperoConforme (indicaServizio indicaBeniSignificativi : Bool) : Bool := indicaServizio && indicaBeniSignificativi

/-- @fonte tu_iva 169 1 aaa
Art. 5 cc. 2–3 L. 413/1991 (flat-rate IVA for agritourism, L. 96/2006) stays. -/
def regimeAgriturismo (agriturismo : Bool) : Option String :=
  if agriturismo then some "art. 5, commi 2 e 3, L. 413/1991" else none

/-- @fonte tu_iva 169 1 bbb
Art. 5 c. 15-quater D.L. 146/2021 stays, applying from the term of art. 1
c. 683 L. 234/2021 (input). -/
def regimeTerzoSettoreApplicabile (data decorrenzaL234 : Data) : Bool := decide (decorrenzaL234 ≤ data)

/-- @fonte tu_iva 169 1 ccc
Until then, amateur sports associations and companies may apply art. 3 c. 4;
conduct before 10 August 2024 saved. -/
def art3c4PerSportivi (data decorrenzaL234 : Data) (asdOSsd : Bool) : Bool :=
  asdOSsd && !regimeTerzoSettoreApplicabile data decorrenzaL234

def comportamentoSportiviSalvo (data : Data) : Bool := decide (data < Data.mk 2024 8 10)

/-- @fonte tu_iva 169 1 ddd
Until then, Table A III 6 applies only if the services are not among those of
art. 3 c. 4 (also considering art. 90 c. 1 L. 289/2002). -/
def tabellaAIII6Applicabile (data decorrenzaL234 : Data) (rientraArt3c4 : Bool) : Bool :=
  regimeTerzoSettoreApplicabile data decorrenzaL234 || !rientraArt3c4

/-- @fonte tu_iva 169 1 eee
For art. 27 c. 2 d), art. 1 c. 2 D.L. 38/2026 stays. -/
def riferimentoArt27c2d : String := "art. 1, c. 2, D.L. 38/2026"

/-! ## Art. 170 — Abrogazioni -/

/-- @fonte tu_iva 170 3
«Salvo che sia diversamente previsto dal presente testo unico e fuori dei casi
di abrogazione per incompatibilita', quando leggi, regolamenti, decreti, o
altre norme o provvedimenti, fanno riferimento a disposizioni espressamente
abrogate dal comma 1, il riferimento si intende alle corrispondenti
disposizioni del presente testo unico». `corrispondente` is the TU provision
that reproduces the repealed one (from each article's sources), if any.
Returns the provision the reference is read as. -/
def riferimentoEffettivo {α : Type} (diversamentePrevisto abrogazionePerIncompatibilita
    abrogataEspressamenteC1 : Bool) (originale : α) (corrispondente : Option α) : α :=
  if !diversamentePrevisto && !abrogazionePerIncompatibilita && abrogataEspressamenteC1 then
    corrispondente.getD originale
  else originale

/-! ## Art. 171 — Decorrenza -/

/-- @fonte tu_iva 171 1
«Le disposizioni del presente testo unico si applicano a decorrere dal 1°
gennaio 2027.» -/
def testoUnicoApplicabile (d : Data) : Bool := decide (Data.mk 2027 1 1 ≤ d)

/-- @fonte tu_iva 170 1
The repeals of c. 1 take effect «a decorrere dalla data indicata
dall'articolo 171». Returns whether a provision listed in c. 1 is still in
force on `d`.
@parziale the list a)–oooo) of repealed provisions is not enumerated -/
def disposizioneAbrogataInVigore (d : Data) : Bool := !testoUnicoApplicabile d

/-!
@nonnormativo tu_iva 170 2 confirmation of earlier repeals (IGE and other pre-1973 taxes)
-/

theorem es171 : testoUnicoApplicabile ⟨2026, 12, 31⟩ = false ∧ testoUnicoApplicabile ⟨2027, 1, 1⟩ = true := by decide

theorem es169 : supportoIntegrativoII true 750 1000 = true := by decide
theorem es169b : baseProntiControTermine 10500 10000 = 500 := by decide

end LeanLeggi.Codice.Iva.ParteB
