import LeanLeggi.Codice.ImposteRedditi.VocabolarioB
import LeanLeggi.Codice.ImposteRedditi.Art094_100
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), IRES: artt. 109–110
Social-purpose charges, losses and capital losses.
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteB
open LeanLeggi.Codice

/-! ## Art. 109 — Oneri di utilità sociale -/
namespace A109

/-- @fonte tu_imposte_redditi 109 1
Voluntary spending on works or services for employees (education, training,
recreation, welfare, health, worship) is deductible «per un ammontare
complessivo non superiore al 5 per mille dell'ammontare delle spese per
prestazioni di lavoro dipendente risultante dalla dichiarazione». -/
def utilitaSociale (spese costoLavoroDichiarato : Euro) : Euro := min spese (pct costoLavoroDichiarato 5 1000)

/-- The deductible gifts and charges of art. 109 c. 2. -/
inductive Erogazione
  /-- a) to legal persons pursuing only c. 1 aims or research, and art. 10 c. 1 m) -/
  | a_finalitaSocialiRicerca
  /-- b) to research legal persons based in the Mezzogiorno -/
  | b_ricercaMezzogiorno
  /-- c) to community radio broadcasters -/
  | c_radioComunitarie
  /-- d) mandatory upkeep of listed cultural goods, with the conditions -/
  | d_beniVincolati (obbligatoriaOCertificata violazioni : Bool)
  /-- e) gifts for cultural goods, exhibitions, studies (authorised) -/
  | e_beniCulturali
  /-- f) gifts to entertainment bodies -/
  | f_spettacolo
  /-- g) humanitarian initiatives in non-OECD countries -/
  | g_umanitarieExtraOcse
  /-- h) permanent employees lent to non-commercial Third-sector bodies -/
  | h_lavoratoriTerzoSettore
  /-- i) culture and entertainment programmes (ministerial list) -/
  | i_programmiCulturali
  /-- l) State and municipalities hit by earthquakes or calamities -/
  | l_eventiSismici
  /-- m) parks and nature reserves -/
  | m_parchi
  /-- n) health research programmes authorised by decree; `quotaDecreto`
  is the amount the decree allows for the giver -/
  | n_ricercaSanitaria (quotaDecreto : Euro)
  /-- o) schools and ITS, paid by traceable means -/
  | o_scuole (tracciabile : Bool)
  /-- p) sums paid to compulsory consortia funds and used for their aims -/
  | p_consorzi (usatoPerScopi : Bool)
  /-- q) gifts for calamity victims through foundations, committees, entities -/
  | q_calamita

/-- Deductible amount of one item of c. 2, given the declared business income
(`reddito`), the taxable income (`imponibile`) and the declared labour cost.
@fonte tu_imposte_redditi 109 2 a
«per un ammontare complessivamente non superiore al 2 per cento del reddito
d'impresa dichiarato»
@fonte tu_imposte_redditi 109 2 b
same 2 % cap
@fonte tu_imposte_redditi 109 2 c
«non superiore all'1 per cento del reddito imponibile»
@fonte tu_imposte_redditi 109 2 d
costs «nella misura effettivamente rimasta a carico»; when not mandatory,
needs the Soprintendenza certificate; lost on unauthorised change of use,
pre-emption breaches or attempted export
@fonte tu_imposte_redditi 109 2 e
full deduction (authorised exhibitions and studies; unused gifts go to the
State)
@fonte tu_imposte_redditi 109 2 f
«per importo non superiore al 2 per cento del reddito d'impresa dichiarato»
@fonte tu_imposte_redditi 109 2 g
«per importo non superiore a euro 30.000 o al 2 per cento del reddito
d'impresa dichiarato» (the greater of the two)
@fonte tu_imposte_redditi 109 2 h
«nel limite del cinque per mille dell'ammontare complessivo delle spese per
prestazioni di lavoro dipendente»
@fonte tu_imposte_redditi 109 2 i
full deduction (beneficiaries and quotas set by ministerial decree)
@fonte tu_imposte_redditi 109 2 l
full deduction
@fonte tu_imposte_redditi 109 2 m
full deduction
@fonte tu_imposte_redditi 109 2 n
up to the amount the decree assigns to the giver
@fonte tu_imposte_redditi 109 2 o
«nel limite del 2 per cento del reddito d'impresa dichiarato e comunque nella
misura massima di euro 70.000 annui», only if paid by bank, post office or
traceable means
@fonte tu_imposte_redditi 109 2 p
«indipendentemente dal trattamento contabile», if used for the consortium's
aims
@fonte tu_imposte_redditi 109 2 q
full deduction -/
def deducibile (e : Erogazione) (importo reddito imponibile costoLavoro : Euro) : Euro :=
  let r := max 0 reddito
  match e with
  | .a_finalitaSocialiRicerca | .b_ricercaMezzogiorno | .f_spettacolo => min importo (pct r 2 100)
  | .c_radioComunitarie => min importo (pct (max 0 imponibile) 1 100)
  | .d_beniVincolati ok viol => if ok && !viol then importo else 0
  | .g_umanitarieExtraOcse => min importo (max 3000000 (pct r 2 100))
  | .h_lavoratoriTerzoSettore => min importo (pct costoLavoro 5 1000)
  | .n_ricercaSanitaria q => min importo q
  | .o_scuole t => if t then min importo (min (pct r 2 100) 7000000) else 0
  | .p_consorzi u => if u then importo else 0
  | .e_beniCulturali | .i_programmiCulturali | .l_eventiSismici | .m_parchi | .q_calamita => importo

theorem scuole_tetto : deducibile (.o_scuole true) 9000000 1000000000 0 0 = 7000000 := by decide

/-- @fonte tu_imposte_redditi 109 2 i
@fonte tu_imposte_redditi 109 2 m
If total gifts exceed the budgeted sum, each beneficiary that received more
than its quota «versa all'entrata dello Stato un importo pari al 37 per cento
della differenza». -/
def versamentoEccedenza (ricevuto quotaAssegnata : Euro) (sommaSuperata : Bool) : Euro :=
  if sommaSuperata then pct (max 0 (ricevuto - quotaAssegnata)) 37 100 else 0

/-- @fonte tu_imposte_redditi 109 2 e
Gifts not fully used within the (once-extendable) terms, or used otherwise,
«affluiscono, nella loro totalita', all'entrata dello Stato».
@fonte tu_imposte_redditi 109 2 f
Same for entertainment gifts not used «entro il termine di due anni dalla
data del ricevimento». Returns the amount due to the State. -/
def erogazioneNonUtilizzata (ricevuto : Euro) (utilizzataConformeNeiTermini : Bool) : Euro :=
  if utilizzataConformeNeiTermini then 0 else ricevuto

/-- @fonte tu_imposte_redditi 109 2 d
The Soprintendenza notifies the violations; «dalla data di ricevimento della
comunicazione inizia a decorrere il termine per la rettifica». -/
def decorrenzaRettifica (dataRicevimentoComunicazione : Giorno) : Giorno := dataRicevimentoComunicazione

/-- @fonte tu_imposte_redditi 109 2 q
«Non si considerano destinati a finalita' estranee all'esercizio dell'impresa
ai sensi degli articoli 94, comma 2, e 95, comma 1, lettera c), i beni ceduti
gratuitamente ai sensi della presente lettera» (free transfers for the
populations hit by public calamities or other extraordinary events, also
abroad, through foundations, associations, committees and entities). -/
def nonEstraneo (cessioneGratuitaPerCalamitaTramiteEnti : Bool) : Bool :=
  cessioneGratuitaPerCalamitaTramiteEnti

/-- Recipients named in art. 109 c. 6. -/
inductive Destinatario
  | enteLocale | istitutoPrevenzionePena | istituzioneScolastica | orfanotrofio | enteReligioso | altro
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi 109 6
«I prodotti editoriali e le dotazioni informatiche non piu' commercializzati o
non idonei alla commercializzazione, ceduti gratuitamente agli enti locali,
agli istituti di prevenzione e pena, alle istituzioni scolastiche, agli
orfanotrofi ed enti religiosi, sono considerati distrutti agli effetti
dell'imposta sul valore aggiunto e non si considerano destinati a finalita'
estranee all'esercizio dell'impresa ai sensi dell'articolo 94, comma 2 … e
dell'articolo 95, comma 1, lettera c)». Returns whether the rule applies (both
effects follow together). -/
def cessioneProdottiEditorialiInformatici (editorialeOInformatico nonPiuCommercializzatoONonIdoneo
    gratuita : Bool) (d : Destinatario) : Bool :=
  editorialeOInformatico && nonPiuCommercializzatoONonIdoneo && gratuita && d != .altro

/-- @fonte tu_imposte_redditi 109 3
Cash gifts «di enti o di istituzioni pubbliche, di fondazioni o di associazioni
legalmente riconosciute, effettuate per il pagamento delle spese di difesa dei
soggetti ammessi al patrocinio a spese dello Stato»: «non si applica il limite
di cui al comma 1, anche quando il soggetto erogatore non abbia le finalita'
statutarie istituzionali di cui al medesimo comma 1». Otherwise the c. 1
ceiling (5 per mille of labour cost) applies. -/
def patrocinio (erogatoreAmmesso inDenaro perSpeseDifesaPatrocinio : Bool)
    (importo costoLavoroDichiarato : Euro) : Euro :=
  if erogatoreAmmesso && inDenaro && perSpeseDifesaPatrocinio then importo
  else utilitaSociale importo costoLavoroDichiarato

/-- @fonte tu_imposte_redditi 109 4
«Le erogazioni liberali diverse da quelle considerate nei commi da 1 a 3 e
nell'articolo 104, comma 1, non sono ammesse in deduzione.» -/
def altraErogazione (_importo : Euro) : Euro := 0

/-- @fonte tu_imposte_redditi 109 5
From 2014, IRES credit of 26 % of gifts to registered political parties «per
importi compresi tra euro 30 e euro 30.000 annui», only for art. 82 c. 1 a),
b) subjects without public shareholding, not listed, not in a control
relation with such, not State concessionaires; up to the gross tax.
Returns the tax credit. -/
def detrazionePartiti (ammesso : Bool) (erogazioni impostaLorda : Euro) : Euro :=
  if ammesso && erogazioni ≥ 3000 then min impostaLorda (pct (min erogazioni 3000000) 26 100) else 0

/-- The subject requirements of c. 5. -/
def soggettoAmmessoPartiti (s : SoggettoIres) (partecipazionePubblica quotata gruppoConTali concessionaria : Bool) : Bool :=
  (s == .societaResidente || s == .enteCommerciale) && !partecipazionePubblica && !quotata &&
    !gruppoConTali && !concessionaria

end A109

/-!
@nonnormativo tu_imposte_redditi 109 7 pure delegation: «Con decreto del Ministro dell'Economia e delle finanze … sono stabilite le disposizioni di attuazione del presente articolo»
-/

/-! ## Art. 110 — Minusvalenze, sopravvenienze passive e perdite -/
namespace A110

/-- @fonte tu_imposte_redditi 110 1
Capital losses on business assets other than art. 94 c. 1 and art. 96 goods,
computed like gains, are deductible if realised under art. 95 c. 1 a), b) and
c. 2 (sale for consideration, damages) — not on assignment to members. -/
def minusvalenzaDeducibile (beneArt94 beneArt96 : Bool) (r : A95.Realizzo) (minus : Euro) : Euro :=
  if !beneArt94 && !beneArt96 && (r == .a_cessioneOnerosa || r == .b_risarcimento) then minus else 0

/-- @fonte tu_imposte_redditi 110 2
Losses over five million euro on financial-fixed-asset holdings (also via
several sales) since the period at 25.9.2002 must be communicated to the
Agenzia for the anti-abuse check of art. 10-bis l. 212/2000.
@fonte tu_imposte_redditi 110 3
Not for IAS adopters from the period after 31.12.2007. -/
def obbligoComunicazione500 (minusvalenzeComplessive : Euro) (ias : Bool) : Bool :=
  !ias && minusvalenzeComplessive > 500000000

/-- @fonte tu_imposte_redditi 110 4
Losses and negative differences of art. 118 cc. 4–6 «di ammontare superiore a
euro 50.000» on listed shares or securities must also be communicated. -/
def obbligoComunicazione50 (minusvalenze : Euro) : Bool := minusvalenze > 5000000

/-- @fonte tu_imposte_redditi 110 5
Financial-fixed-asset securities of art. 94 c), d), e) are valued under art.
103; for e) ones, losses are deductible only if realised under art. 95.
@fonte tu_imposte_redditi 110 6
IAS adopters: c), d) instruments that are fixed assets under art. 94 c. 4 are
valued under art. 119 c. 2. Returns the deductible write-down/loss. -/
def svalutazioneImmobilizzazioni (letteraE ias realizzata : Bool) (valoreArt103 valoreArt119c2 : Euro) : Euro :=
  if ias && !letteraE then valoreArt119c2
  else if letteraE then (if realizzata then valoreArt103 else 0)
  else valoreArt103

/-- @fonte tu_imposte_redditi 110 7
For holdings in subsidiaries or associates booked under art. 2426 n. 4 c.c.,
«non e' deducibile, anche a titolo di ammortamento, la parte del costo di
acquisto eccedente» the pro-rata net equity of the last accounts. -/
def costoDeducibilePartecipazione (costo frazionePatrimonioNetto : Euro) : Euro := min costo frazionePatrimonioNetto

/-- @fonte tu_imposte_redditi 110 8
Contingent losses: non-receipt of revenues taxed earlier, costs against
revenues taxed earlier, and «la sopravvenuta insussistenza di attivita'
iscritte in bilancio … diverse da quelle di cui all'articolo 96». -/
def sopravvenienzaPassiva (ricaviNonConseguiti speseAFronte insussistenzaAttivita : Euro) : Euro :=
  ricaviNonConseguiti + speseAFronte + insussistenzaAttivita

/-- Facts about a bad debt. -/
structure Credito where
  importo : Euro
  /-- «elementi certi e precisi» proved otherwise -/
  elementiCertiPrecisi : Bool
  /-- debtor in insolvency proceedings, art. 57/56 CCII agreements or
  equivalent foreign procedures (from the dates of c. 9) -/
  proceduraConcorsuale : Bool
  /-- months since the payment due date -/
  mesiDallaScadenza : Nat
  /-- large firm under art. 337 c. 2 TU adempimenti -/
  impresaRilevante : Bool
  prescritto : Bool
  /-- derecognised under accounting principles -/
  cancellatoDalBilancio : Bool

/-- @fonte tu_imposte_redditi 110 9
A credit is «di modesta entita'» up to 5,000 euro (large firms) or 2,500
(others); certain and precise elements exist when small and six months past
due, when time-barred, or on derecognition. -/
def modestaEntita (c : Credito) : Bool := c.importo ≤ (if c.impresaRilevante then 500000 else 250000)

/-- @fonte tu_imposte_redditi 110 9
Losses on assets (at unamortised cost) and on credits (other than art. 115
c. 3) are deductible «se risultano da elementi certi e precisi e in ogni caso
… se il debitore e' assoggettato a procedure concorsuali». -/
def perditaSuCreditiDeducibile (c : Credito) : Bool :=
  c.elementiCertiPrecisi || c.proceduraConcorsuale ||
    (modestaEntita c && c.mesiDallaScadenza ≥ 6) || c.prescritto || c.cancellatoDalBilancio

/-- @fonte tu_imposte_redditi 110 10
For small credits and debtors in procedures, the loss is deductible in the
period it is booked, even if later than when the conditions arose, provided
not later than the period in which the credit should have been derecognised.
-/
def periodoDeduzione (c : Credito) (periodoImputazione periodoCancellazioneDovuta : Nat) : Option Nat :=
  if (modestaEntita c || c.proceduraConcorsuale) && periodoImputazione ≤ periodoCancellazioneDovuta
  then some periodoImputazione else none

/-- @fonte tu_imposte_redditi 110 11
Losses passed through by snc and sas «sono utilizzabili solo in abbattimento
degli utili attribuiti per trasparenza dalla stessa societa'». Returns (used,
residual). -/
def perditaTrasparenza (perdita utiliStessaSocieta : Euro) : Euro × Euro :=
  let u := min perdita (max 0 utiliStessaSocieta); (u, perdita - u)

/-- @fonte tu_imposte_redditi 110 12
Capital contributions to those snc/sas and waivers of credits are not
deductible; they increase the cost of the holding (waivers within the credit's
tax value). Returns the new cost. -/
def costoPartecipazioneSocietaPersone (costo versamenti rinuncia valoreFiscaleCredito : Euro) : Euro :=
  costo + versamenti + min rinuncia valoreFiscaleCredito

end A110

end LeanLeggi.Codice.ImposteRedditi.ParteB
