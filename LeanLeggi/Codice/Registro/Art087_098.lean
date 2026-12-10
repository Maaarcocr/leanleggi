import LeanLeggi.Codice.Registro.Art071_086
/-!
# TU imposta di registro, Parte III: imposta sulle successioni e donazioni
(artt. 87–98: oggetto, territorialità, esclusioni, trust, soggetti, aliquote,
base imponibile, attivo ereditario)
-/
namespace LeanLeggi.Codice.Registro
open LeanLeggi.Codice

/-! ## Art. 87 — Oggetto dell'imposta -/

/-- Kinds of transfer relevant to the succession and gift tax. -/
inductive TrasferimentoGratuito
  | successione | donazione | altroTitoloGratuito | daTrustOVincolo
  /-- c. 2 -/
  | costituzioneDirittoRealeGodimento | rinunziaDiritto | costituzioneRenditaPensione
  /-- c. 3 -/
  | possessoTemporaneoAssente | mortePresunta | donazionePresuntaArt30
  /-- c. 4: artt. 742, 770 c. 2, 783 c.c. (customary gifts, modest gifts, etc.) -/
  | liberalitaEsclusaCodiceCivile
  /-- c. 5: indirect gift linked to an act on immovable rights or a business
  taxed at proportional registration tax or IVA -/
  | liberalitaCollegataAttoTassato
  /-- c. 5: other indirect gift resulting from acts subject to registration -/
  | liberalitaIndiretta
  deriving DecidableEq, Repr

/-- @fonte tu_registro 87 1
The tax applies to transfers on death, by gift or free title, including from
trusts and other destination constraints. -/
def soggettoSuccessioniDonazioni : TrasferimentoGratuito → Bool
  | .liberalitaEsclusaCodiceCivile | .liberalitaCollegataAttoTassato => false
  | _ => true

/-- @fonte tu_registro 87 2
Transfers include creation of real rights of enjoyment, waiver of real or
credit rights, and creation of annuities or pensions. -/
theorem c2Soggetti : soggettoSuccessioniDonazioni .costituzioneDirittoRealeGodimento
    && soggettoSuccessioniDonazioni .rinunziaDiritto
    && soggettoSuccessioniDonazioni .costituzioneRenditaPensione = true := rfl

/-- @fonte tu_registro 87 3
Also on temporary possession of an absent person's goods, presumed death and
the art. 30 presumed gift. -/
theorem c3Soggetti : soggettoSuccessioniDonazioni .possessoTemporaneoAssente
    && soggettoSuccessioniDonazioni .mortePresunta
    && soggettoSuccessioniDonazioni .donazionePresuntaArt30 = true := rfl

/-- @fonte tu_registro 87 4
Not applied to gifts under artt. 742, 770 c. 2 and 783 c.c. -/
theorem c4Esclusi : soggettoSuccessioniDonazioni .liberalitaEsclusaCodiceCivile = false := rfl

/-- @fonte tu_registro 87 5
Indirect gifts from registrable acts are taxed, but not gifts linked to acts
transferring or creating immovable rights or transferring businesses that
bear proportional registration tax or IVA. -/
def liberalitaIndirettaTassata (collegataAttoImmobiliareOAzienda registroProporzionaleOIva : Bool) : Bool :=
  !(collegataAttoImmobiliareOAzienda && registroProporzionaleOIva)

/-! ## Art. 88 — Territorialità -/

/-- Where a good is deemed to exist (art. 88 cc. 4–5). -/
inductive BeneTerritorio
  /-- a) registered in Italian public registers (and related real rights) -/
  | a_registroPubblicoItalia
  /-- b) shares/quotas of entities with legal seat, administration or main object in Italy -/
  | b_partecipazioneEnteItaliano
  /-- c) bonds issued by the State or by b) entities -/
  | c_obbligazioniStatoOEnteItaliano
  /-- d) documents of title for goods in Italy -/
  | d_titoliMerciInItalia
  /-- e) credits, bills and cheques with resident debtor, drawee or issuer -/
  | e_creditoDebitoreResidente
  /-- f) credits secured on goods in Italy, up to their value -/
  | f_creditoGarantito (valoreGaranzia : Euro)
  /-- g) goods in transit abroad to Italy or under temporary export -/
  | g_viaggiantiVersoItaliaOEsportazioneTemporanea
  /-- c. 5: goods in transit abroad or under temporary import -/
  | viaggiantiVersoEsteroOImportazioneTemporanea
  /-- otherwise: physical location -/
  | altro (inItalia : Bool)

/-- @fonte tu_registro 88 4
«si considerano in ogni caso esistenti nello Stato» a)–g); returns the value
of the good deemed in Italy. -/
def valoreEsistenteInItalia (valore : Euro) : BeneTerritorio → Euro
  | .f_creditoGarantito g => min valore g
  | .viaggiantiVersoEsteroOImportazioneTemporanea => 0
  | .altro b => if b then valore else 0
  | _ => valore

/-- @fonte tu_registro 88 5
Goods in transit abroad or under temporary import are not in Italy. -/
theorem viaggiantiEsclusi (v : Euro) : valoreEsistenteInItalia v .viaggiantiVersoEsteroOImportazioneTemporanea = 0 := rfl

/-- @fonte tu_registro 88 1
«L'imposta e' dovuta in relazione a tutti i beni e diritti trasferiti,
ancorche' esistenti all'estero.» -/
def baseTerritoriale (residente : Bool) (beni : List (Euro × BeneTerritorio)) : Euro :=
  (beni.map fun (v, t) => if residente then v else valoreEsistenteInItalia v t).foldl (· + ·) 0

/-- @fonte tu_registro 88 2
If the deceased or donor was not resident at the opening of the succession or
the gift, only goods and rights in Italy are taxed (the `residente = false`
branch of `baseTerritoriale`). -/
theorem nonResidenteSoloItalia (v : Euro) :
    baseTerritoriale false [(v, .altro false)] = 0 := by simp [baseTerritoriale, valoreEsistenteInItalia]

/-- @fonte tu_registro 88 3
Trusts: all goods transferred to beneficiaries if the settlor was resident at
the segregation; otherwise only goods in Italy. -/
def baseTrustTerritoriale (disponenteResidenteAllaSeparazione : Bool) (beni : List (Euro × BeneTerritorio)) : Euro :=
  baseTerritoriale disponenteResidenteAllaSeparazione beni

/-- @fonte tu_registro 88 6
Successions and gifts in periods covered by the option of TU redditi art. 246
(the new-resident flat-tax regime): only goods in Italy are taxed. -/
def baseConOpzioneArt246 (residente opzioneArt246 : Bool) (beni : List (Euro × BeneTerritorio)) : Euro :=
  baseTerritoriale (residente && !opzioneArt246) beni

/-! ## Art. 89 — Trasferimenti non soggetti -/

/-- Beneficiaries for art. 89. -/
inductive Beneficiario89
  | statoRegioneProvinciaComune
  /-- public bodies, recognized foundations or associations with exclusive aim
  of assistance, study, research, education, instruction or other public
  utility, and the foundations of L. 461/1998 -/
  | enteFinalitaEsclusive
  /-- other public bodies, recognized foundations or associations -/
  | altroEnte
  | partitoPolitico
  | altro
  deriving DecidableEq, Repr

/-- Where the entity was established (c. 4). -/
inductive Stabilimento | italia | ueSee | altroStato (reciprocita : Bool)
  deriving DecidableEq, Repr

def stabilimentoAmmesso : Stabilimento → Bool
  | .italia | .ueSee => true
  | .altroStato r => r

/-- @fonte tu_registro 89 1
Not taxed: transfers to the State, regions, provinces and municipalities, and
to public bodies, foundations or associations whose exclusive aim is
assistance, study, research, education, instruction or other public utility,
and to L. 461/1998 foundations. -/
def esenteArt89c1 (b : Beneficiario89) (s : Stabilimento) : Bool :=
  b == .statoRegioneProvinciaComune || (b == .enteFinalitaEsclusive && stabilimentoAmmesso s)

/-- @fonte tu_registro 89 2
Transfers to other public bodies, foundations or recognized associations are
not taxed «se sono stati disposti per le finalita' di cui allo stesso
comma». -/
def esenteArt89c2 (b : Beneficiario89) (s : Stabilimento) (finalitaComma1 : Bool) : Bool :=
  b == .altroEnte && stabilimentoAmmesso s && finalitaComma1

/-- @fonte tu_registro 89 3
In c. 2 cases the beneficiary must prove within five years of acceptance or
acquisition that it used the goods or proceeds for the stated aims; failing
that it pays the tax with legal interest from when it was due. Returns the
tax and whether interest is due. -/
def recuperoArt89c3 (impiegoDimostratoEntro5Anni : Bool) (imposta : Euro) : Euro × Bool :=
  if impiegoDimostratoEntro5Anni then (0, false) else (imposta, true)

/-- @fonte tu_registro 89 4
The article applies to entities established in EU/EEA states and, with
reciprocity, in all other states (see `stabilimentoAmmesso`). -/
theorem reciprocita : stabilimentoAmmesso (.altroStato false) = false := rfl

/-- @fonte tu_registro 89 5
«Non sono soggetti all'imposta i trasferimenti a favore di movimenti e partiti
politici.» -/
def esenteArt89c5 (b : Beneficiario89) : Bool := b == .partitoPolitico

/-- What is transferred to descendants or spouse, for art. 89 c. 6. -/
inductive OggettoPassaggio
  | azienda
  /-- shares of a TU redditi art. 82 c. 1 a) company; `controllo` = gives or
  completes control under art. 2359 c. 1 n. 1 c.c. -/
  | partecipazioneSocietaCapitali (controllo : Bool)
  | altreQuote
  deriving DecidableEq, Repr

/-- Facts for the art. 89 c. 6 exemption. -/
structure PassaggioGenerazionale where
  aDiscendentiOConiuge : Bool
  oggetto : OggettoPassaggio
  /-- company resident in Italy, EU/EEA or a state with adequate exchange of information -/
  societaAmmessa : Bool := true
  /-- commitment declared with the succession return, gift deed or family pact -/
  dichiarazioneImpegno : Bool
  /-- years the condition (activity, control, ownership) was actually kept -/
  anniMantenimento : Nat

/-- @fonte tu_registro 89 6
Transfers of businesses, shares and quotas to descendants and spouse (also by
family pact) are not taxed; for capital-company shares only those giving or
completing control; conditions kept «per un periodo non inferiore a cinque
anni» with a commitment declaration; on breach, loss of the benefit, ordinary
tax, the TU sanzioni art. 50-bis sanction and interest. Returns (exempt at
transfer, forfeited later). -/
def esenzionePassaggio (p : PassaggioGenerazionale) : Bool × Bool :=
  let oggettoOk := match p.oggetto with
    | .partecipazioneSocietaCapitali c => c
    | _ => true
  let iniziale := p.aDiscendentiOConiuge && oggettoOk && p.societaAmmessa && p.dichiarazioneImpegno
  (iniziale, iniziale && p.anniMantenimento < 5)

/-! ## Art. 90 — Trust e vincoli di destinazione -/

/-- @fonte tu_registro 90 1
Trusts matter where they cause gratuitous enrichment of beneficiaries; tax
applies at the transfer to beneficiaries; the beneficiary reports it under
art. 23 (term from the transfer); L. 112/2016 art. 6 is unaffected. Returns
the taxable event day, if any. -/
def eventoTrust (arricchimentoGratuito : Bool) (trasferimentoAlBeneficiario : Option Giorno) : Option Giorno :=
  if arricchimentoGratuito then trasferimentoAlBeneficiario else none

def scadenzaDenunciaTrust (trasferimento : Giorno) : Giorno := trasferimento + termineDenunciaEvento false


/-- @fonte tu_registro 90 3
Option to pay succession/gift and mortgage/cadastral taxes at each
contribution (or opening of succession) on the total value then; if the
beneficiary class cannot be determined, highest rate and no allowances; later
transfers to beneficiaries in the same class are then untaxed; no refund.
Returns (tax at contribution, tax at later distribution). -/
def opzioneTrust (opzione categoriaDeterminabile : Bool) (impostaConFranchigia impostaAliquotaMassima
    impostaAllaDistribuzione : Euro) (stessaCategoria : Bool) : Euro × Euro :=
  if !opzione then (0, impostaAllaDistribuzione)
  else
    let anticipata := if categoriaDeterminabile then impostaConFranchigia else impostaAliquotaMassima
    (anticipata, if stessaCategoria then 0 else impostaAllaDistribuzione)

/-- @fonte tu_registro 90 4
The article applies also to trusts already established on 1 January 2025;
implementing rules by the Agenzia director.
@parziale temporal scope only: the rule has no condition beyond applying to all trusts -/
def applicabileATrust (_istituitoPrimaDel2025 : Bool) : Bool := true

/-! ## Art. 91 — Soggetti passivi -/

/-- Liable persons. -/
inductive SoggettoPassivoSD | erede | legatario | donatario | beneficiarioLiberalita
  deriving DecidableEq, Repr

/-- @fonte tu_registro 91 1
Due by heirs and legatees (successions), donees (gifts) and beneficiaries
(other inter vivos gifts). -/
def soggettiPassivi : TrasferimentoGratuito → List SoggettoPassivoSD
  | .successione | .possessoTemporaneoAssente | .mortePresunta => [.erede, .legatario]
  | .donazione | .donazionePresuntaArt30 => [.donatario]
  | _ => [.beneficiarioLiberalita]

/-- Relationship with the deceased or donor. -/
inductive Rapporto
  | coniuge
  /-- includes children and parents born out of wedlock, their ascendants and
  descendants, adopters and adoptees, affilianti and affiliati (art. 91 cc. 2–3) -/
  | lineaRetta
  | fratelloSorella
  /-- other relatives up to the fourth degree -/
  | parente (grado : Nat)
  | affineLineaRetta
  | affineCollaterale (grado : Nat)
  | altro
  deriving DecidableEq, Repr

/-- Legal bond, before art. 91 cc. 2–3 reclassification. -/
inductive Legame91
  | genitoreFiglioFuoriMatrimonio | ascendenteDiscendenteFuoriMatrimonio
  | adottanteAdottato | affilianteAffiliato | altro
  deriving DecidableEq, Repr

/-- @fonte tu_registro 91 2
Treated as direct-line relatives: parents and children born out of wedlock,
their ascendants and descendants, adopters and adoptees. -/
def comeLineaRetta : Legame91 → Bool
  | .genitoreFiglioFuoriMatrimonio | .ascendenteDiscendenteFuoriMatrimonio | .adottanteAdottato => true
  | .affilianteAffiliato => true
  | .altro => false

/-- @fonte tu_registro 91 3
C. 2 applies also to affilianti and affiliati. -/
theorem affiliati : comeLineaRetta .affilianteAffiliato = true := rfl

/-! ## Art. 92 — Ufficio competente -/

/-- @fonte tu_registro 92 1
Successions: the office of the deceased's last residence; for residents
abroad, of the last residence in Italy; if unknown, Rome. -/
def ufficioSuccessione (ultimaResidenza ultimaResidenzaItalia : Option String) : String :=
  (ultimaResidenza <|> ultimaResidenzaItalia).getD "Roma"

/-- @fonte tu_registro 92 2
Gifts: competence as for registration tax (art. 9). -/
def ufficioDonazione (forma : FormaAtto) : Ufficio := ufficioCompetente forma

/-! ## Art. 93 — Aliquote per le successioni -/

/-- (rate, allowance per beneficiary) by relationship. -/
def aliquotaFranchigiaSuccessione : Rapporto → Aliquota × Euro
  | .coniuge | .lineaRetta => ((4, 100), 100000000)
  | .fratelloSorella => ((6, 100), 10000000)
  | .parente g => if g ≤ 4 then ((6, 100), 0) else ((8, 100), 0)
  | .affineLineaRetta => ((6, 100), 0)
  | .affineCollaterale g => if g ≤ 3 then ((6, 100), 0) else ((8, 100), 0)
  | .altro => ((8, 100), 0)

/-- @fonte tu_registro 93 1
On the net value devolved to each beneficiary: a) spouse and direct line 4 %
above 1,000,000 euro; b) siblings 6 % above 100,000 euro; c) other relatives
to the fourth degree and in-laws (direct line; collateral to the third) 6 %;
d) others 8 %. -/
def impostaSuccessioneLorda (r : Rapporto) (quotaNetta : Euro) (disabile : Bool) : Euro :=
  let (a, f) := aliquotaFranchigiaSuccessione r
  let f := if disabile then 150000000 else f
  applica (max 0 (quotaNetta - f)) a

/-- @fonte tu_registro 93 2
For a beneficiary with disability (L. 104/1992 art. 3 c. 3) the tax applies
only on the part above 1,500,000 euro. -/
theorem disabile (r : Rapporto) : impostaSuccessioneLorda r 150000000 true = 0 := by
  cases r <;> simp [impostaSuccessioneLorda, applica, aliquotaFranchigiaSuccessione] <;> split <;> decide

/-- @fonte tu_registro 93 3
On the tax so determined, the reductions and deductions of artt. 110–111
apply. -/
def impostaSuccessioneNetta (lorda riduzioniArt110 detrazioniArt111 : Euro) : Euro :=
  max 0 (lorda - riduzioniArt110 - detrazioniArt111)

/-- @fonte tu_registro 93 4
Until the estate is accepted by all, the heirs are the called persons who did
not renounce. -/
def eredi (chiamati rinuncianti : List String) (accettataDaTutti : Bool) (accettanti : List String) : List String :=
  if accettataDaTutti then accettanti else chiamati.filter (fun c => !rinuncianti.contains c)

theorem esempioConiuge : impostaSuccessioneLorda .coniuge 120000000 false = 800000 := by decide

/-- @fonte tu_registro 90 2
In the c. 1 cases the allowances and rates of artt. 93 and 133 apply «in base
al rapporto tra disponente e beneficiario», not between trustee and
beneficiary. Art. 133 repeats the art. 93 table (same rates and allowances),
so the tax on a distribution is `impostaSuccessioneLorda` computed on the
settlor–beneficiary relation. -/
def impostaTrustLorda (rapportoDisponenteBeneficiario : Rapporto) (_rapportoTrusteeBeneficiario : Rapporto)
    (valoreTrasferito : Euro) (disabile : Bool) : Euro :=
  impostaSuccessioneLorda rapportoDisponenteBeneficiario valoreTrasferito disabile

/-! ## Art. 94 — Base imponibile -/

/-- @fonte tu_registro 94 1
Net estate = value at opening of the assets (artt. 99–104) minus deductible
liabilities and charges other than those of art. 129 c. 3. -/
def valoreNettoAsse (attivo passivitaDeducibili oneri : Euro) : Euro := attivo - passivitaDeducibili - oneri

/-- @fonte tu_registro 94 2
Goodwill stays excluded in valuing businesses, shares and quotas. -/
def valoreSenzaAvviamento (valore avviamento : Euro) : Euro := valore - avviamento

/-- @fonte tu_registro 94 3
If the deceased debtor is in liquidazione giudiziale, only assets reaching heirs
and legatees after the procedure's closure count. -/
def attivoConLiquidazione (inLiquidazione : Bool) (attivo pervenutoDopoChiusura : Euro) : Euro :=
  if inLiquidazione then pervenutoDopoChiusura else attivo

/-- @fonte tu_registro 94 4
Estate or hereditary quotas net of legacies and charges; legacies net of their
charges. -/
def valoreQuotaErede (quota legati oneri : Euro) : Euro := quota - legati - oneri
def valoreLegato (legato oneri : Euro) : Euro := legato - oneri

/-! ## Art. 95 — Attivo ereditario -/

/-- @fonte tu_registro 95 1
Assets = all goods and rights in the succession except those excluded by artt.
88, 89, 97, 98. Each: (value, excluded). -/
def attivoEreditario (beni : List (Euro × Bool)) : Euro :=
  (beni.filter (fun b => !b.2)).foldl (fun s b => s + b.1) 0

/-- @fonte tu_registro 95 2
Money, jewels and furniture are deemed included «per un importo pari al 10
per cento del valore netto imponibile dell'asse», unless an analytic inventory
(c.p.c. artt. 769 ss.) shows a different amount. -/
def denaroGioielliMobilia (valoreNettoImponibile : Euro) (inventarioAnalitico : Option Euro) : Euro :=
  inventarioAnalitico.getD (pct valoreNettoImponibile 10 100)

/-- @fonte tu_registro 95 3
«Mobilia»: movables for the use or ornament of homes, including cultural goods
not under art. 98 protection. -/
def mobilia (destinatoAbitazione beneCulturaleTutelato : Bool) : Bool :=
  destinatoAbitazione && !beneCulturaleTutelato

/-! ## Art. 96 — Presunzione di appartenenza -/

/-- @fonte tu_registro 96 1
Deemed included: a) securities whose income was in the deceased's last tax
return (save art. 97 c. 1 b)); b) movables and bearer securities held by the
deceased or deposited in their name. -/
def presuntoNellAttivo (redditoInUltimaDichiarazione alienatoArt97b possedutoODepositato : Bool) : Bool :=
  (redditoInUltimaDichiarazione && !alienatoArt97b) || possedutoODepositato

/-- @fonte tu_registro 96 2
Joint deposits, safe-deposit contents, jointly held securities and credits
(incl. joint accounts): shares «si considerano uguali se non risultano
diversamente determinate». -/
def quotaDefunto (valore : Euro) (cointestatari : Nat) (quotaDeterminata : Option Euro) : Euro :=
  quotaDeterminata.getD (if cointestatari == 0 then valore else valore / cointestatari)

/-- @fonte tu_registro 96 3
Company holdings are included even if other partners have accrual or purchase
rights below the art. 101 c. 1 value; if those partners are heirs or legatees
the value is added to their share, otherwise it is a legacy to them. -/
inductive DestinazionePartecipazione | aggiuntaAQuota | legatoASoci | nessunPatto
  deriving DecidableEq, Repr

def destinazionePartecipazione (pattoAccrescimentoOAcquisto beneficiariEredi : Bool) : DestinazionePartecipazione :=
  if !pattoAccrescimentoOAcquisto then .nessunPatto
  else if beneficiariEredi then .aggiuntaAQuota else .legatoASoci

/-! ## Art. 97 — Beni esclusi -/

/-- Exclusions of art. 97 c. 1. -/
inductive Esclusione97
  | a_titolaritaPerdutaProvata | b_titoliAlienatiConAttoAutentico | c_indennitaArtt1751_2122
  | d_creditiContestati | e_creditiVersoPA | f_creditiCedutiAlloStato | g_beniCulturaliArt98
  | h_titoliDebitoPubblico | i_titoliStatoEAltriEsenti | l_veicoliPRA
  deriving DecidableEq, Repr

/-- @fonte tu_registro 97 1
«Non concorrono a formare l'attivo ereditario» a)–l); d) and e) only until
the credit is recognized (by court/settlement, or by the debtor
administration). -/
def esclusoArt97 (e : Esclusione97) (riconosciuto : Bool) : Bool :=
  match e with
  | .d_creditiContestati | .e_creditiVersoPA => !riconosciuto
  | _ => true

/-! ## Art. 98 — Beni culturali -/

/-- Facts on a protected cultural good. -/
structure BeneCulturale where
  tutelatoPrimaApertura : Bool
  obblighiAssolti : Bool
  /-- c. 4 events -/
  alienatoEntro5Anni : Bool := false
  tentataEsportazione : Bool := false
  mutamentoDestinazioneNonAutorizzato : Bool := false
  prelazioneNonConsentita : Bool := false

/-- @fonte tu_registro 98 1
Goods of art. 10 D.Lgs. 42/2004 are excluded if protected before the
succession opened and the conservation duties were met. -/
def esclusoBeneCulturale (b : BeneCulturale) : Bool :=
  b.tutelatoPrimaApertura && b.obblighiAssolti
    && !(b.alienatoEntro5Anni || b.tentataEsportazione || b.mutamentoDestinazioneNonAutorizzato
         || b.prelazioneNonConsentita)

/-- @fonte tu_registro 98 2
The heir files an inventory with the Ministry's local body, which declares for
each good compliance; the declaration is filed with the succession return or,
if no other goods, within its term. -/
def dichiarazioneMinisteroRichiesta (escluso : Bool) : Bool := escluso

/-- @fonte tu_registro 98 3
Against refusal, appeal to the Ministry (art. 16 D.Lgs. 42/2004); the
upholding decision is filed «entro trenta giorni dalla sua comunicazione» and
the office refunds the higher tax paid. -/
def rimborsoBeneCulturale (comunicazione deposito : Giorno) (maggioreImposta : Euro) : Euro :=
  if entro comunicazione 30 deposito then maggioreImposta else 0

/-- @fonte tu_registro 98 4
Sale within five years of the opening, attempted unauthorized export,
unauthorized change of use or failure to allow the State's pre-emption bring
the goods back into the estate; the term of art. 112 c. 4 or 5 runs from the
Ministry's communication (see `esclusoBeneCulturale`). -/
theorem decadenzaBeneCulturale (b : BeneCulturale) (h : b.alienatoEntro5Anni = true) :
    esclusoBeneCulturale b = false := by simp [esclusoBeneCulturale, h]

/-- @fonte tu_registro 98 5
In Sicily and the provinces of Trento and Bolzano the competent local bodies
perform these tasks. -/
def organoCompetente (siciliaTrentoBolzano : Bool) : String :=
  if siciliaTrentoBolzano then "organo regionale/provinciale" else "Ministero della cultura"

end LeanLeggi.Codice.Registro
