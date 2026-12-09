import LeanLeggi.Codice.ImposteRedditi.VocabolarioB
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), IRES: artt. 157–163
Associations, loss of non-commercial status, foreign non-commercial entities,
double taxation, financial intermediaries, privileged regimes, AT1
instruments.
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteB
open LeanLeggi.Codice

/-! ## Art. 157 — Enti di tipo associativo -/
namespace A157

/-- Kind of association for cc. 3–7. -/
inductive Associazione
  | politica | sindacaleODiCategoria | religiosa | assistenziale | sportivaDilettantistica
  | strutturaPerifericaEnteNonEconomico
  /-- APS of art. 3 c. 6 e) l. 287/1991 with welfare aims recognised by the
  Interior Ministry (c. 5) -/
  | promozioneSocialeRiconosciuta
  /-- religious associations recognised by confessions with State agreements (c. 6) -/
  | religiosaConIntesa
  | altra
  deriving DecidableEq

/-- Activities excluded from the c. 3 relief by c. 4. -/
inductive Attivita
  | istituzionaleConCorrispettivo
  | cessionePubblicazioniAgliAssociati
  | cessioneBeniNuovi | somministrazionePasti | erogazioneUtenze | alberghiereTrasportoDeposito
  | serviziPortuali
  /-- c. 4 a) company shops and canteens -/
  | a_spacciMense
  /-- c. 4 b) tourist travel -/
  | b_viaggi
  /-- c. 4 c) commercial fairs -/
  | c_fiere
  /-- c. 4 d) advertising -/
  | d_pubblicita
  /-- c. 4 e) telecommunications and broadcasting -/
  | e_telecomunicazioni
  /-- c. 5: bar and food service at the institutional seat -/
  | barPressoSede
  /-- c. 7: union publications on collective agreements and labour assistance at cost -/
  | pubblicazioniContrattiAssistenzaLavoro
  deriving DecidableEq

/-- @fonte tu_imposte_redditi 157 1
Activities for members in line with institutional aims are not commercial;
membership fees «non concorrono a formare il reddito complessivo». -/
def quoteAssociative (_quote : Euro) : Euro := 0

/-- @fonte tu_imposte_redditi 157 2
Sales and services to members «verso pagamento di corrispettivi specifici»
(including extra fees tied to extra services) are commercial (save art. 151
c. 1 second period); they are business income if habitual, otherwise
«redditi diversi». -/
def categoriaCorrispettivo (abituale : Bool) : Categoria := if abituale then .impresa else .diversi

/-- @fonte tu_imposte_redditi 157 4 a
@fonte tu_imposte_redditi 157 4 b
@fonte tu_imposte_redditi 157 4 c
@fonte tu_imposte_redditi 157 4 d
@fonte tu_imposte_redditi 157 4 e
Activities always commercial notwithstanding c. 3. -/
def esclusaDalComma3 : Attivita → Bool
  | .istituzionaleConCorrispettivo | .cessionePubblicazioniAgliAssociati
  | .barPressoSede | .pubblicazioniContrattiAssistenzaLavoro => false
  | _ => true

/-- Statute clauses of c. 8 a)–f). -/
structure Statuto where
  /-- form: public deed or authenticated/registered private deed -/
  formaQualificata : Bool
  a_divietoDistribuzione : Bool
  b_devoluzione : Bool
  c_disciplinaUniforme : Bool
  d_rendiconto : Bool
  e_democraticita : Bool
  f_intrasmissibilita : Bool

/-- @fonte tu_imposte_redditi 157 8
The reliefs of cc. 3, 5, 6, 7 need statute clauses in qualified form:
@fonte tu_imposte_redditi 157 8 a
no distribution of profits or reserves;
@fonte tu_imposte_redditi 157 8 b
devolution of assets on dissolution to similar bodies;
@fonte tu_imposte_redditi 157 8 c
uniform membership, no temporary membership, adult voting rights;
@fonte tu_imposte_redditi 157 8 d
annual accounts;
@fonte tu_imposte_redditi 157 8 e
free elections, one member one vote, assembly sovereignty, publicity
(postal vote for national bodies with pre-1997 deeds);
@fonte tu_imposte_redditi 157 8 f
non-transferable, non-revaluable fees.
@fonte tu_imposte_redditi 157 9
c) and e) do not apply to religious associations with State agreements and to
political, union and trade associations. -/
def clausoleRispettate (a : Associazione) (s : Statuto) : Bool :=
  let esoneroCE := a == .religiosaConIntesa || a == .politica || a == .sindacaleODiCategoria
  s.formaQualificata && s.a_divietoDistribuzione && s.b_devoluzione && s.d_rendiconto &&
    s.f_intrasmissibilita && (esoneroCE || (s.c_disciplinaUniforme && s.e_democraticita))

/-- Facts on one supply. -/
structure Operazione where
  attivita : Attivita
  /-- to members, to associations of the same national/local organisation,
  their members, or card holders of the national organisation (c. 3) -/
  versoSoggettiComma3 : Bool
  /-- in direct pursuit of institutional aims -/
  dirittaAttuazione : Bool
  /-- c. 3: publications sold mainly to members -/
  pubblicazioniPrevalentementeAgliAssociati : Bool
  /-- c. 5: strictly complementary to institutional activity -/
  complementare : Bool
  /-- c. 7: fees not exceeding direct costs -/
  nonEccedeCosti : Bool

/-- @fonte tu_imposte_redditi 157 3
For political, union, religious, welfare, amateur-sports associations and
peripheral structures, institutional activities against specific fees to the
listed persons, and sales of own publications mainly to members, are not
commercial (c. 4 exceptions apart).
@fonte tu_imposte_redditi 157 5
Recognised APS: food and drink at the seat and tourist travel are not
commercial, if strictly complementary and to the c. 3 persons.
@fonte tu_imposte_redditi 157 6
Tourist travel by political, union, trade associations and religious ones with
agreements, to the c. 3 persons, is not commercial.
@fonte tu_imposte_redditi 157 7
Union publications on collective agreements and labour assistance, at cost,
are not commercial. Requires the c. 8 clauses. -/
def nonCommerciale (a : Associazione) (s : Statuto) (o : Operazione) : Bool :=
  clausoleRispettate a s &&
  match o.attivita with
  | .istituzionaleConCorrispettivo =>
      -- every listed kind is one of the c. 3 associations: recognised APS are
      -- «assistenziali» (c. 5: «finalita' assistenziali … riconosciute»), and
      -- associations recognised by confessions with agreements are «religiose»
      a != .altra && o.versoSoggettiComma3 && o.dirittaAttuazione
  | .cessionePubblicazioniAgliAssociati =>
      a != .altra && o.pubblicazioniPrevalentementeAgliAssociati
  | .barPressoSede => a == .promozioneSocialeRiconosciuta && o.complementare && o.versoSoggettiComma3
  | .b_viaggi =>
      ((a == .promozioneSocialeRiconosciuta && o.complementare) ||
        a == .politica || a == .sindacaleODiCategoria || a == .religiosaConIntesa) && o.versoSoggettiComma3
  | .pubblicazioniContrattiAssistenzaLavoro => a == .sindacaleODiCategoria && o.nonEccedeCosti
  | _ => false

end A157

/-! ## Art. 158 — Perdita della qualifica di ente non commerciale -/
namespace A158

/-- Parameters of c. 2 a)–d). -/
structure Parametri where
  immobilizzazioniCommerciali : Euro
  immobilizzazioniAltre : Euro
  ricaviCommerciali : Euro
  valoreNormaleIstituzionali : Euro
  redditiCommerciali : Euro
  entrateIstituzionali : Euro
  costiCommerciali : Euro
  costiAltri : Euro

/-- @fonte tu_imposte_redditi 158 2 a
prevailing commercial fixed assets net of depreciation;
@fonte tu_imposte_redditi 158 2 b
commercial revenues prevailing over normal value of institutional supplies;
@fonte tu_imposte_redditi 158 2 c
commercial income prevailing over institutional receipts (grants, gifts,
fees);
@fonte tu_imposte_redditi 158 2 d
prevailing commercial costs. Returns how many parameters point to
commerciality. -/
def indici (p : Parametri) : Nat :=
  ([decide (p.immobilizzazioniCommerciali > p.immobilizzazioniAltre),
    decide (p.ricaviCommerciali > p.valoreNormaleIstituzionali),
    decide (p.redditiCommerciali > p.entrateIstituzionali),
    decide (p.costiCommerciali > p.costiAltri)] : List Bool).countP id

/-- @fonte tu_imposte_redditi 158 1
Whatever the statute, the entity loses non-commercial status «qualora eserciti
prevalentemente attivita' commerciale per un intero periodo d'imposta»; the
c. 2 parameters are also considered.
@fonte tu_imposte_redditi 158 4
Not for recognised ecclesiastical entities and amateur sports associations.
@parziale c. 2 parameters are indices to be weighed; here the main test is the
prevailing commercial activity (input) -/
def perdeQualifica (prevalenzaCommercialeIntero ecclesiasticoOSportivo : Bool) : Bool :=
  !ecclesiasticoOSportivo && prevalenzaCommercialeIntero

/-- @fonte tu_imposte_redditi 158 3
The change takes effect from the period in which the conditions lapse; all
assets must be entered in the inventory (art. 21 TU adempimenti) «entro
sessanta giorni dall'inizio del periodo». Returns the inventory deadline. -/
def termineInventario (inizioPeriodo : Giorno) : Giorno := inizioPeriodo + 60

end A158

/-! ## Art. 159 — Enti non commerciali non residenti -/
namespace A159

/-- @fonte tu_imposte_redditi 159 1
Only Italian-source income (art. 25, c. 2), excluding exempt and finally
withheld.
@fonte tu_imposte_redditi 159 2
@fonte tu_imposte_redditi 159 3
Determined under Titolo I (PE business income: art. 150); art. 10 c. 1 a), m)
charges deducted if not deducted in business income; art. 155 c. 1 second
period (refunds taxed).
@fonte tu_imposte_redditi 159 5
Commercial activity through a PE: artt. 152 c. 5 and 150. -/
def redditoComplessivo (redditiItaliaNonEsentiNonRitenuti redditoPE oneriAm rimborsi : Euro)
    (oneriGiaDedottiImpresa : Bool) : Euro :=
  redditiItaliaNonEsentiNonRitenuti + redditoPE - (if oneriGiaDedottiImpresa then 0 else oneriAm) + rimborsi

/-- @fonte tu_imposte_redditi 159 4
19 % of art. 14 c. 1 a), q), r), s), t) charges, if not deductible in business
income; art. 156 c. 1 third period (refund recapture) applies. -/
def detrazione (impostaLorda oneri : Euro) (deducibiliImpresa : Bool) : Euro :=
  if deducibiliImpresa then 0 else min impostaLorda (pct oneri 19 100)

/-- Deductions of c. 6. -/
inductive Erogazione
  /-- a) gifts for environmental heritage (art. 136 c. 1 a), b) d.lgs. 42/2004) -/
  | a_patrimonioAmbientale
  /-- b) gifts to park and reserve bodies -/
  | b_parchi
  /-- c) maintenance of listed buildings by those obliged; `violazione` =
  change of use without the State authority's authorisation, or breach of the
  duties enabling the State's pre-emption (stated at the end of lettera a)) -/
  | c_manutenzioneVincolati (violazione : Bool)

/-- @fonte tu_imposte_redditi 159 6
«Sono altresi' deducibili»:
@fonte tu_imposte_redditi 159 6 a
environmental heritage gifts; the same lettera adds: «il mutamento di
destinazione degli immobili indicati alla lettera c) del presente comma, senza
la preventiva autorizzazione dell'autorita' statale competente, come pure il
mancato assolvimento degli obblighi di legge per consentire l'esercizio del
diritto di prelazione dello Stato sui beni immobili vincolati, determina la
indeducibilita' delle spese dal reddito» (terms for payment run from the
authority's notice);
@fonte tu_imposte_redditi 159 6 b
parks and reserves;
@fonte tu_imposte_redditi 159 6 c
maintenance of listed buildings, lost on those violations. -/
def deducibile (e : Erogazione) (importo : Euro) : Euro :=
  match e with
  | .c_manutenzioneVincolati v => if v then 0 else importo
  | .a_patrimonioAmbientale | .b_parchi => importo

/-- @fonte tu_imposte_redditi 159 7
State and regions supervise use of gifts to private bodies; the agreed terms
«possono essere prorogati una sola volta» for reasons not attributable to the
beneficiaries. -/
def prorogaAmmessa (proroghePrecedenti : Nat) (causaNonImputabile : Bool) : Bool :=
  proroghePrecedenti = 0 && causaNonImputabile

end A159

/-! ## Art. 160 — Divieto della doppia imposizione -/
namespace A160

/-- @fonte tu_imposte_redditi 160 1
«La stessa imposta non puo' essere applicata piu' volte in dipendenza dello
stesso presupposto, neppure nei confronti di soggetti diversi.» Given the
taxations of the same presupposto (subject, amount), at most one is allowed. -/
def ammessa (applicazioniStessoPresupposto : Nat) : Bool := applicazioniStessoPresupposto ≤ 1

end A160

/-! ## Art. 161 — Intermediari finanziari e società di partecipazione -/
namespace A161

/-- Balance-sheet data for the prevalence tests (last approved accounts). -/
structure Bilancio where
  partecipazioniIntermediariEImpegni : Euro
  attivoConImpegni : Euro
  partecipazioniAltriSoggetti : Euro
  attivo : Euro
  ricaviAttivitaNonPubblico : Euro
  ricaviTotali : Euro

/-- @fonte tu_imposte_redditi 161 2
Prevailing holding of financial intermediaries: holdings and related items
(incl. commitments and guarantees) «superiore al 50 per cento del totale
dell'attivo patrimoniale». -/
def prevalenzaFinanziaria (b : Bilancio) : Bool := 2 * b.partecipazioniIntermediariEImpegni > b.attivoConImpegni

/-- @fonte tu_imposte_redditi 161 3
Prevailing holding of other companies: holdings and related items over 50 %
of total assets. -/
def prevalenzaNonFinanziaria (b : Bilancio) : Bool := 2 * b.partecipazioniAltriSoggetti > b.attivo

/-- @fonte tu_imposte_redditi 161 3-bis
For c. 1 c) 2), prevalence when revenues from non-public financial activity
exceed 50 % of total revenues. -/
def prevalenzaNonPubblico (b : Bilancio) : Bool := 2 * b.ricaviAttivitaNonPubblico > b.ricaviTotali

inductive Qualifica | intermediario | partecipazioneFinanziaria | partecipazioneNonFinanziaria | altro
  deriving DecidableEq

/-- @fonte tu_imposte_redditi 161 1
Definitions for income taxes and IRAP:
@fonte tu_imposte_redditi 161 1 a
intermediaries: 1) art. 2 c. 1 c) d.lgs. 38/2005 subjects and PEs alike;
2) registered confidi; 3) microcredit operators; 4) holding companies of
intermediaries other than 1);
@fonte tu_imposte_redditi 161 1 b
financial holding companies: mainly holding intermediaries;
@fonte tu_imposte_redditi 161 1 c
non-financial holding companies: 1) mainly holding other companies; 2) mainly
carrying on non-public financial activities.
@parziale a) 4) and b) define the same activity; a) 4) is applied first (see
report) -/
def qualifica (soggettoD38OConfidiOMicrocredito : Bool) (b : Bilancio) : Qualifica :=
  if soggettoD38OConfidiOMicrocredito then .intermediario
  else if prevalenzaFinanziaria b then .intermediario
  else if prevalenzaNonFinanziaria b || prevalenzaNonPubblico b then .partecipazioneNonFinanziaria
  else .altro

end A161

/-! ## Art. 162 — Regimi fiscali privilegiati -/
namespace A162

/-- @fonte tu_imposte_redditi 162 1 a
Outside EU/EEA-with-exchange, a regime is privileged if the entity is
controlled (art. 186 c. 2) by an Italian resident and the art. 186 c. 4 a)
condition (low effective taxation) holds;
@fonte tu_imposte_redditi 162 1 b
without control, if the nominal rate «risulti inferiore al 50 per cento di
quello applicabile in Italia», counting special regimes not structurally
general that reduce it (if the special-regime activity prevails by revenues).
Rates in basis points. -/
def privilegiato (ueSeeConScambio controllato condizione186c4a : Bool)
    (aliquotaNominaleEsteraBp aliquotaItalianaBp : Int) : Bool :=
  !ueSeeConScambio &&
    (if controllato then condizione186c4a else 2 * aliquotaNominaleEsteraBp < aliquotaItalianaBp)

theorem soglia_nominale : privilegiato false false false 1100 2400 = true := by decide

/-- @fonte tu_imposte_redditi 162 2 a
The resident holder may prove the foreign entity carries on an effective
economic activity with staff, equipment, assets and premises;
@fonte tu_imposte_redditi 162 2 b
or that the holding does not localise income in privileged States.
@fonte tu_imposte_redditi 162 3
A ruling (art. 11 c. 1 e) l. 212/2000) may be requested. -/
inductive Esimente | a_attivitaEffettiva | b_nessunaLocalizzazione
  deriving DecidableEq

def esimenteProvata (provaA provaB : Bool) : List Esimente :=
  (if provaA then [.a_attivitaEffettiva] else []) ++ (if provaB then [.b_nessunaLocalizzazione] else [])

end A162

/-! ## Art. 163 — Strumenti finanziari emessi da soggetti vigilati -/
namespace A163

/-- @fonte tu_imposte_redditi 163 1
Returns on regulatory-capital instruments (not shares) issued by entities
supervised by Banca d'Italia or IVASS follow the regime of parte I, titolo II,
capo II, sezione IV TU versamenti; their remuneration «e' in ogni caso
deducibile» for the issuer (artt. 105 and 118 c. 15 still apply), for
instruments issued from 20.7.2011. -/
def remunerazioneDeducibile (vigilato emessoDal20Luglio2011 azioneOSimilare : Bool) : Bool :=
  vigilato && emessoDal20Luglio2011 && !azioneOSimilare

/-- Features of c. 3 a)–m). -/
structure Caratteristiche where
  a_emessiEVersati : Bool
  b_nonSottoscrittiDaGruppo20 : Bool
  c_nonFinanziatiDallEmittente : Bool
  d_rangoSubordinato : Bool
  e_nessunMiglioramentoGrado : Bool
  f_perpetuiSenzaIncentivi : Bool
  anniDallEmissioneMinimoRimborso : Nat
  h_opzioneSoloEmittente : Bool
  i_nessunaIndicazioneRimborso : Bool
  l_annullamentoDiscrezionale : Bool
  m_meccanismoAssorbimento : Bool

/-- @fonte tu_imposte_redditi 163 3 a
@fonte tu_imposte_redditi 163 3 b
@fonte tu_imposte_redditi 163 3 c
@fonte tu_imposte_redditi 163 3 d
@fonte tu_imposte_redditi 163 3 e
@fonte tu_imposte_redditi 163 3 f
@fonte tu_imposte_redditi 163 3 g
«non possono essere rimborsati o riacquistati … prima di cinque anni»
@fonte tu_imposte_redditi 163 3 h
@fonte tu_imposte_redditi 163 3 i
@fonte tu_imposte_redditi 163 3 l
@fonte tu_imposte_redditi 163 3 m -/
def requisiti (c : Caratteristiche) : Bool :=
  c.a_emessiEVersati && c.b_nonSottoscrittiDaGruppo20 && c.c_nonFinanziatiDallEmittente &&
  c.d_rangoSubordinato && c.e_nessunMiglioramentoGrado && c.f_perpetuiSenzaIncentivi &&
  c.anniDallEmissioneMinimoRimborso ≥ 5 && c.h_opzioneSoloEmittente && c.i_nessunaIndicazioneRimborso &&
  c.l_annullamentoDiscrezionale && c.m_meccanismoAssorbimento

/-- @fonte tu_imposte_redditi 163 2
Value changes from the contractual terms (write-down, conversion) of c. 3
instruments «non concorrono alla formazione del reddito imponibile» (IRES and
IRAP).
@fonte tu_imposte_redditi 163 4
Provided the issuer states the issue in the return of the issue period and
shows the excluded amounts separately.
@fonte tu_imposte_redditi 163 5
For instruments issued before the period at the entry into force of d.l.
34/2019, the disclosure is deemed made in the return for the period at
1.5.2019. Returns the taxable part of the value change. -/
def variazioneImponibile (c : Caratteristiche) (variazione : Euro) (indicatoInDichiarazione : Bool) : Euro :=
  if requisiti c && indicatoInDichiarazione then 0 else variazione

end A163

end LeanLeggi.Codice.ImposteRedditi.ParteB
