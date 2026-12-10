import LeanLeggi.Codice.Registro.Art087_098
/-!
# TU imposta di registro, Parte III: valutazione dei beni, passività,
riduzioni e detrazioni (artt. 99–111)
-/
namespace LeanLeggi.Codice.Registro
open LeanLeggi.Codice

/-! ## Art. 99 — Immobili -/

/-- Rights over an immovable. -/
inductive DirittoImmobile
  | pienaProprieta
  /-- burdened by a right of enjoyment worth `valoreDiritto` -/
  | proprietaGravata (valoreDiritto : Euro)
  /-- usufruct, use or habitation, valued as an art. 102 annuity -/
  | usufruttoUsoAbitazione (r : Rendita)
  | enfiteuta (canoneAnnuo sommaAffrancazione : Euro)
  | concedente (sommaAffrancazione : Euro)

/-- Annuity-based valuation for succession purposes (art. 102), reusing the
registration-tax rules (identical in content: 40× multiple, present value at
the legal rate with a 2.5 % floor, allegato 4 coefficients). -/
def valoreRenditaSuccessione (annualita : Euro) (saggio : Aliquota) (coeff : Nat → Int) (r : Rendita) : Euro :=
  valoreRendita annualita saggio multiploRenditaPerpetua coeff r

/-- @fonte tu_registro 99 1
Immovables: a) market value at opening; b) burdened ownership = full value −
value of the burden; c) usufruct, use, habitation per art. 102 with annuity =
full value × legal rate; d) emphyteuta: 20 × rent or, if higher, full value −
redemption sum; grantor: the redemption sum. -/
def valoreImmobileSuccessione (valoreVenale : Euro) (saggio : Aliquota) (coeff : Nat → Int) :
    DirittoImmobile → Euro
  | .pienaProprieta => valoreVenale
  | .proprietaGravata v => valoreVenale - v
  | .usufruttoUsoAbitazione r =>
      valoreRenditaSuccessione (applica valoreVenale (saggioMinimo saggio)) saggio coeff r
  | .enfiteuta canone aff => max (20 * canone) (valoreVenale - aff)
  | .concedente aff => aff

/-! ## Art. 100 — Aziende, navi, aeromobili -/

/-- @fonte tu_registro 100 1
Businesses: total value at opening of their goods and rights (excluding art. 97
goods) net of liabilities under artt. 106–108; if the deceased had to keep the
art. 2217 c.c. inventory, the last inventory adjusted for later changes. -/
def valoreAzienda (attivitaEscluse97 passivita : Euro) (attivitaTotali : Euro)
    (ultimoInventario : Option (Euro × Euro)) (mutamenti : Euro) : Euro :=
  match ultimoInventario with
  | some (att, pass) => att - pass + mutamenti
  | none => attivitaTotali - attivitaEscluse97 - passivita

/-- @fonte tu_registro 100 2
Ships, boats and aircraft not part of a business: average market price of new
goods of the same kind, adjusted for age and condition.
@parziale the age/condition adjustment is an input -/
def valoreNaveAeromobile (prezzoMedioNuovo deprezzamento : Euro) : Euro := prezzoMedioNuovo - deprezzamento

/-- @fonte tu_registro 100 3
Usufruct or use of these goods: art. 99 c. 1 b) and c). -/
def valoreUsufruttoBene (valore : Euro) (saggio : Aliquota) (coeff : Nat → Int) (r : Rendita) : Euro :=
  valoreImmobileSuccessione valore saggio coeff (.usufruttoUsoAbitazione r)

/-! ## Art. 101 — Titoli e quote -/

/-- Securities for art. 101. -/
inductive Titolo101
  /-- a) listed: average price of the last quarter + accrued interest -/
  | a_quotato (prezziTrimestre : List Euro) (rateiMaturati : Euro)
  /-- b) unlisted shares and quotas: pro rata of net equity from the last
  balance sheet or inventory (adjusted), or else of net assets excluding
  art. 97 h), i) goods -/
  | b_nonQuotato (patrimonioNetto : Option Euro) (beniNetti esclusiHI : Euro) (quota : Aliquota)
  /-- c) fund units: published value -/
  | c_fondo (valorePubblicato : Euro)
  /-- d) other bonds: compared with similar listed securities, or other certain elements -/
  | d_altro (valoreComparato : Euro)

/-- @fonte tu_registro 101 1
Valuation of shares, bonds, other securities and quotas, letters a)–d). -/
def valoreTitolo : Titolo101 → Euro
  | .a_quotato ps r => (if ps.isEmpty then (0 : Euro) else ps.foldl (· + ·) 0 / (ps.length : Int)) + r
  | .b_nonQuotato (some pn) _ _ q => applica pn q
  | .b_nonQuotato none beni escl q => applica (beni - escl) q
  | .c_fondo v => v
  | .d_altro v => v

/-- @fonte tu_registro 101 2
Usufruct of these: art. 99 c. 1 b) and c). -/
def valoreUsufruttoTitolo (t : Titolo101) (saggio : Aliquota) (coeff : Nat → Int) (r : Rendita) : Euro :=
  valoreUsufruttoBene (valoreTitolo t) saggio coeff r

/-! ## Art. 102 — Rendite e pensioni -/

/-- @fonte tu_registro 102 1
a) 40 × annuity if perpetual; b) present value at the legal rate if fixed-term,
capped by c) if it ends on a death; c) annuity × allegato 4 coefficient for the
age of the person on whose death it ends (joint: eldest; with accrual:
youngest; other person: that person). -/
def valoreRenditaEreditaria (annualita : Euro) (saggio : Aliquota) (coeff : Nat → Int)
    (r : Rendita) : Euro := valoreRenditaSuccessione annualita saggio coeff r

/-- @fonte tu_registro 102 2
Coefficients and multiple are varied by MEF decree (published by 31 December
of the year of change), effective for successions and gifts from 1 January
of the year after publication. -/
def annoEfficaciaVariazione (annoPubblicazione : Nat) : Nat := annoPubblicazione + 1

/-- @fonte tu_registro 102 3
Legal rate never below 2.5 % (`saggioMinimo`). -/
theorem saggio102 : saggioMinimo (1, 100) = (25, 1000) := by decide

/-! ## Art. 103 — Crediti -/

/-- Credits in an estate. -/
inductive Credito103
  | a_fruttifero (importo interessiMaturati : Euro)
  | b_infruttifero (importo : Euro) (anniAScadenza : Nat)
  | c_inNatura (valoreBeni : Euro)
  /-- d) right to liquidation of a partnership quota (art. 2289 c.c.), valued under art. 101 -/
  | d_liquidazioneQuota (t : Titolo101)

/-- @fonte tu_registro 103 1
a) amount plus accrued interest; b) non-interest-bearing credits due at least a
year after opening: present value at the legal rate; c) value of the goods;
d) quota value under art. 101. -/
def valoreCreditoEreditario (saggio : Aliquota) : Credito103 → Euro
  | .a_fruttifero i m => i + m
  | .b_infruttifero i n => baseCredito i true n (saggioMinimo saggio)
  | .c_inNatura v => v
  | .d_liquidazioneQuota t => valoreTitolo t

/-! ## Art. 104 — Altri beni -/

/-- @fonte tu_registro 104 1
Other goods: «il valore venale in comune commercio alla data di apertura della
successione». -/
def valoreAltriBeni (valoreVenale : Euro) : Euro := valoreVenale

/-- @fonte tu_registro 104 2
Usufruct or use: art. 99 c. 1 b) and c). -/
def valoreUsufruttoAltri (valoreVenale : Euro) (saggio : Aliquota) (coeff : Nat → Int) (r : Rendita) : Euro :=
  valoreUsufruttoBene valoreVenale saggio coeff r

/-! ## Art. 105–109 — Passività deducibili -/

/-- Kinds of debt (art. 106). -/
inductive ProvaDebito
  /-- c. 1: written act with date certain before the opening, or final judgment -/
  | attoDataCertaOProvvedimento
  /-- c. 2: business debt in the deceased's regular mandatory books -/
  | scrittureImpresa
  /-- c. 3: bills and bank debts in the drawee's/payee's/bank's books, if the
  deceased kept no books -/
  | scrittureControparte (defuntoObbligatoScritture : Bool)
  /-- c. 4: employment debts (incl. TFR), as accrued at the opening -/
  | lavoroDipendente
  /-- c. 5: debts to the State, local bodies, social security, and tax debts
  arisen before the opening, even if assessed later -/
  | debitoPubblico
  /-- c. 6: sums due to a divorced spouse -/
  | coniugeDivorziato
  | nessuna
  deriving DecidableEq, Repr

/-- @fonte tu_registro 106 1
Debts «devono risultare da atto scritto di data certa anteriore all'apertura
della successione o da provvedimento giurisdizionale definitivo». -/
def debitoAmmesso : ProvaDebito → Bool
  | .scrittureControparte obbligato => !obbligato
  | .nessuna => false
  | _ => true

/-- @fonte tu_registro 106 2
Business debts also when shown by the deceased's regular mandatory books. -/
theorem impresaAmmessa : debitoAmmesso .scrittureImpresa = true := rfl

/-- @fonte tu_registro 106 3
If the deceased kept no books, bills and bank debts (incl. overdrafts) are
also admitted on the counterpart's books. -/
theorem controparteAmmessa : debitoAmmesso (.scrittureControparte false) = true := rfl

/-- @fonte tu_registro 106 4
Employment debts are deductible as accrued at the opening, even if the
relationship continues with the heirs. -/
def debitoLavoroDeducibile (maturatoAllApertura : Euro) : Euro := maturatoAllApertura

/-- @fonte tu_registro 106 5
Debts to public bodies and tax debts arisen before the opening are deductible
even if assessed later. -/
def debitoPubblicoDeducibile (presuppostoAnteriore : Bool) : Bool := presuppostoAnteriore

/-- @fonte tu_registro 106 6
Sums due to a divorced spouse count as debts of the deceased. -/
theorem divorziatoAmmesso : debitoAmmesso .coniugeDivorziato = true := rfl

/-- A debt of the deceased. -/
structure Debito where
  importo : Euro
  prova : ProvaDebito
  /-- c. 1 art. 107: share of the goods bought with it that is in the estate, as
  (in estate, total) -/
  beniAcquistatiNellAttivo : Option (Euro × Euro) := none
  /-- contracted in the last six months -/
  ultimiSeiMesi : Bool := false
  /-- part used as in art. 107 c. 2 a), b) and for the medical and surgical
  costs of c) -/
  impiegoQualificato : Euro := 0
  /-- part used for maintenance (art. 107 c. 2 c)), counted within the monthly
  caps -/
  speseMantenimento : Euro := 0
  /-- whole months of maintenance («computando soltanto i mesi interi») -/
  mesiInteriMantenimento : Nat := 0
  familiariACarico : Nat := 0
  /-- contracted in business or professional activity -/
  inEsercizioImpresa : Bool := false
  /-- art. 107 c. 4: deceased's share of a joint debt -/
  quotaDefunto : Option Aliquota := none
  /-- co-debtors (for equal shares) -/
  condebitori : Nat := 1

/-- @fonte tu_registro 107 1
Debts to buy goods not in the estate are not deductible; partly in it, pro
rata. -/
def deducibile107c1 (d : Debito) : Euro :=
  match d.beniAcquistatiNellAttivo with
  | some (nell, tot) => if tot == 0 then 0 else d.importo * nell / tot
  | none => d.importo

/-- @fonte tu_registro 107 2
Debts of the last six months are deductible only as used for: a) goods
declared or lost without fault; b) paying tax debts or debts with date certain
six months earlier; c) maintenance (516 euro/month for the deceased, 258 per
dependant, whole months only) and medical costs. Not for business or
professional debts. -/
def mantenimentoMassimo (mesiInteri familiariACarico : Nat) : Euro :=
  (51600 + 25800 * (familiariACarico : Int)) * (mesiInteri : Int)

def impiegoAmmesso107 (d : Debito) : Euro :=
  d.impiegoQualificato
    + min d.speseMantenimento (mantenimentoMassimo d.mesiInteriMantenimento d.familiariACarico)

def deducibile107c2 (d : Debito) (base : Euro) : Euro :=
  if d.ultimiSeiMesi && !d.inEsercizioImpresa then min base (impiegoAmmesso107 d) else base

/-- Maintenance counts at most 516 euro a month for the deceased and 258 per
dependant: six whole months, one dependant, 10,000 euro spent → 4,644 euro. -/
def debitoEsempio107 : Debito :=
  { importo := 1000000
    prova := .attoDataCertaOProvvedimento
    ultimiSeiMesi := true
    speseMantenimento := 1000000
    mesiInteriMantenimento := 6
    familiariACarico := 1 }

theorem mantenimentoLimitato : deducibile107c2 debitoEsempio107 1000000 = 464400 := by decide

/-- @fonte tu_registro 107 3
Current-account balance: ignore debits from cheques not presented at least four
days before the opening. -/
def addebitoComputabile (giorniPrimaApertura : Nat) : Bool := giorniPrimaApertura ≥ 4

/-- @fonte tu_registro 107 4
Joint debts (incl. joint overdrafts) deductible within the deceased's share;
equal shares unless otherwise determined. -/
def deducibile107c4 (d : Debito) (base : Euro) : Euro :=
  match d.quotaDefunto with
  | some q => applica base q
  | none => if d.condebitori ≤ 1 then base else base / d.condebitori

def deducibileDebito (d : Debito) : Euro :=
  if debitoAmmesso d.prova then deducibile107c4 d (deducibile107c2 d (deducibile107c1 d)) else 0

/-- @fonte tu_registro 105 1
Deductible liabilities: the deceased's debts at the opening and the medical
and funeral costs of art. 109. -/
def passivitaDeducibili (debiti : List Debito) (spese109 : Euro) : Euro :=
  (debiti.map deducibileDebito).foldl (· + ·) 0 + spese109

/-- @fonte tu_registro 105 2
Deduction «alle condizioni e nei limiti» of artt. 106–109 (applied in
`deducibileDebito`). -/
theorem senzaProva (d : Debito) (h : d.prova = .nessuna) : deducibileDebito d = 0 := by
  simp [deducibileDebito, h, debitoAmmesso]

/-- Documents for art. 108. -/
inductive Documento108
  | titoloOProvvedimento | estrattoNotarileImpresa | estrattoNotarileTrattario
  | attestazioneAmministrazione | attestazioneIspettoratoLavoro
  | certificatoBanca (rilasciatoEntro30Giorni completo : Bool)
  | attestazioneModello (firmeAutenticate firmataDaCreditore : Bool)
  deriving DecidableEq, Repr

/-- @fonte tu_registro 108 1
Deduction requires producing the title or judgment of art. 106 c. 1, or
a) notarial extract of business books; b) of the drawee/payee's books for
bills; c) the creditor administration's certificate or receipt; d) the labour
inspectorate's certificate. -/
def documentoIdoneo (p : ProvaDebito) (doc : Documento108) : Bool :=
  match p, doc with
  | _, .titoloOProvvedimento => true
  | .scrittureImpresa, .estrattoNotarileImpresa => true
  | .scrittureControparte _, .estrattoNotarileTrattario => true
  | .debitoPubblico, .attestazioneAmministrazione => true
  | .lavoroDipendente, .attestazioneIspettoratoLavoro => true
  | .lavoroDipendente, .attestazioneModello aut _ => aut
  | _, .attestazioneModello aut cred => aut && cred
  | _, _ => false

/-- @fonte tu_registro 108 2
Debts to banks and financial intermediaries also require a certificate issued
«entro trenta giorni dalla richiesta scritta», countersigned, listing all
relations at all branches; for overdrafts the account history from the
twelfth month before the opening (or last credit balance). -/
def debitoBancarioDimostrato (verso_banca : Bool) (docs : List Documento108) : Bool :=
  !verso_banca || docs.any fun d => match d with
    | .certificatoBanca entro completo => entro && completo
    | _ => false

/-- @fonte tu_registro 108 3
Otherwise, existence at the opening must result from a statement on the
approved model signed by a declarant and (except for employees) by the
creditors or, for art. 101 c. 1 b) liabilities, the company's representative;
signatures authenticated (`attestazioneModello`). -/
theorem attestazioneSenzaAutentica (p : ProvaDebito) (h : p ≠ .lavoroDipendente) :
    documentoIdoneo p (.attestazioneModello false true) = false := by
  cases p <;> simp_all [documentoIdoneo]

/-- @fonte tu_registro 108 4
Deductible debts, even if not declared, may be proved «entro il termine di tre
anni dalla data di apertura della successione», extended for judicial or
administrative debts to six months after the measure becomes final. -/
def terminePerProvaDebito (apertura : Giorno) (giorniTreAnni : Int)
    (definitivitaProvvedimento : Option Giorno) (giorniSeiMesi : Int) : Giorno :=
  match definitivitaProvvedimento with
  | some d => max (apertura + giorniTreAnni) (d + giorniSeiMesi)
  | none => apertura + giorniTreAnni

/-- @fonte tu_registro 109 1
Medical and surgical costs of the deceased in the last six months borne by the
heirs are deductible if shown by regular receipts. -/
def speseMedicheDeducibili (importo : Euro) (quietanze ultimiSeiMesi : Bool) : Euro :=
  if quietanze && ultimiSeiMesi then importo else 0

/-- @fonte tu_registro 109 2
Funeral costs with regular receipts: «in misura non superiore a euro
1.032,91». -/
def speseFunerarieDeducibili (importo : Euro) (quietanze : Bool) : Euro :=
  if quietanze then min importo 103291 else 0

/-! ## Art. 110 — Riduzioni dell'imposta -/

/-- @fonte tu_registro 110 1
Succession within five years of another succession or gift of the same goods:
tax reduced «in ragione di un decimo per ogni anno o frazione di anno»,
inversely to time elapsed; pro rata to the goods common to both.
Read as one tenth per year or fraction missing to five years: with `anni`
whole years elapsed (0–4) the reduction is (5 − anni)/10.
@parziale the wording «inversamente proporzionale … un decimo per ogni anno o
frazione» admits more than one reading -/
def riduzioneSuccessioneRavvicinata (imposta : Euro) (anniCompletiTrascorsi : Nat)
    (valoreComune valoreTotale : Euro) : Euro :=
  if anniCompletiTrascorsi ≥ 5 || valoreTotale == 0 then 0
  else
    let quota := imposta * valoreComune / valoreTotale
    quota * (5 - anniCompletiTrascorsi : Nat) / 10

/-- @fonte tu_registro 110 2
Cultural immovables not yet declared of cultural interest before the opening:
the heir's tax is reduced by the amount proportional to 50 % of their value,
on the Ministry's attestation attached to the return; the positive finding
subjects them to protection; art. 98 cc. 3–5 apply. -/
def riduzioneBeniCulturaliNonDichiarati (imposta valoreQuota valoreBeni : Euro) (attestazione : Bool) : Euro :=
  if attestazione && valoreQuota != 0 then imposta * pct valoreBeni 50 100 / valoreQuota else 0

/-- 103,291 euro, cap of the 40 % reductions of cc. 3–4. -/
def tettoRiduzione40 : Euro := 10329100

/-- @fonte tu_registro 110 3
Rural land (TU redditi art. 44) devolved to spouse, direct line or siblings:
tax reduced by the amount proportional to 40 % of the part of their value not
above 103,291 euro, if the heir is a coltivatore diretto in a direct-farming
family (labour force ≥ one third of need), certified by the regional
office. -/
def famigliaDirettoColtivatrice (forzaLavoro fabbisogno : Int) (dedizioneDirettaAbituale : Bool) : Bool :=
  dedizioneDirettaAbituale && decide (3 * forzaLavoro ≥ fabbisogno)

def riduzioneFondiRustici (imposta valoreQuota valoreFondi : Euro) (rapportoAmmesso coltivatoreDiretto
    famiglia attestazione : Bool) : Euro :=
  if rapportoAmmesso && coltivatoreDiretto && famiglia && attestazione && valoreQuota != 0 then
    imposta * pct (min valoreFondi tettoRiduzione40) 40 100 / valoreQuota
  else 0

/-- @fonte tu_registro 110 4
Business immovables of a family craft business (L. 443/1985, art. 230-bis c.c.)
devolved to spouse or direct-line relatives to the third degree: same 40 %
reduction up to 103,291 euro, if the family business results from the deed of
TU redditi art. 5 c. 4 a). -/
def riduzioneImpresaArtigiana (imposta valoreQuota valoreImmobili : Euro) (rapportoAmmesso attoArt5c4a : Bool) : Euro :=
  if rapportoAmmesso && attoArt5c4a && valoreQuota != 0 then
    imposta * pct (min valoreImmobili tettoRiduzione40) 40 100 / valoreQuota
  else 0

/-- @fonte tu_registro 110 5
Businesses, partnership quotas or business assets in mountain municipalities
under 5,000 inhabitants (or hamlets under 1,000) passed to spouse or
relatives to the third degree: reduction proportional to 40 % of their value
(no cap), if the activity continues ≥ 5 years, proved within sixty days of
that term; otherwise ordinary tax with interest; payment under art. 121.
Returns (reduction, forfeited). -/
def zonaMontanaAmmessa (comuneMontano : Bool) (abitantiComune abitantiFrazione : Option Nat) : Bool :=
  comuneMontano && ((abitantiComune.map (fun n => decide (n < 5000))).getD false
    || (abitantiFrazione.map (fun n => decide (n < 1000))).getD false)

def riduzioneMontana (imposta valoreQuota valoreBeni : Euro) (zona rapportoAmmesso : Bool)
    (anniProsecuzione : Nat) (provaEntro60Giorni : Bool) : Euro × Bool :=
  if zona && rapportoAmmesso && valoreQuota != 0 then
    (imposta * pct valoreBeni 40 100 / valoreQuota, anniProsecuzione < 5 || !provaEntro60Giorni)
  else (0, false)

/-- @fonte tu_registro 110 6
The c. 5 reliefs apply also to gifts. -/
def riduzioneMontanaDonazione := riduzioneMontana

/-- @fonte tu_registro 110 7
Total mortgage and cadastral taxes on agricultural or mountain land in the
estate «non puo' comunque eccedere il valore dei terreni». -/
def ipoCatastaliTerreni (imposte valoreTerreni : Euro) : Euro := min imposte valoreTerreni

/-! ## Art. 111 — Detrazione di imposte estere -/

/-- @fonte tu_registro 111 1
Foreign taxes paid on the same succession for goods in that state are
deducted «fino a concorrenza della parte dell'imposta di successione
proporzionale al valore dei beni stessi», save treaties. -/
def detrazioneImpostaEstera (impostaItaliana valoreBeniEsteri valoreTotale impostaEstera : Euro) : Euro :=
  if valoreTotale == 0 then 0
  else min impostaEstera (impostaItaliana * valoreBeniEsteri / valoreTotale)

end LeanLeggi.Codice.Registro
