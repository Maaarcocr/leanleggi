import LeanLeggi.Codice.Dpr435Dl3.Vocabolario
/-!
# D.P.R. 7 dicembre 2001, n. 435, artt. 17–19

Art. 17 («Razionalizzazione dei termini di versamento») is the operative core
of the act: the deadlines for the balance of income taxes and IRAP (c. 1), the
30-day deferral with «0,40 per cento» interest (c. 2), and the two instalments
of the acconto (c. 3). Text: Normattiva, vigenza 9 Dec 2026 (c. 1 as amended
by D.L. 223/2006 and D.L. 193/2016).

The shift of a deadline that falls on Saturday or a holiday is not in this act
and is not encoded here.

@nonnormativo dpr_435_2001 18 1 amending clause: replaces «febbraio» with «marzo» in D.P.R. 600/1973 art. 7-bis c. 2 (certifications), an article since repealed by TU adempimenti art. 367 c. 1 h)
@nonnormativo dpr_435_2001 19 1 entry into force of artt. 1–8 (1 January 2002)
@nonnormativo dpr_435_2001 19 2 repeal of D.P.R. 600/1973 art. 11 from 1 January 2002
@nonnormativo dpr_435_2001 19 4 entry into force of artt. 11 (settlements for 2002) and 9 (1 January 2003)
@nonnormativo dpr_435_2001 19 5 entry into force of art. 17 (1 January 2002)
@nonnormativo dpr_435_2001 19 6 repeal of L. 97/1977 art. 2 c. 1 and D.L. 69/1989 art. 4 c. 1 from 1 January 2002
@nonnormativo dpr_435_2001 19 7 repeal of D.L. 746/1983 art. 1 c. 3
-/
namespace LeanLeggi.Codice.Dpr435Dl3.Dpr435
open LeanLeggi.Codice LeanLeggi.Codice.Dpr435Dl3

/-! ## Art. 17 c. 1 — Termine del saldo -/

/-- Who pays the balance. -/
inductive SoggettoSaldo
  | personaFisica
  /-- società o associazioni of TUIR art. 5 (now TU imposte sui redditi art. 5) -/
  | societaArt5
  /-- subject to IRES (and IRAP) -/
  | soggettoIres
  deriving DecidableEq, Repr

/-- @fonte dpr_435_2001 17 1
«Il versamento del saldo dovuto con riferimento alla dichiarazione dei redditi
ed a quella dell'imposta regionale sulle attivita' produttive da parte delle
persone fisiche, e delle societa' o associazioni di cui all'articolo 5 … e'
effettuato entro il 30 giugno dell'anno di presentazione della dichiarazione
stessa». -/
def termineSaldoPersone (annoPresentazione : Nat) : Data := ⟨annoPresentazione, 6, 30⟩

/-- @fonte dpr_435_2001 17 1
«le societa' o associazioni di cui all'articolo 5 …, nelle ipotesi di cui agli
articoli 5 e 5-bis, del decreto del Presidente della Repubblica 22 luglio
1998, n. 322 [liquidation, transformation, merger, demerger], effettuano i
predetti versamenti entro l'ultimo giorno del mese successivo a quello di
scadenza del termine di presentazione della dichiarazione». The filing
deadline is an input (it comes from D.P.R. 322). -/
def termineSaldoSocietaArt5Straordinarie (scadenzaDichiarazione : Data) : Data :=
  fineMeseDopo scadenzaDichiarazione 1

/-- @fonte dpr_435_2001 17 1
«Il versamento del saldo dovuto in base alla dichiarazione relativa
all'imposta sul reddito delle persone giuridiche ed a quella dell'imposta
regionale sulle attivita' produttive e' effettuato entro l'ultimo giorno del
sesto mese successivo a quello di chiusura del periodo d'imposta.» -/
def termineSaldoIres (chiusuraPeriodo : Data) : Data := fineMeseDopo chiusuraPeriodo 6

/-- @fonte dpr_435_2001 17 1
«I soggetti che in base a disposizioni di legge approvano il bilancio oltre il
termine di quattro mesi dalla chiusura dell'esercizio, versano il saldo …
entro l'ultimo giorno del mese successivo a quello di approvazione del
bilancio. Se il bilancio non e' approvato nel termine stabilito …, il
versamento e' comunque effettuato entro l'ultimo giorno del mese successivo a
quello di scadenza del termine stesso.» `termineLegale` is the legal term for
approval, `approvazione` the actual approval (none if not yet approved). -/
def termineSaldoBilancioDifferito (termineLegale : Data) (approvazione : Option Data) : Data :=
  match approvazione with
  | some a => if entro a termineLegale then fineMeseDopo a 1 else fineMeseDopo termineLegale 1
  | none => fineMeseDopo termineLegale 1

/-- Facts that fix the balance deadline. -/
structure FattiSaldo where
  soggetto : SoggettoSaldo
  /-- year in which the return is filed -/
  annoPresentazione : Nat
  /-- art. 5 company in the cases of D.P.R. 322 artt. 5, 5-bis: the filing
  deadline of that return -/
  scadenzaDichiarazioneStraordinaria : Option Data := none
  /-- end of the tax period (IRES) -/
  chiusuraPeriodo : Data
  /-- IRES subject that by law approves the accounts beyond four months:
  legal term and actual approval -/
  bilancioDifferito : Option (Data × Option Data) := none
  deriving Repr

/-- @fonte dpr_435_2001 17 1
The balance deadline of c. 1, all periods together. -/
def termineSaldo (f : FattiSaldo) : Data :=
  match f.soggetto with
  | .personaFisica => termineSaldoPersone f.annoPresentazione
  | .societaArt5 =>
    match f.scadenzaDichiarazioneStraordinaria with
    | some s => termineSaldoSocietaArt5Straordinarie s
    | none => termineSaldoPersone f.annoPresentazione
  | .soggettoIres =>
    match f.bilancioDifferito with
    | some (t, a) => termineSaldoBilancioDifferito t a
    | none => termineSaldoIres f.chiusuraPeriodo

theorem saldo_pf_2027 :
    termineSaldo { soggetto := .personaFisica, annoPresentazione := 2027,
                   chiusuraPeriodo := ⟨2026, 12, 31⟩ } = ⟨2027, 6, 30⟩ := by decide

theorem saldo_ires_solare :
    termineSaldo { soggetto := .soggettoIres, annoPresentazione := 2027,
                   chiusuraPeriodo := ⟨2026, 12, 31⟩ } = ⟨2027, 6, 30⟩ := by decide

/-- Accounts approved on 25 June 2027 within the legal 180-day term: balance by
31 July 2027. -/
theorem saldo_ires_bilancio_giugno :
    termineSaldo { soggetto := .soggettoIres, annoPresentazione := 2027,
                   chiusuraPeriodo := ⟨2026, 12, 31⟩,
                   bilancioDifferito := some (⟨2027, 6, 29⟩, some ⟨2027, 6, 25⟩) } = ⟨2027, 7, 31⟩ := by
  decide

/-- Period closing 30 September 2026: balance by 31 March 2027. -/
theorem saldo_ires_non_solare :
    termineSaldoIres ⟨2026, 9, 30⟩ = ⟨2027, 3, 31⟩ := by decide

/-! ## Art. 17 c. 2 — Differimento di trenta giorni con lo 0,40 per cento -/

/-- @fonte dpr_435_2001 17 2
«I versamenti di cui al comma 1 possono essere effettuati entro il trentesimo
giorno successivo ai termini ivi previsti». -/
def termineDifferito (termine : Data) : Data := termine.piuGiorni 30

/-- @fonte dpr_435_2001 17 2
«maggiorando le somme da versare dello 0,40 per cento a titolo di interesse
corrispettivo». -/
def maggiorazioneDifferimento (importo : Euro) : Euro := pct importo 40 10000

/-- @fonte dpr_435_2001 17 2
Amount to pay for a balance of `importo` paid on `pagamento`: the amount by
the c. 1 term; increased by 0.40 % within the next thirty days; `none` beyond
that (late payment, outside this rule). -/
def importoSaldo (termine pagamento : Data) (importo : Euro) : Option Euro :=
  if entro pagamento termine then some importo
  else if entro pagamento (termineDifferito termine) then some (importo + maggiorazioneDifferimento importo)
  else none

theorem differimento_luglio :
    importoSaldo ⟨2027, 6, 30⟩ ⟨2027, 7, 30⟩ 100000 = some 100400 := by decide
theorem differimento_oltre :
    importoSaldo ⟨2027, 6, 30⟩ ⟨2027, 7, 31⟩ 100000 = none := by decide

/-! ## Art. 17 c. 3 — Rate dell'acconto -/

/-- @fonte dpr_435_2001 17 3
«I versamenti di acconto dell'imposta sul reddito delle persone fisiche e
dell'imposta sul reddito delle persone giuridiche … nonche' quelli relativi
all'imposta regionale sulle attivita' produttive, sono effettuati in due rate
salvo che il versamento da effettuare alla scadenza della prima rata non
superi euro 103. Il quaranta per cento dell'acconto dovuto e' versato alla
scadenza della prima rata e il residuo importo alla scadenza della seconda.»
Returns (first, second) instalment. When the first would not exceed 103 euro
the acconto is paid in one go, at the second deadline (the only one left). -/
def rateAcconto (acconto : Euro) : Euro × Euro :=
  let prima := pct acconto 40 100
  if prima ≤ euro 103 then (0, acconto) else (prima, acconto - prima)

/-- @fonte dpr_435_2001 17 3 a
«per la prima rata, nel termine previsto per il versamento del saldo dovuto in
base alla dichiarazione relativa all'anno d'imposta precedente». -/
def terminePrimaRata (saldoAnnoPrecedente : FattiSaldo) : Data := termineSaldo saldoAnnoPrecedente

/-- @fonte dpr_435_2001 17 3 b
«per la seconda rata, nel mese di novembre, ad eccezione di quella dovuta dai
soggetti all'imposta sul reddito delle persone giuridiche e all'imposta
regionale sulle attivita' produttive il cui periodo d'imposta non coincide con
l'anno solare, che effettuano il versamento di tale rata entro l'ultimo giorno
dell'undicesimo mese dello stesso periodo d'imposta». `inizioPeriodoNonSolare`
is the first day of a non-solar period of an IRES/IRAP subject. -/
def termineSecondaRata (anno : Nat) (inizioPeriodoNonSolare : Option Data) : Data :=
  match inizioPeriodoNonSolare with
  | some inizio => fineMeseDopo inizio 10
  | none => ⟨anno, 11, 30⟩

theorem rate_acconto_1000 : rateAcconto 100000 = (40000, 60000) := by decide
theorem rate_acconto_unica : rateAcconto 25000 = (0, 25000) := by decide
theorem rate_acconto_soglia : rateAcconto 25750 = (0, 25750) ∧ rateAcconto 25800 = (10320, 15480) := by
  decide
theorem seconda_rata_luglio_giugno : termineSecondaRata 2027 (some ⟨2026, 7, 1⟩) = ⟨2027, 5, 31⟩ := by
  decide

/-! ## Art. 19 c. 3 — Rinvio all'art. 5-bis del D.P.R. 322/1998 -/

/-- Provisions the clause maps. -/
inductive Rinvio
  | dpr600art11
  | dpr322art5bis
  | altro
  deriving DecidableEq, Repr

/-- @fonte dpr_435_2001 19 3
«I riferimenti alle disposizioni indicate nell'articolo 11 del decreto del
Presidente della Repubblica n. 600 del 1973 contenuti in ogni altro atto
normativo si intendono fatti alle disposizioni dell'articolo 5-bis del decreto
del Presidente della Repubblica 22 luglio 1998, n. 322». -/
def rinvioArt19c3 : Rinvio → Rinvio
  | .dpr600art11 => .dpr322art5bis
  | r => r

end LeanLeggi.Codice.Dpr435Dl3.Dpr435
