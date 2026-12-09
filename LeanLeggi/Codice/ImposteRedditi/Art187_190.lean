import LeanLeggi.Codice.ImposteRedditi.VocabolarioB
/-!
# TU imposte sui redditi (D.Lgs. 117/2026): artt. 187–190
Treaties, EU cross-border reorganisations.
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteB
open LeanLeggi.Codice

/-! ## Art. 187 — Accordi internazionali -/
namespace A187

/-- @fonte tu_imposte_redditi 187 1
The TU applies «se piu' favorevoli al contribuente, anche in deroga agli
accordi internazionali». Returns the tax applied (the lower of the two). -/
def impostaApplicata (impostaTU impostaConvenzione : Euro) : Euro := min impostaTU impostaConvenzione

/-- @fonte tu_imposte_redditi 187 2
If a foreign jurisdiction unilaterally suspends treaty provisions, Italy
suspends the same provisions «a titolo di contromisura, con pari decorrenza»,
notified diplomatically and published in the Gazzetta Ufficiale.
@fonte tu_imposte_redditi 187 4
Not when the treaty is terminated. -/
def sospesaInItalia (sospesaDallaControparte trattatoEstinto : Bool) : Bool :=
  sospesaDallaControparte && !trattatoEstinto

/-- @fonte tu_imposte_redditi 187 3
During the suspension, «e comunque non oltre il periodo di imposta 2028»,
double taxation is relieved under art. 185; Italian withholdings apply to
residents of that jurisdiction until the counterparty's suspension ends; no
penalties or interest. Returns (art. 185 relief applies?, Italian withholding
applies?). -/
def effettiSospensione (sospesa : Bool) (anno : Nat) : Bool × Bool :=
  (sospesa && anno ≤ 2028, sospesa)

/-- Penalties and interest during the suspension (c. 3 last period). -/
def sanzioniEInteressi (_sospesa : Bool) : Euro := 0

end A187

/-! ## Art. 188 — Operazioni tra società di Stati membri diversi -/
namespace A188

/-- An entity for the Merger Directive regime. -/
structure Soggetto where
  /-- spa, sapa, srl, cooperative, mutual, commercial entities (if Italian),
  or Annex A table 1 forms (if EU) -/
  formaAmmessa : Bool
  residenteItalia : Bool
  residenteUE : Bool
  /-- not treaty-resident outside the EU -/
  nonResidenteExtraUEPerConvenzione : Bool
  /-- subject without option to an Annex A table 2 tax -/
  soggettoAImpostaTabella2 : Bool

def ammesso (s : Soggetto) : Bool :=
  s.formaAmmessa && (s.residenteItalia || (s.residenteUE && s.nonResidenteExtraUEPerConvenzione && s.soggettoAImpostaTabella2))

/-- Cash adjustment within 10 % of the nominal value of the shares received. -/
def conguaglioAmmesso (conguaglio valoreNominale : Euro) : Bool := 10 * conguaglio ≤ valoreNominale

inductive Operazione
  | a_fusione | b_scissioneTotale | c_scissioneParziale | d_conferimentoRamo
  /-- e): one of a)–d) between non-resident eligible entities, as regards
  their Italian PEs -/
  | e_operazioniSuSO (base : Operazione)
  | f_scambioPartecipazioni
  deriving DecidableEq

/-- Facts of an operation. -/
structure Fatti where
  op : Operazione
  partecipanti : List Soggetto
  /-- a)–d): the participants are resident in different EU States (a) and d):
  one Italian, the other in another Member State; b), c): at least one
  beneficiary in a State other than the demerged entity's) -/
  statiDiversi : Bool
  /-- at least one participant (or the exchanging shareholder) resident in
  Italy; for e) and f) also an Italian PE that is the object of the operation -/
  collegamentoItalia : Bool
  conguaglio : Euro
  valoreNominale : Euro
  /-- b), c), d): what is transferred is a business or branch (and c) the
  demerged keeps at least one) -/
  aziendaORamo : Bool
  /-- b), c): proportional assignment -/
  proporzionale : Bool
  /-- f): control acquired or increased (art. 2359 c. 1 n. 1) -/
  controllo : Bool

/-- @fonte tu_imposte_redditi 188 1 a
mergers between eligible companies (Annex A tables 1–2) with cash adjustment
«non superi il 10 per cento del valore nominale»;
@fonte tu_imposte_redditi 188 1 b
total demergers into companies of which at least one in another EU State,
business branches, proportional, Italian link, 10 % cap;
@fonte tu_imposte_redditi 188 1 c
partial demergers keeping at least one business, same conditions;
@fonte tu_imposte_redditi 188 1 d
contributions of businesses or branches between eligible companies of
different EU States, one Italian;
@fonte tu_imposte_redditi 188 1 e
the above between non-residents, as regards their Italian PEs (the
conditions of the underlying operation still apply);
@fonte tu_imposte_redditi 188 1 f
share exchanges acquiring or increasing control, 10 % cap, with an Italian
shareholder or an Italian PE; here the acquired company may be resident «anche
se diverso» State, so no different-States requirement. -/
def condizioni (f : Fatti) : Operazione → Bool
  | .a_fusione => f.statiDiversi && conguaglioAmmesso f.conguaglio f.valoreNominale
  | .b_scissioneTotale | .c_scissioneParziale =>
      f.statiDiversi && f.aziendaORamo && f.proporzionale && conguaglioAmmesso f.conguaglio f.valoreNominale
  | .d_conferimentoRamo => f.statiDiversi && f.aziendaORamo
  | .e_operazioniSuSO b =>
      (match b with | .e_operazioniSuSO _ | .f_scambioPartecipazioni => false | _ => true) &&
      f.partecipanti.all (!·.residenteItalia) && condizioni f b
  | .f_scambioPartecipazioni => f.controllo && conguaglioAmmesso f.conguaglio f.valoreNominale

def ambito (f : Fatti) : Bool :=
  f.partecipanti.all ammesso && f.collegamentoItalia && condizioni f f.op

/-- A merger between two Italian companies is not a cross-border operation. -/
theorem fusione_interna_esclusa (s : Soggetto) :
    ambito (Fatti.mk .a_fusione [s, s] false true 0 100 false false false) = false := by
  simp [ambito, condizioni]

end A188

/-! ## Art. 189 — Regime di neutralità fiscale -/
namespace A189

/-- Which domestic rules apply to an art. 188 operation. -/
inductive Regime | artt172_173 | art176 | nessuno
  deriving DecidableEq

/-- @fonte tu_imposte_redditi 189 1
Art. 188 a), b), c) operations follow artt. 172 and 173.
@fonte tu_imposte_redditi 189 2
d) contributions follow art. 176; also for the non-resident beneficiary as to
its Italian PE, limited to the assets actually allocated to it (for e), of the
non-resident contributor). An e) operation follows the regime of the
underlying operation; f) is governed by c. 4 alone. -/
def regime (o : A188.Operazione) : Regime :=
  match o with
  | .a_fusione | .b_scissioneTotale | .c_scissioneParziale => .artt172_173
  | .d_conferimentoRamo => .art176
  | .e_operazioniSuSO b => regime b
  | .f_scambioPartecipazioni => .nessuno

/-- @fonte tu_imposte_redditi 189 3
Gains of a resident contributor's foreign PE are taxed at normal value, with a
credit for the tax the PE State «avrebbe effettivamente prelevato» absent the
Directive; the non-resident beneficiary steps in; the same on transfer of a
resident's tax residence to another Member State.
@fonte tu_imposte_redditi 189 5
Contribution of a PE in another Member State: gains taxed at normal value with
the notional foreign tax credit; the shares received take the last tax value of
the assets plus the taxable amount matching the tax paid. Returns (tax due,
value of shares received). -/
def stabileOrganizzazioneEstera (valoreNormale valoreFiscale impostaFigurativaEstera valoreFiscaleElementi : Euro) : Euro × Euro :=
  let plus := max 0 (valoreNormale - valoreFiscale)
  let imposta := max 0 (pct plus 24 100 - impostaFigurativaEstera)
  (imposta, valoreFiscaleElementi + imposta * 100 / 24)

/-- @fonte tu_imposte_redditi 189 4
Mergers, demergers and share exchanges of art. 188 do not realise gains or
losses on the shares given; their tax value passes to the shares received,
split by exchange values; cash adjustments are income (art. 49 c. 7, artt.
69 and 96 apart). Returns tax values of shares received. -/
def valoriAzioniRicevute (valoreFiscaleDate : Euro) (valoriConcambio : List Euro) : List Euro :=
  let tot := somma valoriConcambio
  valoriConcambio.map fun v => if tot = 0 then 0 else valoreFiscaleDate * v / tot

end A189

/-! ## Art. 190 — Riserve in sospensione d'imposta -/
namespace A190

/-- @fonte tu_imposte_redditi 190 1
In art. 188 operations, tax-suspended funds of the resident contributor enter
the income of the non-resident beneficiary's Italian PE «nella misura in cui
non siano stati ricostituiti» in the PE's books. -/
def fondiTassati (fondi ricostituiti : Euro) : Euro := max 0 (fondi - ricostituiti)

end A190

end LeanLeggi.Codice.ImposteRedditi.ParteB
