import LeanLeggi.Codice.Iva.Art108_116
/-!
# TU IVA (D.Lgs. 10/2026), artt. 117–125: rimborsi transfrontalieri, OSS,
gruppo IVA (requisiti, vincoli, costituzione, operazioni)
-/
namespace LeanLeggi.Codice.Iva.ParteB
open LeanLeggi.Codice

/-! ## Art. 117 — Rimborso dell'imposta assolta in altri Stati membri -/

/-- Facts about an Italian applicant for a refund from another Member State. -/
structure RichiedenteEstero where
  stabilitoInItalia : Bool
  impostaAssoltaAltroStato : Bool
  /-- during the reference period -/
  attivitaImpresaArteProfessione : Bool
  soloOperazioniSenzaDetrazione : Bool
  regimeAgricolo : Bool

/-- @fonte tu_iva 117 1
Taxable persons established in Italy who paid tax in another Member State may
claim it from that State via an application on the Agenzia's portal. -/
def puoChiedereRimborsoUE (r : RichiedenteEstero) : Bool := r.stabilitoInItalia && r.impostaAssoltaAltroStato

/-- @fonte tu_iva 117 2
The Agenzia forwards the claim except when in the period the applicant a) had
no business/art/profession, b) made only exempt or out-of-scope operations
without deduction right (artt. 56–60), c) used the farmers' special regime. -/
def inoltraRichiesta (r : RichiedenteEstero) : Bool :=
  puoChiedereRimborsoUE r && r.attivitaImpresaArteProfessione && !r.soloOperazioniSenzaDetrazione && !r.regimeAgricolo

/-- @fonte tu_iva 117 3
In those cases the Agenzia notifies non-forwarding; the reasoned refusal can be
appealed before the tax courts. Returns (notification due, appealable). -/
def esitoMancatoInoltro (r : RichiedenteEstero) : Bool × Bool :=
  let rifiuto := puoChiedereRimborsoUE r && !inoltraRichiesta r
  (rifiuto, rifiuto)

/-! ## Art. 118 — Rimborsi a soggetti stabiliti in altri Stati membri -/

/-- Facts about an EU applicant. -/
structure RichiedenteUE where
  soggettoNelloStatoDiStabilimento : Bool
  stabileOrganizzazioneInItalia : Bool
  /-- made in Italy operations other than reverse-charge, non-taxable
  transport/ancillary, or art. 152 ones -/
  altreOperazioniInItalia : Bool
  /-- in its own State: only non-deductible, mixed, or only deductible -/
  soloOperazioniSenzaDetrazione : Bool
  /-- pro-rata applied in its State, percent -/
  percentualeDetraibile : Int
  /-- the tax claimed would be deductible under artt. 56, 58 and 59 -/
  detraibileArt56_58_59 : Bool := true

/-- @fonte tu_iva 118 1
EU-established taxable persons may claim tax on imports and purchases if
deductible under artt. 56, 58, 59; not if they had an Italian permanent
establishment or made other operations in Italy. Sub-annual claims at least
400 euro; otherwise annual if at least 50 euro. -/
def ammessoRimborsoUE (r : RichiedenteUE) : Bool :=
  r.soggettoNelloStatoDiStabilimento && r.detraibileArt56_58_59 &&
  !r.stabileOrganizzazioneInItalia && !r.altreOperazioniInItalia

def importoMinimoUE (infrannuale : Bool) (importo : Euro) : Bool :=
  if infrannuale then importo ≥ euro 400 else importo ≥ euro 50

/-- @fonte tu_iva 118 2
Claim period between three months and one calendar year, or shorter if it is
the remainder of a calendar year. Inputs: period start and end. -/
def periodoRichiestaValido (inizio fine : Data) : Bool :=
  inizio.anno == fine.anno && decide (inizio ≤ fine) &&
  (decide (inizio.addMesi 3 ≤ fine.addGiorni 1) || (fine.mese == 12 && fine.giorno == 31))

/-- @fonte tu_iva 118 3
No refund if in their own State they make only non-deductible operations; if
mixed, only at the deductible percentage applied there. -/
def rimborsoUESpettante (r : RichiedenteUE) (imposta : Euro) : Euro :=
  if r.soloOperazioniSenzaDetrazione then 0 else pct imposta r.percentualeDetraibile 100

/-- @fonte tu_iva 118 4
The claim is sent electronically through the applicant's Member State. -/
def canaleRichiestaUE : String := "Stato membro di stabilimento, per via elettronica"

/-- Course of an art. 118 procedure. -/
structure ProceduraRimborsoUE where
  ricezione : Data
  /-- first request for additional information (c. 6), if any: date received
  by the addressee and date the reply reached the office (none = no reply) -/
  richiestaInfo : Option (Data × Option Data) := none
  /-- further request (c. 7) -/
  ulterioreRichiesta : Bool := false

/-- @fonte tu_iva 118 5
Decision notified «entro quattro mesi dalla ricezione della richiesta», save
cc. 6–14. Paid by the competent office from a special account. -/
def termineDecisioneBase (p : ProceduraRimborsoUE) : Data := p.ricezione.addMesi 4

/-- @fonte tu_iva 118 6
With a request for information (within the 4 months; reply due within one
month of receipt), the decision is due two months after the reply arrives or
after the one-month term expires fruitlessly, but not before six months from
receipt of the claim. -/
def termineDecisioneConInfo (p : ProceduraRimborsoUE) : Data :=
  match p.richiestaInfo with
  | none => termineDecisioneBase p
  | some (ricevutaDestinatario, risposta) =>
    let scadenzaRisposta := ricevutaDestinatario.addMesi 1
    let base := match risposta with
      | some r => if decide (r ≤ scadenzaRisposta) then r else scadenzaRisposta
      | none => scadenzaRisposta
    let t := base.addMesi 2
    let sei := p.ricezione.addMesi 6
    if decide (t < sei) then sei else t

/-- @fonte tu_iva 118 7
Further information may be requested (reply within one month); the decision
is in any case due within eight months of receipt of the claim. -/
def termineDecisione (p : ProceduraRimborsoUE) : Data :=
  if p.ulterioreRichiesta then p.ricezione.addMesi 8 else termineDecisioneConInfo p

/-- @fonte tu_iva 118 8
Refund within ten working days of the decision deadline (c. 5, or cc. 6–7).
`lavorativo` (calendar of working days) is an input. -/
def termineRimborsoUE (lavorativo : Data → Bool) (p : ProceduraRimborsoUE) : Data :=
  let d := termineDecisione p
  let giorni := ((List.range 40).map fun (i : Nat) => d.addGiorni (Int.ofNat i + 1)).filter lavorativo
  (giorni.drop 9).head?.getD (d.addGiorni 14)

/-- @fonte tu_iva 118 9
Interest at the art. 116 c. 1 rate (2%) from the day after the c. 8 deadline;
none if the applicant does not reply in time, nor until additional documents
arrive. -/
def interessiRimborsoUE (lavorativo : Data → Bool) (p : ProceduraRimborsoUE) (importo : Euro)
    (pagamento : Data) (rispostaInRitardo : Bool) (arrivoDocumenti : Option Data) : Euro :=
  if rispostaInRitardo then 0 else
  let dal := (termineRimborsoUE lavorativo p).addGiorni 1
  let dal := match arrivoDocumenti with
    | some a => if decide (dal < a) then a else dal
    | none => dal
  importo * 2 * max 0 (pagamento.toGiorno - dal.toGiorno) / (100 * 365)

/-- @fonte tu_iva 118 10
Refund paid in Italy or, on request, in another Member State, reduced by the
transfer costs. -/
def importoErogatoUE (rimborso speseTrasferimento : Euro) (altroStato : Bool) : Euro :=
  if altroStato then rimborso - speseTrasferimento else rimborso

/-- @fonte tu_iva 118 11
Undue refunds are returned «entro sessanta giorni dalla notifica di apposito
provvedimento». (Second sentence suppressed by D.Lgs. 141/2026.) -/
def termineRestituzioneIndebitoUE (notifica : Data) : Data := notifica.addGiorni 60

/-- @fonte tu_iva 118 12
Pending repayment of the undue refund and penalties, further refunds are
suspended up to that amount. Returns the refund payable. -/
def rimborsoDopoCompensazione (nuovoRimborso dovutoIndebito : Euro) : Euro :=
  max 0 (nuovoRimborso - dovutoIndebito)

/-- @fonte tu_iva 118 13
The reasoned refusal is appealable before the tax courts. -/
def dinieghoImpugnabile : Bool := true

/-! ## Art. 119 — Rimborsi OSS -/

/-- Kinds of OSS excess (cc. 1–3). -/
inductive EccedenzaOSS
  | ripartizione (data : Data)                      -- c. 1
  | controlliAutomatici (conclusione : Data) (finoAl2018 : Bool) (trattenutoStatoId : Euro)  -- c. 2
  | rimborsoStatoConsumo (comunicazione : Data)     -- c. 3

/-- @fonte tu_iva 119 1
Excess payments by OSS/IOSS subjects (artt. 149–151) found on allocation among
consumption States are refunded «entro trenta giorni dalla data di
ripartizione». -/
def termineRimborsoOSS : EccedenzaOSS → Data
  | .ripartizione d => d.addGiorni 30
  | .controlliAutomatici d _ _ => d.addGiorni 30
  | .rimborsoStatoConsumo d => d.addGiorni 30

/-- @fonte tu_iva 119 2
Excess payments by art. 152 subjects found by automatic checks are refunded
within thirty days; for periods up to 2018 net of sums withheld by the State
of identification (art. 46(3) Reg. 904/2010). -/
def importoRimborsoArt152 (eccedenza : Euro) : EccedenzaOSS → Euro
  | .controlliAutomatici _ true trattenuto => eccedenza - trattenuto
  | _ => eccedenza

/-- @fonte tu_iva 119 3
When a consumption State has refunded an excess for periods up to 2018 to an
Italian OSS subject, the Agenzia returns within thirty days the share it
withheld. -/
def restituzioneQuotaTrattenuta (periodoFinoAl2018 : Bool) (trattenuto : Euro) : Euro :=
  if periodoFinoAl2018 then trattenuto else 0

/-- @fonte tu_iva 119 4
Interest at the art. 116 c. 1 rate from the 31st day after a) allocation,
b) end of automatic checks, c) receipt of the consumption State's notice. -/
def decorrenzaInteressiOSS : EccedenzaOSS → Data
  | .ripartizione d => d.addGiorni 31
  | .controlliAutomatici d _ _ => d.addGiorni 31
  | .rimborsoStatoConsumo d => d.addGiorni 31

/-- @fonte tu_iva 119 5
Refunds and interest paid by the competent office from a special account. -/
def ufficioRimborsiOSS : Ufficio := .agenziaEntrate

/-- @fonte tu_iva 119 6
No offset against registered debts (art. 108 TU versamenti) nor suspension
(art. 24 TU sanzioni) on these refunds. -/
def compensazioneSospensioneApplicabile (rimborsoOSS : Bool) : Bool := !rimborsoOSS

/-! ## Art. 120 — Rimborsi a soggetti extra-UE -/

/-- Facts about a non-EU applicant. -/
structure RichiedenteExtraUE where
  reciprocita : Bool
  aderenteOSSoIOSS : Bool
  /-- art. 118 c. 1 conditions (other than reciprocity) -/
  condizioniArt118 : Bool
  /-- purchases of movables and services inherent to the activity -/
  impostaBeniMobiliServiziInerenti : Euro

/-- @fonte tu_iva 120 1
Art. 118 c. 1 applies on reciprocity to non-EU businesses, only for tax on
movables and services inherent to their activity. -/
def rimborsoExtraUE (r : RichiedenteExtraUE) : Euro :=
  if r.condizioniArt118 && (r.reciprocita || r.aderenteOSSoIOSS) then r.impostaBeniMobiliServiziInerenti else 0

/-- @fonte tu_iva 120 2
OSS/IOSS members are refunded even without reciprocity and even if they made
operations in Italy under those regimes (encoded in `rimborsoExtraUE`). -/
def reciprocitaRichiesta (r : RichiedenteExtraUE) : Bool := !r.aderenteOSSoIOSS

/-- @fonte tu_iva 120 3
Refund within six months of the claim, eight with additional information;
refusal by reasoned, appealable measure within the same term. -/
def termineRimborsoExtraUE (ricezione : Data) (infoAggiuntive : Bool) : Data :=
  ricezione.addMesi (if infoAggiuntive then 8 else 6)

/-- @fonte tu_iva 120 4
Interest (art. 116 c. 1) from the day after the c. 3 deadline; none if the
information is not supplied within one month of notice, nor until additional
documents arrive. -/
def interessiExtraUE (importo : Euro) (ricezione pagamento : Data) (infoAggiuntive rispostaEntroMese : Bool)
    (arrivoDocumenti : Option Data := none) : Euro :=
  if infoAggiuntive && !rispostaEntroMese then 0 else
  let dal := (termineRimborsoExtraUE ricezione infoAggiuntive).addGiorni 1
  let dal := match arrivoDocumenti with
    | some a => if decide (dal < a) then a else dal
    | none => dal
  importo * 2 * max 0 (pagamento.toGiorno - dal.toGiorno) / (100 * 365)

/-- @fonte tu_iva 120 5
Undue refunds returned within sixty days of notice; further refunds suspended
until repayment and payment of the penalty. -/
def rimborsoExtraUESospeso (indebitoRestituito sanzionePagata : Bool) : Bool :=
  !(indebitoRestituito && sanzionePagata)

/-! ## Art. 121 — Requisiti soggettivi del gruppo IVA -/

/-- A candidate member of an IVA group. -/
structure Partecipante where
  id : Nat
  stabilitoInItalia : Bool
  esercenteImpresaArteProfessione : Bool
  /-- a) a seat or PE located abroad -/
  sedeOStabileEstero : Bool := false
  /-- b) business (or one of them) under judicial seizure, art. 670 c.p.c. -/
  aziendaSequestrata : Bool := false
  /-- c) insolvency proceedings of art. 129 c. 3, 3rd sentence -/
  proceduraConcorsuale : Bool := false
  /-- d) ordinary liquidation -/
  liquidazioneOrdinaria : Bool := false
  deriving Repr

/-- @fonte tu_iva 121 2
Excluded: a) foreign seats and PEs; b) seized businesses (even one of
several); c) subjects in the insolvency proceedings of art. 129 c. 3;
d) subjects in ordinary liquidation. -/
def escluso (p : Partecipante) : Bool :=
  p.sedeOStabileEstero || p.aziendaSequestrata || p.proceduraConcorsuale || p.liquidazioneOrdinaria

/-- @fonte tu_iva 121 1
Established taxable persons with financial, economic and organisational links
(art. 122) «possono divenire un unico soggetto passivo». -/
def puoPartecipare (p : Partecipante) (vincoli : Bool) : Bool :=
  p.stabilitoInItalia && p.esercenteImpresaArteProfessione && vincoli && !escluso p

/-! ## Art. 122 — Vincoli -/

/-- Control relation (art. 2359 c. 1 n. 1 c.c.) facts between two subjects. -/
structure FattiControllo where
  /-- control exists between them directly or indirectly, since this date -/
  controlloDiretto : Option Data
  /-- both controlled by the same entity, since this date -/
  controlloComune : Option Data
  controllanteResidenteOStatoScambioInfo : Bool
  /-- both in a banking group under art. 37-bis TUB -/
  gruppoBancario : Bool
  /-- link arises from debt-recovery shareholdings (TU redditi art. 122 c. 1) -/
  partecipazioniRecuperoCrediti : Bool := false

/-- @fonte tu_iva 122 1
Financial link: control under art. 2359 c. 1 n. 1 c.c. «almeno dal 1º luglio
dell'anno solare precedente», a) between them, or b) by the same controller
resident in Italy or in a State with effective exchange of information.
`anno` is the year of effect. -/
def vincoloFinanziarioControllo (f : FattiControllo) (anno : Int) : Bool :=
  let soglia : Data := ⟨anno - 1, 7, 1⟩
  (f.controlloDiretto.map fun d => decide (d ≤ soglia)).getD false ||
  ((f.controlloComune.map fun d => decide (d ≤ soglia)).getD false && f.controllanteResidenteOStatoScambioInfo)

/-- @fonte tu_iva 122 2
Financial link also within a banking group (art. 37-bis TUB). -/
def vincoloFinanziario (f : FattiControllo) (anno : Int) : Bool :=
  vincoloFinanziarioControllo f anno || f.gruppoBancario

/-- Forms of economic cooperation, c. 3. -/
structure FattiEconomici where
  stessoGenere : Bool         -- a)
  complementari : Bool        -- b)
  avvantaggiano : Bool        -- c)

/-- @fonte tu_iva 122 3
Economic link: at least one of a) same main activity, b) complementary or
interdependent activities, c) activities benefiting one or more of them. -/
def vincoloEconomicoFatti (e : FattiEconomici) : Bool := e.stessoGenere || e.complementari || e.avvantaggiano

/-- @fonte tu_iva 122 4
Organisational link: coordination in law (c.c. book V, title V, chapter IX)
or in fact between decision bodies, even by a third party. -/
def vincoloOrganizzativoFatti (dirittoCapoIX fatto : Bool) : Bool := dirittoCapoIX || fatto

/-- Outcome of an interpello under art. 11 c. 1 e) L. 212/2000. -/
inductive Interpello | nessuno | accolto | respinto
  deriving DecidableEq, Repr

/-- @fonte tu_iva 122 5
«Salvo quanto disposto dal comma 6, se tra i soggetti passivi intercorre il
vincolo finanziario …, si presumono sussistenti … anche i vincoli economico e
organizzativo». The presumption covers both links; c. 7 removes only the
economic one for debt-recovery shareholdings (see `vincoloEconomico`). -/
def vincoliPresunti (f : FattiControllo) (anno : Int) : Bool :=
  vincoloFinanziario f anno

/-- @fonte tu_iva 122 6
To prove the absence of the economic or organisational link an interpello is
filed with the Agenzia; an accepted ruling rebuts the presumption for the link
it concerns. -/
def presunzioneVinta (interpelloInsussistenza : Interpello) : Bool := interpelloInsussistenza == .accolto

/-- @fonte tu_iva 122 7
The economic link is «in ogni caso insussistente» when the financial link
arises from debt-recovery or debt-to-equity shareholdings (TU redditi art. 122
c. 1); its existence may be shown only by interpello. Otherwise it is presumed
from the financial link (c. 5) unless an interpello on its absence is accepted
(c. 6), and without a financial link it rests on the c. 3 facts. -/
def vincoloEconomico (f : FattiControllo) (anno : Int) (e : FattiEconomici)
    (interpelloInsussistenza interpelloSussistenza : Interpello) : Bool :=
  if f.partecipazioniRecuperoCrediti && vincoloFinanziario f anno then interpelloSussistenza == .accolto
  else if vincoliPresunti f anno then !presunzioneVinta interpelloInsussistenza
  else vincoloEconomicoFatti e

/-- @fonte tu_iva 122 5
Organisational link: presumed from the financial link (c. 5, not affected by
c. 7) unless an interpello on its absence is accepted (c. 6); otherwise the
c. 4 facts. -/
def vincoloOrganizzativo (f : FattiControllo) (anno : Int) (dirittoCapoIX fatto : Bool)
    (interpelloInsussistenzaOrg : Interpello) : Bool :=
  if vincoliPresunti f anno then !presunzioneVinta interpelloInsussistenzaOrg
  else vincoloOrganizzativoFatti dirittoCapoIX fatto

/-- All three links for a pair (cc. 1–7); separate interpelli on the absence
of the economic and of the organisational link. -/
def vincoliCongiunti (f : FattiControllo) (anno : Int) (e : FattiEconomici) (dirittoCapoIX fatto : Bool)
    (intInsussistenzaEcon intSussistenza intInsussistenzaOrg : Interpello) : Bool :=
  vincoloFinanziario f anno && vincoloEconomico f anno e intInsussistenzaEcon intSussistenza &&
  vincoloOrganizzativo f anno dirittoCapoIX fatto intInsussistenzaOrg

theorem es122c7_organizzativoPresunto :
    vincoloOrganizzativo ⟨some ⟨2020, 1, 1⟩, none, true, false, true⟩ 2027 false false .nessuno = true := by decide

/-! ## Art. 123 — Costituzione del gruppo IVA -/

/-- @fonte tu_iva 123 1
The group is formed by an option of «tutti i soggetti passivi» meeting the
links; if one fails to opt: a) the actual tax advantage is recovered from the
group; b) the group ceases from the year after the finding, unless they opt.
Returns (all opted, group continues next year). -/
def opzioneTotalitaria (aventiVincoli optanti : List Nat) : Bool :=
  aventiVincoli.all optanti.contains

def gruppoCessaPerMancataOpzione (tuttiOptano accertato : Bool) (annoAccertamento : Int) : Option Int :=
  if !tuttiOptano && accertato then some (annoAccertamento + 1) else none

/-- Option declaration, c. 2 a)–f). -/
structure DichiarazioneGruppo where
  denominazione : Option String              -- a)
  datiRappresentanteEPartecipanti : Bool     -- b)
  attestazioneVincoli : Bool                 -- c)
  attivita : List String                     -- d)
  elezioneDomicilio : Bool                   -- e)
  sottoscrizioni : Bool                      -- f)
  presentazione : Data

/-- @fonte tu_iva 123 2
The representative files online the art. 131 c. 5 declaration showing a)–f);
the election of domicile is irrevocable until the assessment term for the last
year of the option expires. -/
def dichiarazioneGruppoCompleta (d : DichiarazioneGruppo) : Bool :=
  d.denominazione.isSome && d.datiRappresentanteEPartecipanti && d.attestazioneVincoli &&
  !d.attivita.isEmpty && d.elezioneDomicilio && d.sottoscrizioni

/-- @fonte tu_iva 123 3
Filed 1 Jan–30 Sep: effect from the next year; 1 Oct–31 Dec: from the second
next year. -/
def annoEfficacia (presentazione : Data) : Int :=
  if presentazione.mese ≤ 9 then presentazione.anno + 1 else presentazione.anno + 2

/-- @fonte tu_iva 123 4
While the links last the option binds for three years from the year of effect,
then renews yearly until revoked (art. 128); c. 1 b) stays. -/
def opzioneVincolante (annoEffetto anno : Int) (vincoliPermangono : Bool) (annoRevoca : Option Int) : Bool :=
  vincoliPermangono && anno ≥ annoEffetto &&
  (anno < annoEffetto + 3 || (annoRevoca.map fun r => decide (anno < r)).getD true)

/-- @fonte tu_iva 123 5
Subjects for whom the links arise during the option join from the next year;
the declaration is due by the 90th day after the links arise; failing
inclusion, c. 1 second sentence applies. Returns (year of joining, deadline). -/
def ingressoSuccessivo (instaurazione : Data) : Int × Data :=
  (instaurazione.anno + 1, instaurazione.addGiorni 90)

/-! ## Art. 124 — Operazioni del gruppo IVA -/

/-- A party to a supply, seen from an IVA group. -/
inductive ParteOperazione
  | membro (gruppo : Nat)
  | esterno
  /-- a foreign seat/PE of a member of group `g` -/
  | sedeEsteraDiMembro (gruppo : Nat)
  /-- an Italian seat/PE of a member of a group formed in another Member State -/
  | sedeItalianaDiMembroGruppoUE (gruppoUE : Nat)
  deriving DecidableEq, Repr

/-- Treatment of a supply. -/
inductive Trattamento
  | irrilevante                       -- c. 1
  | gruppoVersoEsterno (g : Nat)       -- cc. 2, 7
  | esternoVersoGruppo (g : Nat)       -- cc. 3, 8
  | gruppoUEVersoEsterno (g : Nat)     -- c. 10
  | esternoVersoGruppoUE (g : Nat)     -- c. 9
  | ordinaria
  deriving DecidableEq, Repr

/-- @fonte tu_iva 124 1
Supplies between members of the same group «non sono considerate cessioni di
beni e prestazioni di servizi» (artt. 5, 10). -/
def trattamentoInterno (da a : ParteOperazione) : Option Trattamento :=
  match da, a with
  | .membro g, .membro h => if g == h then some .irrilevante else none
  | _, _ => none

/-- @fonte tu_iva 124 2
A member's supply to a non-member is made by the group. -/
def trattamentoVersoEsterno (da a : ParteOperazione) : Option Trattamento :=
  match da, a with
  | .membro g, .membro h => if g == h then none else some (.gruppoVersoEsterno g)
  | .membro g, _ => some (.gruppoVersoEsterno g)
  | _, _ => none

/-- @fonte tu_iva 124 3
A non-member's supply to a member is made to the group. -/
def trattamentoDaEsterno (da a : ParteOperazione) : Option Trattamento :=
  match da, a with
  | .membro _, _ => none
  | _, .membro g => some (.esternoVersoGruppo g)
  | _, _ => none

/-- @fonte tu_iva 124 7
A member seat/PE supplying its own foreign PE or seat: by the group to a
non-member. -/
def trattamentoVersoSedeEstera (da a : ParteOperazione) : Option Trattamento :=
  match da, a with
  | .membro g, .sedeEsteraDiMembro h => if g == h then some (.gruppoVersoEsterno g) else none
  | _, _ => none

/-- @fonte tu_iva 124 8
Its foreign PE or seat supplying the member: to the group by a non-member. -/
def trattamentoDaSedeEstera (da a : ParteOperazione) : Option Trattamento :=
  match da, a with
  | .sedeEsteraDiMembro h, .membro g => if g == h then some (.esternoVersoGruppo g) else none
  | _, _ => none

/-- @fonte tu_iva 124 9
An Italian seat/PE supplying its seat/PE that belongs to a group formed in
another Member State: to that group by a non-member. -/
def trattamentoVersoGruppoUE (daSedeItaliana : Bool) (aGruppoUE : Option Nat) : Option Trattamento :=
  if daSedeItaliana then aGruppoUE.map .esternoVersoGruppoUE else none

/-- @fonte tu_iva 124 10
A seat/PE belonging to a group of another Member State supplying its Italian
seat/PE: by that group to a non-member. -/
def trattamentoDaGruppoUE (daGruppoUE : Option Nat) (aSedeItaliana : Bool) : Option Trattamento :=
  if aSedeItaliana then daGruppoUE.map .gruppoUEVersoEsterno else none

/-- Combined treatment of cc. 1–3, 7–8. -/
def trattamento (da a : ParteOperazione) : Trattamento :=
  (trattamentoInterno da a <|> trattamentoVersoSedeEstera da a <|> trattamentoDaSedeEstera da a <|>
   trattamentoVersoEsterno da a <|> trattamentoDaEsterno da a).getD .ordinaria

/-- @fonte tu_iva 124 5
For c. 4 the art. 37 c. 2 test (deduction percentage ≤ 10% in the previous
three years) uses, per year, a) the member's percentage for years before the
group's first year, b) the group's percentage for group years. -/
def percentualiTriennio (annoGruppo : Int) (anni : List Int) (pctConsorziato pctGruppo : Int → Int) : List Int :=
  anni.map fun y => if y < annoGruppo then pctConsorziato y else pctGruppo y

def condizioneArt37c2 (annoGruppo anno : Int) (pctConsorziato pctGruppo : Int → Int) : Bool :=
  (percentualiTriennio annoGruppo [anno - 3, anno - 2, anno - 1] pctConsorziato pctGruppo).all (· ≤ 10)

/-- @fonte tu_iva 124 4
Services by a non-member consortium to a group, when the customer is a
consortium member in the group, get the art. 37 c. 2 regime under c. 5. -/
def regimeConsorzi (consorzioNonMembro committenteConsorziatoNelGruppo : Bool)
    (annoGruppo anno : Int) (pctConsorziato pctGruppo : Int → Int) : Bool :=
  consorzioNonMembro && committenteConsorziatoNelGruppo && condizioneArt37c2 annoGruppo anno pctConsorziato pctGruppo

/-- @fonte tu_iva 124 6
IVA obligations and rights are borne by and accrue to the group. -/
def titolareObblighi (g : Nat) : ParteOperazione := .membro g

/-- @fonte tu_iva 124 11
Base of cc. 7–10 operations, when there is consideration: art. 27 cc. 1, 3
(the consideration); the art. 27 amount is computed in
`Collegamenti.baseImponibileSediC`. -/
def baseImponibileSedi (corrispettivo : Option Euro) (baseArt27 : Euro) : Option Euro :=
  corrispettivo.map fun _ => baseArt27

/-! ## Art. 125 — Eccedenze antecedenti -/

/-- @fonte tu_iva 125 1
The excess from the year before joining does not pass to the group; it can be
refunded even without art. 114 conditions or offset, except the part equal to
the IVA payments made for that year (to which the first sentence does not
apply, so it is not kept outside the group). Returns (part refundable or
offsettable by the member, part equal to the payments). -/
def eccedenzaPreGruppo (eccedenza versamentiAnno : Euro) : Euro × Euro :=
  let vincolata := min eccedenza versamentiAnno
  (eccedenza - vincolata, vincolata)

/-!
@nonnormativo tu_iva 117 4 delegation to a provvedimento of the Agenzia (competent office, procedure, information exchange)
@nonnormativo tu_iva 118 14 delegation to a provvedimento of the Agenzia (competent office, modalities, terms)
@nonnormativo tu_iva 120 6 delegation to a provvedimento of the Agenzia (modalities, terms, competent office)
-/

theorem es123 : annoEfficacia ⟨2026, 10, 1⟩ = 2028 := by decide
theorem es124 : trattamento (.membro 1) (.membro 1) = .irrilevante := by decide
theorem es125 : eccedenzaPreGruppo 1000 300 = (700, 300) := by decide

end LeanLeggi.Codice.Iva.ParteB
