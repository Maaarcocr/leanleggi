import LeanLeggi.Codice.ImposteRedditi.VocabolarioB
/-!
# TU imposte sui redditi (D.Lgs. 117/2026), IRES: artt. 126–136
National tax group (consolidato nazionale).
-/
namespace LeanLeggi.Codice.ImposteRedditi.ParteB
open LeanLeggi.Codice

/-! ## Art. 129 — Requisito di controllo (first: used by art. 126) -/
namespace A129

inductive Forma | spa | sapa | srl | stabileOrganizzazioneUEeSEE | altro
  deriving DecidableEq

/-- A link of a control chain: (capital share with voting rights, profit share
net of non-voting shares), in parts per million. -/
structure Anello where
  capitale : Nat
  utile : Nat

/-- Share through a chain (demultiplication). -/
def quotaCatena (c : List Anello) (sel : Anello → Nat) : Nat :=
  c.foldl (fun acc a => acc * sel a / 1000000) 1000000

/-- @fonte tu_imposte_redditi 129 1
Controlled: spa, sapa, srl in whose
@fonte tu_imposte_redditi 129 1 a
capital (voting shares only) and
@fonte tu_imposte_redditi 129 1 b
profits (excluding non-voting shares' profit) the parent holds, directly or
indirectly «tenendo conto della eventuale demoltiplicazione», more than 50 %.
@fonte tu_imposte_redditi 129 2
Also Italian PEs (art. 183) of EU/EEA companies of analogous form meeting the
same requirements. -/
def controllata (f : Forma) (catena : List Anello) : Bool :=
  f != .altro && quotaCatena catena (·.capitale) > 500000 && quotaCatena catena (·.utile) > 500000

theorem demoltiplicazione :
    controllata .srl [⟨800000, 800000⟩, ⟨600000, 600000⟩] = false := by decide

/-- @fonte tu_imposte_redditi 129 3
«Il requisito del controllo di cui all'articolo 126, comma 1, deve sussistere
sin dall'inizio di ogni esercizio relativamente al quale la societa' o ente
controllante e la societa' controllata si avvalgono dell'esercizio
dell'opzione.» `controlloDal` = first day of the uninterrupted control (none
if there is no control). Days. -/
def requisitoTemporale (inizioEsercizio : Giorno) (controlloDal : Option Giorno) : Bool :=
  match controlloDal with
  | some d => d ≤ inizioEsercizio
  | none => false

/-- The requirement for every year of the option. -/
def requisitoTemporaleTuttiGliEsercizi (iniziEsercizi : List Giorno) (controlloDal : Option Giorno) : Bool :=
  iniziEsercizi.all fun i => requisitoTemporale i controlloDal

end A129

/-! ## Art. 126 — Soggetti ammessi -/
namespace A126

/-- @fonte tu_imposte_redditi 126 1
Parent and each subsidiary among art. 82 c. 1 a), b) subjects, linked by
control under art. 2359 c. 1 n. 1 c.c. with the art. 129 requirements, may
jointly opt for group taxation. -/
def ammessiResidenti (controllante controllata : SoggettoIres) (controllo129 : Bool) : Bool :=
  (controllante == .societaResidente || controllante == .enteCommerciale) &&
  (controllata == .societaResidente || controllata == .enteCommerciale) && controllo129

/-- @fonte tu_imposte_redditi 126 2
Non-residents may opt as parents if
@fonte tu_imposte_redditi 126 2 a
resident in a treaty country and
@fonte tu_imposte_redditi 126 2 b
carrying on business in Italy through a PE (art. 183), which becomes the
consolidating entity. -/
def controllanteNonResidente (paeseConvenzione stabileOrganizzazione : Bool) : Bool :=
  paeseConvenzione && stabileOrganizzazione

/-- Facts for the designation by an EU/EEA parent, c. 3. -/
structure Designazione where
  /-- parent without Italian PE, EU/EEA with exchange of information,
  form analogous to art. 82 c. 1 a), b) -/
  controllanteUEAmmessa : Bool
  /-- designated subsidiary controlled under art. 129 (tested on the parent, b)) -/
  controllataDesignataControllata : Bool
  /-- c) the designation assumes subsidiarily the art. 135 liability -/
  designazioneConResponsabilita : Bool
  /-- the designated company does not opt with companies holding shares in it -/
  nonConPropriSoci : Bool

/-- @fonte tu_imposte_redditi 126 3
EU/EEA parents without PE may designate a resident (or c. 4) subsidiary to opt
with the other subsidiaries;
@fonte tu_imposte_redditi 126 3 a
the designated company acquires all rights and duties of a parent;
@fonte tu_imposte_redditi 126 3 b
control tested on the foreign parent;
@fonte tu_imposte_redditi 126 3 c
effective only if the parent designates assuming subsidiary liability. -/
def designazioneValida (d : Designazione) : Bool :=
  d.controllanteUEAmmessa && d.controllataDesignataControllata && d.designazioneConResponsabilita &&
    d.nonConPropriSoci

/-- @fonte tu_imposte_redditi 126 3 d
On early interruption or revocation, the losses of the art. 131 return go only
to the subsidiaries that produced them (net of use) and that leave control,
by the parties' criteria. Returns the loss attributed to one subsidiary. -/
def perditaAttribuita (perditaProdotta perditaUtilizzata : Euro) (escono : Bool) : Euro :=
  if escono then max 0 (perditaProdotta - perditaUtilizzata) else 0

/-- @fonte tu_imposte_redditi 126 3 e
«se il requisito del controllo nei confronti della controllata designata cessa
per qualsiasi motivo prima del compimento del triennio, il soggetto
controllante non residente puo' designare, tra le controllate appartenenti al
medesimo consolidato, un'altra controllata residente avente le
caratteristiche di cui al presente comma senza che si interrompa la tassazione
di gruppo.» Returns whether the group continues. -/
def sostituzioneDesignata (controlloCessatoPrimaDelTriennio nuovaDesignataNelConsolidato
    nuovaDesignataResidenteIdonea : Bool) : Bool :=
  controlloCessatoPrimaDelTriennio && nuovaDesignataNelConsolidato && nuovaDesignataResidenteIdonea

/-- @fonte tu_imposte_redditi 126 3 e
«La nuova controllata designata assume le responsabilita' previste
dall'articolo 135 … relativamente ai precedenti periodi d'imposta …, in solido
con la societa' designata nei cui confronti cessa il requisito del
controllo.» Who answers as parent for a period: `true` = the new designated
company is liable for it (jointly with the old one when the period precedes the
substitution). Returns (new designated liable, old designated liable). -/
def responsabiliDopoSostituzione (periodo periodoSostituzione : Nat) : Bool × Bool :=
  if periodo < periodoSostituzione then (true, true) else (true, false)

/-- @fonte tu_imposte_redditi 126 4
«I soggetti di cui all'articolo 82, comma 1, lettera d), controllati ai sensi
dell'articolo 2359, primo comma, numero 1), del codice civile, possono
esercitare l'opzione … in qualita' di controllata mediante una stabile
organizzazione come definita dall'articolo 129, comma 2» (EU/EEA resident with
exchange of information, form analogous to c. 1, art. 129 requirements). -/
def controllataNonResidente (s : SoggettoIres) (controllo2359n1 : Bool) (f : A129.Forma)
    (catena : List A129.Anello) : Bool :=
  s == .nonResidente && controllo2359n1 && f == .stabileOrganizzazioneUEeSEE && A129.controllata f catena

/-- @fonte tu_imposte_redditi 126 5
While control lasts the option lasts three years and is irrevocable; it is
tacitly renewed each triennium unless revoked; on renewal the parent may
change the loss-attribution criterion of art. 132 c. 4; loss of control
triggers art. 132. Returns the year (0-based) of the triennium. -/
def annoNelTriennio (anniDallOpzione : Nat) : Nat := anniDallOpzione % 3

def revocabile (anniDallOpzione : Nat) : Bool := anniDallOpzione % 3 == 0 && anniDallOpzione > 0

end A126

/-! ## Art. 127 — Effetti dell'opzione -/
namespace A127

/-- A member's figures. -/
structure Membro where
  redditoNetto : Euro
  ritenute : Euro
  crediti : Euro
  acconti : Euro
  perditePreConsolidato : Euro

/-- @fonte tu_imposte_redditi 127 1
«un reddito complessivo globale corrispondente alla somma algebrica dei redditi
complessivi netti», subsidiaries «per l'intero importo indipendentemente dalla
quota di partecipazione»; the parent carries forward any group loss and pays
the single tax or gets the single refund. -/
def redditoGlobale (membri : List Membro) : Euro := somma (membri.map (·.redditoNetto))

/-- Single group tax (art. 86 rate), and group loss to carry forward. -/
def impostaGruppo (membri : List Membro) : Euro × Euro :=
  let r := redditoGlobale membri
  if r ≥ 0 then (pct r 24 100, 0) else (0, -r)

/-- @fonte tu_imposte_redditi 127 2 a
For the foreign tax credit (art. 185), «per reddito complessivo deve
intendersi il reddito complessivo globale»;
@fonte tu_imposte_redditi 127 2 b
the Italian tax limit is computed separately for each member and each State;
@fonte tu_imposte_redditi 127 2 c
on early interruption or revocation, carry-forward/back of art. 185 c. 6
excesses goes to the members that produced the foreign income.
Returns the creditable cap for one member and one State. -/
def limiteCredito (impostaItalianaGlobale redditoEsteroMembroStato redditoGlobale : Euro) : Euro :=
  if redditoGlobale ≤ 0 then 0 else impostaItalianaGlobale * redditoEsteroMembroStato / redditoGlobale

/-- @fonte tu_imposte_redditi 127 3
Pre-consolidation losses «possono essere utilizzate solo dalle societa' cui si
riferiscono»; pre-consolidation tax excesses can be used by the parent or by
the member. Returns the member's income net of its own old losses (80 % cap
of art. 93). -/
def redditoNettoPerditePregresse (m : Membro) : Euro :=
  if m.redditoNetto ≤ 0 then m.redditoNetto
  else m.redditoNetto - min m.perditePreConsolidato (pct m.redditoNetto 80 100)

/-- @fonte tu_imposte_redditi 127 4
Balance and advance payments «competono esclusivamente alla controllante»;
the advance is based on the previous group tax net of credits and
withholdings; in the first year on the sum of the members' individual
returns for the previous period. -/
def baseAcconto (primoEsercizio : Bool) (impostaNettaGruppoPrecedente : Euro)
    (impostaNettaSingolePrecedente : List Euro) : Euro :=
  if primoEsercizio then somma impostaNettaSingolePrecedente else impostaNettaGruppoPrecedente

/-- @fonte tu_imposte_redditi 127 5
Sums paid or received between members in return for tax advantages «non
concorrono alla formazione del reddito imponibile in quanto escluse». -/
def compensoVantaggiFiscali (_importo : Euro) : Euro := 0

end A127

/-! ## Art. 128 — Condizioni di efficacia -/
namespace A128

structure Condizioni where
  /-- each entity only as parent or only as subsidiary -/
  ruoloUnico : Bool
  /-- a) same financial year -/
  stessoEsercizio : Bool
  /-- b) joint exercise -/
  esercizioCongiunto : Bool
  /-- c) election of domicile at the parent for notices -/
  domicilioEletto : Bool
  /-- d) communicated in the return filed in the first period of the option -/
  comunicata : Bool

/-- @fonte tu_imposte_redditi 128 1
Each entity opts only as parent or only as subsidiary, and the option is
effective if
@fonte tu_imposte_redditi 128 1 a
same financial year,
@fonte tu_imposte_redditi 128 1 b
joint exercise,
@fonte tu_imposte_redditi 128 1 c
election of domicile at the parent (irrevocable until the assessment
deadline for the last consolidated year),
@fonte tu_imposte_redditi 128 1 d
communication in the return of the first period. -/
def efficace (c : Condizioni) : Bool :=
  c.ruoloUnico && c.stessoEsercizio && c.esercizioCongiunto && c.domicilioEletto && c.comunicata

/-- @fonte tu_imposte_redditi 128 2
The option is not lost when mergers, demergers or voluntary liquidation
create several tax periods within one financial year. -/
def mantieneEfficacia (piuPeriodiDaOperazioniStraordinarie : Bool) (efficacePrima : Bool) : Bool :=
  efficacePrima || (piuPeriodiDaOperazioniStraordinarie && efficacePrima)

end A128

/-! ## Art. 130 — Obblighi delle controllate -/
namespace A130

/-- @fonte tu_imposte_redditi 130 1 a
Each subsidiary files its return form to communicate its income, withholdings,
credits (incl. offsettable ones) and advances, with the schedule of old art.
109 c. 4 b) TUIR;
@fonte tu_imposte_redditi 130 1 b
gives data on assets transferred under old art. 123 TUIR neutrality, with the
residual book/tax difference;
@fonte tu_imposte_redditi 130 1 c
cooperates with the parent, also after the option. -/
structure Comunicazione where
  reddito : Euro
  ritenute : Euro
  detrazioniECrediti : Euro
  accontiVersati : Euro
  prospettoComponentiNegativi : Bool
  differenzeBeniNeutralita : Euro

def completa (c : Comunicazione) : Bool := c.prospettoComponentiNegativi

end A130

/-! ## Art. 131 — Obblighi della controllante -/
namespace A131

/-- @fonte tu_imposte_redditi 131 1
The parent files the group return, «calcolando il reddito complessivo globale
risultante dalla somma algebrica dei redditi complessivi netti dichiarati da
ciascuna», and liquidates the group tax. Returns the tax due net of the
members' withholdings, credits and advances. -/
def liquidazione (c : List A130.Comunicazione) : Euro :=
  let r := somma (c.map (·.reddito))
  pct (max 0 r) 24 100 - somma (c.map fun x => x.ritenute + x.detrazioniECrediti + x.accontiVersati)

end A131

/-! ## Art. 132 — Interruzione prima del triennio -/
namespace A132

/-- @fonte tu_imposte_redditi 132 1 a
On loss of control before three years, the parent's income is adjusted by the
interest deducted or not under old art. 97 c. 2 TUIR in the earlier years;
@fonte tu_imposte_redditi 132 1 b
and by the residual book/tax difference of assets transferred under old art.
123 TUIR (also if control is lost only over the seller or the buyer). -/
def rettificaControllante (interessiOld97 differenzeResidueNeutralita : Euro) : Euro :=
  interessiOld97 + differenzeResidueNeutralita

/-- @fonte tu_imposte_redditi 132 2 a
Within 30 days the parent tops up advances if short for the companies still
in the group;
@fonte tu_imposte_redditi 132 2 b
each leaving subsidiary tops up advances on its own income.
@fonte tu_imposte_redditi 132 3
In the same term, the parent may assign its excess payments to the leaving
subsidiaries. Returns (top-up due, days to pay). -/
def integrazioneAcconto (dovuto versato attribuitoDallaControllante : Euro) : Euro × Nat :=
  (max 0 (dovuto - versato - attribuitoDallaControllante), 30)

/-- @fonte tu_imposte_redditi 132 4
Group losses, refund claims and carried-forward excesses stay with the parent;
alternatively losses go, net of use, to the leaving companies that produced
them, by the criterion communicated with the option (or renewal).
@fonte tu_imposte_redditi 132 5
The parent communicates, within 30 days, the residual losses attributed to
each.
Returns (to parent, to the leaving company). -/
def ripartoPerdite (perditaGruppo perditaProdottaNettaUso : Euro) (criterioAttribuzione : Bool) : Euro × Euro :=
  if criterioAttribuzione then
    let a := min perditaGruppo perditaProdottaNettaUso; (perditaGruppo - a, a)
  else (perditaGruppo, 0)

/-- @fonte tu_imposte_redditi 132 6
Cc. 1–5 also apply when a subsidiary merges into an outside company; the
group continues after a merger of the parent with outsiders if all
requirements still hold (ruling possible).
@fonte tu_imposte_redditi 132 7
Without a favourable ruling, continuation must be reported in the return.
@parziale further interruption cases are left to the art. 136 decree -/
def continua (fusioneControllanteConEsterni requisitiPermangono : Bool) : Bool :=
  !fusioneControllanteConEsterni || requisitiPermangono

/-- @fonte tu_imposte_redditi 132 7
«La societa' o ente controllante che intende continuare ad avvalersi della
tassazione di gruppo ma non ha presentato l'istanza di interpello … ovvero,
avendola presentata, non ha ricevuto risposta positiva deve segnalare detta
circostanza nella dichiarazione dei redditi.» -/
def obbligoSegnalazione (intendeContinuare interpelloPresentato rispostaPositiva : Bool) : Bool :=
  intendeContinuare && !(interpelloPresentato && rispostaPositiva)

/-- @fonte tu_imposte_redditi 132 8
Art. 127 c. 5 also covers sums exchanged to compensate IRES burdens of the
interruption (excluded from income). -/
def compensoInterruzione (_importo : Euro) : Euro := 0

end A132

/-! ## Art. 133 — Revoca dell'opzione -/
namespace A133

/-- @fonte tu_imposte_redditi 133 1
Art. 132 c. 1 b) applies on revocation, also if it concerns only one of the
companies concerned. -/
def rettificaRevoca (differenzeResidueNeutralita : Euro) : Euro := differenzeResidueNeutralita

/-- @fonte tu_imposte_redditi 133 2
On revocation, advances are computed per company on its own income; art. 132
c. 4 applies; the parent communicates the losses attributed. -/
def accontoRevoca (impostaPropriaPrecedente : Euro) : Euro := impostaPropriaPrecedente

/-- @fonte tu_imposte_redditi 133 3
«L'articolo 127, comma 5, si applica anche relativamente alle somme percepite
o versate tra le societa' … per compensare gli oneri connessi con la revoca
della tassazione di gruppo relativi all'imposta sulle societa'»: they are
excluded from income. -/
def compensoRevoca (_importo : Euro) : Euro := A127.compensoVantaggiFiscali _importo

end A133

/-! ## Art. 134 — Limiti -/
namespace A134

/-- @fonte tu_imposte_redditi 134 1
Companies enjoying a reduced IRES rate cannot opt.
@fonte tu_imposte_redditi 134 2
Not allowed in liquidazione giudiziale and LCA; if exercised, it ceases «dall'
inizio dell'esercizio» of the declaration or order. -/
def ammessa (aliquotaRidotta liquidazioneGiudizialeOLca : Bool) : Bool :=
  !aliquotaRidotta && !liquidazioneGiudizialeOLca

end A134

/-! ## Art. 135 — Responsabilità -/
namespace A135

inductive Debito | maggioreImposta | sommeControlliAutomatici | sanzione | altreSanzioni
  deriving DecidableEq

/-- Who is liable for a debt arising from an adjustment of member `i`'s
income: (parent liable, subsidiary liable). -/
def responsabili (d : Debito) (rettificaSullaControllata : Bool) : Bool × Bool :=
  match d with
  | .maggioreImposta | .sommeControlliAutomatici => (true, rettificaSullaControllata)
  | .sanzione => (rettificaSullaControllata, true)
  | .altreSanzioni => (false, true)

/-- @fonte tu_imposte_redditi 135 1 a
The parent is liable for extra tax and interest on the global income;
@fonte tu_imposte_redditi 135 1 b
for sums due from automated and formal checks (artt. 245, 243 TU
adempimenti);
@fonte tu_imposte_redditi 135 1 c
for the obligations on global income;
@fonte tu_imposte_redditi 135 1 d
jointly for a sum equal to the c. 2 b) penalty.
@fonte tu_imposte_redditi 135 2 a
Each subsidiary is jointly liable for the extra tax and interest arising from
adjustments of its own income;
@fonte tu_imposte_redditi 135 2 b
liable for the related penalty;
@fonte tu_imposte_redditi 135 2 c
and for other penalties. -/
def controllanteResponsabile (d : Debito) (rettificaSullaControllata : Bool) : Bool :=
  (responsabili d rettificaSullaControllata).1

/-- @fonte tu_imposte_redditi 135 3
The parent's recourse against subsidiaries lapses if it does not send them
copies of the acts «entro il ventesimo giorno successivo alla notifica». -/
def rivalsaEfficace (giorniDallaNotifica : Nat) (copiaTrasmessa : Bool) : Bool :=
  copiaTrasmessa && giorniDallaNotifica ≤ 20

end A135

/-!
@nonnormativo tu_imposte_redditi 136 1 pure delegation: «Con decreto di natura non regolamentare del Ministro dell'economia e delle finanze sono adottate le disposizioni applicative della presente sezione»
-/

end LeanLeggi.Codice.ImposteRedditi.ParteB
