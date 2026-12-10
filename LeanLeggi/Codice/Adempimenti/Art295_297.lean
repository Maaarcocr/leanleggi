import LeanLeggi.Codice.Adempimenti.VocabolarioB
/-!
# TU adempimenti e accertamento, artt. 295–297
Enforceable assessment notices (accertamento esecutivo), official secrecy,
common provisions.
-/
namespace LeanLeggi.Codice.Adempimenti.ParteB
open LeanLeggi.Codice

/-! ## Art. 295 — Accertamento esecutivo -/

/-- Facts on an enforceable assessment notice. -/
structure AttoEsecutivo where
  notifica : Data
  /-- last day to appeal -/
  termineRicorso : Data
  ricorsoTempestivo : Bool
  /-- c. 1 c): well-founded danger to collection -/
  pericoloRiscossione : Bool
  /-- c. 1 b): assessment final (also after judgment) or recovery after loss of instalment plan -/
  definitivoODecadenzaRate : Bool

/-- Amount demanded by the notice. -/
inductive Intimazione | importoIntero | importoProvvisorioArt94
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 295 1 a
The notice (income taxes, IRAP, VAT) and the connected penalty measure
contain an order to pay within the appeal term the amounts stated or, on
timely appeal, provisionally the amounts of art. 94 TU versamenti; later
acts redetermining amounts (art. 353 c. 5; artt. 99 c. 4 and 126 TU
giustizia) or on finality also contain it, payable within sixty days of
receipt; the art. 38 TU sanzioni penalty does not apply to late or missing
payment of these sums. -/
def intimazione (a : AttoEsecutivo) : Intimazione :=
  if a.ricorsoTempestivo then .importoProvvisorioArt94 else .importoIntero

def termineAttoSuccessivo (ricevimento : Data) : Data := ricevimento.addGiorni 60
def sanzioneArt38SuIntimazione : Bool := false

/-- @fonte tu_adempimenti 295 1 b
@fonte tu_adempimenti 295 1 c
The acts become enforceable when the appeal term lapses; thirty days after
the last payment deadline collection passes to the collection agent
(c): with well-founded danger, even sixty days after notification, for the
whole amount). Enforcement is suspended for 180 days from the handover,
except precautionary actions, final assessments or loss of instalments, or
danger. Returns (handover date, end of suspension if any). -/
def affidamentoAgente (a : AttoEsecutivo) (terminePagamento : Data) : Data × Option Data :=
  let aff := if a.pericoloRiscossione then a.notifica.addGiorni 60 else terminePagamento.addGiorni 30
  let sosp := if a.pericoloRiscossione || a.definitivoODecadenzaRate then none else some (aff.addGiorni 180)
  (aff, sosp)

def esecutivo (a : AttoEsecutivo) (oggi : Data) : Bool := Data.lt a.termineRicorso oggi

/-- @fonte tu_adempimenti 295 1 b
@fonte tu_adempimenti 295 1 c
The agent informs the debtor by ordinary registered mail or e-mail that it
took over the sums, except in the danger case. -/
def informativaAgente (a : AttoEsecutivo) : Bool := !a.pericoloRiscossione

/-- @fonte tu_adempimenti 295 1 d
At handover and on new elements the office gives the agent (also on
request) all elements useful for collection. -/
def obbligoCollaborazioneUfficio (affidamento nuoviElementi richiestaAgente : Bool) : Bool :=
  affidamento || nuoviElementi || richiestaAgente

/-- @fonte tu_adempimenti 295 1 e
The agent enforces on the notice without a payment notice (cartella); the
extract of the act stands for the act; after one year from notification,
enforcement is preceded by the notice of art. 146 TU versamenti. -/
def serveAvvisoArt146 (notifica inizioEsecuzione : Data) : Bool :=
  Data.lt (notifica.addAnni 1) inizioEsecuzione

/-- @fonte tu_adempimenti 295 1 f
From the day after the appeal deadline, default interest (art. 111 TU
versamenti) accrues, computed from the day after notification; the agent's
fees under art. 209. Returns (date from which interest is charged, date
from which it is computed). -/
def interessiMora (a : AttoEsecutivo) : Data × Data :=
  (a.termineRicorso.addGiorni 1, a.notifica.addGiorni 1)

/-- @fonte tu_adempimenti 295 1 g
References to the roll and cartella mean these acts; instalments under art.
105 TU versamenti only after handover to the agent; on appeal art. 118
applies. -/
def dilazioneConcedibile (affidato : Bool) : Bool := affidato

/-- Acts covered by the regulatory rationalisation (c. 1 h)). -/
inductive AttoRazionalizzazione
  | recuperoCrediti            -- 1)
  | recuperoImporti            -- 2)
  | sanzioniArt18_20           -- 3)
  | rettificaArt299_309        -- 4)
  | accertamentoArt310         -- 5)
  | assicurazioniArt318        -- 6)
  | liquidazioneRegistroIpoBolloSuccFin (n : Nat)   -- 7.1)–7.5)
  | tasseAutomobilisticheEAddizionale (n : Nat)     -- 8.1)–8.2)
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 295 1 h
Regulations (art. 17 c. 2 l. 400/1988) progressively rationalise coercive
collection, including sums due on acts 1)–8).
@parziale delegation; only the scope list is encoded -/
def inAmbitoRazionalizzazione : AttoRazionalizzazione → Bool
  | .liquidazioneRegistroIpoBolloSuccFin n => 1 ≤ n && n ≤ 5
  | .tasseAutomobilisticheEAddizionale n => 1 ≤ n && n ≤ 2
  | _ => true

/-! ## Art. 296 — Segreto d'ufficio -/

/-- Recipients of information about an assessment. -/
inductive Destinatario
  | contribuenteORappresentante | personaleAmministrazione | guardiaFinanza
  | consiglieriComunali | controlloLegittimitaComuni | personaleComuniPartecipanti
  | autoritaUEIva | estraneo
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 296 1
@fonte tu_adempimenti 296 2
@fonte tu_adempimenti 296 3
Officials and GdF are bound to secrecy; communications to EU authorities for
VAT (dir. 2011/16, reg. 904/2010) are not a breach; any information on an
assessment given without a court order (save legal cases) to outsiders —
other than the listed persons — is a breach; communicating income-tax
return data is not. -/
def violazioneSegreto (d : Destinatario) (ordineGiudice casoLegge datiDichiarazione : Bool) : Bool :=
  d == .estraneo && !ordineGiudice && !casoLegge && !datiDichiarazione

/-! ## Art. 297 -/

/-- @fonte tu_adempimenti 297 1
Unless otherwise provided, the penal code, the code of criminal procedure,
l. 4/1929 and RDL 63/1926 apply to the assessment of violations and
penalties.
@parziale renvoi -/
def normeSussidiarie : List String :=
  ["codice penale", "codice di procedura penale", "legge 7 gennaio 1929, n. 4", "r.d.l. 3 gennaio 1926, n. 63"]

/-- @fonte tu_adempimenti 297 2
Twenty percent of the proceeds of pecuniary penalties go to the funds of the
assessing administration or corps. -/
def quotaFondiAccertatori (proventi : Euro) : Euro := pct proventi 20 100

end LeanLeggi.Codice.Adempimenti.ParteB
