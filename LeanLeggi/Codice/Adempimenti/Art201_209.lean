import LeanLeggi.Codice.Adempimenti.VocabolarioB
/-!
# TU adempimenti e accertamento, artt. 201–209
Mandatory disclosure of cross-border arrangements (DAC6).
-/
namespace LeanLeggi.Codice.Adempimenti.ParteB
open LeanLeggi.Codice

/-! ## Art. 201 -/

/-- @fonte tu_adempimenti 201 1
The section governs mandatory automatic exchange of information on
reportable cross-border arrangements reported by the subjects of art. 203,
with EU authorities and other jurisdictions under agreements. -/
def controparteScambioAmmessa (statoUE accordoInVigore : Bool) : Bool := statoUE || accordoInVigore

/-! ## Art. 202 — Definizioni -/

/-- A participant in a scheme (for art. 202 c. 1 a)). -/
structure Partecipante where
  residenteItalia : Bool
  residenteEstero : Bool
  /-- carries on activity abroad through a PE there, and the scheme concerns it -/
  soEsteraCoinvolta : Bool
  /-- carries on activity in a foreign jurisdiction without residence or PE -/
  attivitaEsteraSenzaSO : Bool

/-- A scheme, agreement or project concerning Italy and ≥ 1 foreign jurisdiction. -/
structure Schema where
  riguardaItaliaEdEstero : Bool
  partecipanti : List Partecipante
  /-- may alter AEOI or beneficial ownership identification -/
  alteraScambioOTitolare : Bool
  /-- hallmarks of annex 2 present (indices) -/
  elementiDistintivi : List String
  /-- can be offered to several taxpayers without substantial change -/
  replicabileSenzaModifiche : Bool

/-- @fonte tu_adempimenti 202 1 a
Cross-border arrangement: concerns Italy and ≥ 1 foreign jurisdiction and
at least one of 1)–5) holds. -/
def meccanismoTransfrontaliero (s : Schema) : Bool :=
  s.riguardaItaliaEdEstero &&
  (s.partecipanti.any (fun p => !p.residenteItalia) ||                 -- 1)
   s.partecipanti.any (fun p => p.residenteItalia && p.residenteEstero) || -- 2)
   s.partecipanti.any (·.soEsteraCoinvolta) ||                          -- 3)
   s.partecipanti.any (·.attivitaEsteraSenzaSO) ||                      -- 4)
   s.alteraScambioOTitolare)                                            -- 5)

/-- @fonte tu_adempimenti 202 1 b
«partecipante: l'intermediario o il contribuente». -/
inductive RuoloPartecipante | intermediario | contribuente
  deriving DecidableEq, Repr

/-- Facts on an intermediary. -/
structure Intermediario where
  /-- designs, markets, organises, makes available or manages implementation -/
  promotore : Bool
  /-- provides aid, assistance or advice -/
  assistenza : Bool
  /-- knows or could reasonably be expected to know the scheme is reportable -/
  sapeva : Bool
  residenteItalia : Bool
  soItaliaFornisceServizi : Bool
  costituitoLeggeItaliana : Bool
  iscrittoAssociazioneProfessionaleItalia : Bool

/-- @fonte tu_adempimenti 202 1 c
Intermediary: the promoter, or the service provider who knows or has
reasonable ground to conclude the arrangement is reportable; bound to report
if 1) resident, 2) Italian PE providing the services, 3) incorporated or
governed by Italian law, or 4) member of an Italian professional association. -/
def intermediario (i : Intermediario) : Bool := i.promotore || (i.assistenza && i.sapeva)

def intermediarioObbligato (i : Intermediario) : Bool :=
  intermediario i && (i.residenteItalia || i.soItaliaFornisceServizi || i.costituitoLeggeItaliana ||
    i.iscrittoAssociazioneProfessionaleItalia)

/-- Facts on a relevant taxpayer. -/
structure Contribuente where
  attuaOBeneficiario : Bool
  residenteItalia : Bool
  soItaliaBeneficia : Bool
  redditiProdottiItalia : Bool
  attivitaInItalia : Bool

/-- @fonte tu_adempimenti 202 1 d
Taxpayer: who implements or is offered the arrangement; bound to report if
1) resident, 2) Italian PE benefiting, 3) otherwise earns income produced in
Italy, 4) otherwise carries on activity in Italy. -/
def contribuenteObbligato (c : Contribuente) : Bool :=
  c.attuaOBeneficiario &&
    (c.residenteItalia || c.soItaliaBeneficia || c.redditiProdottiItalia || c.attivitaInItalia)

/-- Links between two businesses, in percent. -/
structure Legame where
  influenzaDominanteDM2018 : Bool
  /-- capital/equity share, own plus family members of art. 5 c. 5 TU redditi (c. 2) -/
  quotaCapitale : Nat
  quotaCapitaleFamiliari : Nat := 0
  dirittiVoto : Nat
  dirittiVotoFamiliari : Nat := 0
  quotaUtili : Nat

/-- @fonte tu_adempimenti 202 1 e
Associated enterprise: 1) dominant influence (art. 2 DM 14 May 2018);
2) > 25% of capital; 3) > 25% of voting rights (> 50% counts as 100%);
4) at least 25% of profits.
@fonte tu_adempimenti 202 2
Shares and votes of family members (art. 5 c. 5 TU redditi) are counted. -/
def impresaAssociata (l : Legame) : Bool :=
  let cap := l.quotaCapitale + l.quotaCapitaleFamiliari
  let voti0 := l.dirittiVoto + l.dirittiVotoFamiliari
  let voti := if voti0 > 50 then 100 else voti0
  l.influenzaDominanteDM2018 || cap > 25 || voti > 25 || l.quotaUtili ≥ 25

/-- @fonte tu_adempimenti 202 1 f
Hallmark: a risk indicator listed in annex 2. -/
def haElementoDistintivo (s : Schema) : Bool := !s.elementiDistintivi.isEmpty

/-- @fonte tu_adempimenti 202 1 g
@fonte tu_adempimenti 202 1 h
Marketable arrangement: can be offered to several taxpayers without
substantial change; bespoke = any other. -/
inductive TipoMeccanismo | commerciabile | suMisura
  deriving DecidableEq, Repr

def tipoMeccanismo (s : Schema) : TipoMeccanismo :=
  if s.replicabileSenzaModifiche then .commerciabile else .suMisura

/-- @fonte tu_adempimenti 202 1 i
Tax advantage: one of the main benefits, of a tax nature, reasonably
expected from the arrangement, given facts and circumstances. -/
def vantaggioFiscale (vantaggiPrincipali : List (String × Bool)) : Bool :=
  vantaggiPrincipali.any (·.2)

/-- @fonte tu_adempimenti 202 1 l
NIF: a tax identification code or, failing that, a functional equivalent. -/
def nif (codice equivalente : Option String) : Option String := codice <|> equivalente

/-! ## Art. 203 — Obblighi ed esoneri -/

/-- Facts for the reporting duty of one person. -/
structure FattiComunicazione where
  ruolo : RuoloPartecipante
  /-- proves the same information was reported by another intermediary/taxpayer
  to the Agenzia or an EU/agreement authority (cc. 3, 10) -/
  provaComunicazioneAltri : Bool
  /-- information received from the client or obtained in legal assessment/defence (c. 4) -/
  segretoProfessionale : Bool
  /-- reporting may reveal own criminal liability (cc. 5, 9) -/
  rischioPenale : Bool
  /-- c. 7: there is an intermediary bound to report -/
  esisteIntermediario : Bool
  /-- c. 7: the intermediary gave the taxpayer proof of the report -/
  documentazioneDaIntermediario : Bool
  /-- c. 8: role among several taxpayers -/
  haConcordatoConIntermediario : Bool
  haGestitoAttuazione : Bool
  altroContribuenteHaConcordato : Bool
  /-- art. 204: proves reporting to another Member State -/
  provaComunicazioneAltroStatoUE : Bool
  /-- c. 8: there are several relevant taxpayers for the arrangement -/
  piuContribuenti : Bool := false

/-- @fonte tu_adempimenti 203 1
@fonte tu_adempimenti 203 2
@fonte tu_adempimenti 203 3
@fonte tu_adempimenti 203 4
@fonte tu_adempimenti 203 5
@fonte tu_adempimenti 203 7
@fonte tu_adempimenti 203 8
@fonte tu_adempimenti 203 9
@fonte tu_adempimenti 203 10
Intermediaries and taxpayers report (c. 1); each intermediary involved
(c. 2), unless it proves another reported (c. 3), legal privilege (c. 4) or
self-incrimination (c. 5). The taxpayer reports where there is no
intermediary or no proof of report from it (c. 7); among several
taxpayers, the one who agreed the scheme with the intermediary, otherwise
the one who managed implementation (c. 8); exempt on self-incrimination
(c. 9) or proof of another taxpayer's report (c. 10). -/
def obbligoComunicazione (f : FattiComunicazione) : Bool :=
  match f.ruolo with
  | .intermediario => !f.provaComunicazioneAltri && !f.segretoProfessionale && !f.rischioPenale
  | .contribuente =>
    let tenuto := !f.esisteIntermediario || !f.documentazioneDaIntermediario
    -- c. 8 picks one taxpayer only «in presenza di piu' contribuenti»
    let designato := !f.piuContribuenti || f.haConcordatoConIntermediario ||
      (!f.altroContribuenteHaConcordato && f.haGestitoAttuazione)
    tenuto && designato && !f.rischioPenale && !f.provaComunicazioneAltri

/-- @fonte tu_adempimenti 203 4
Good-faith reports for the section's purposes do not breach contractual or
legal confidentiality limits and give rise to no liability of any kind. -/
def responsabilitaPerComunicazione (buonaFede finalitaSezione : Bool) : Bool :=
  !(buonaFede && finalitaSezione)

/-- @fonte tu_adempimenti 203 6
When exempt under cc. 4–5 the intermediary must inform «senza indugio» its
client if an intermediary, otherwise the taxpayer concerned. Returns whom to
inform. -/
def destinatarioInformativa (f : FattiComunicazione) (clienteIntermediario : Bool) : Option RuoloPartecipante :=
  if f.ruolo == .intermediario && (f.segretoProfessionale || f.rischioPenale) then
    some (if clienteIntermediario then .intermediario else .contribuente)
  else none

/-! ## Art. 204 -/

/-- @fonte tu_adempimenti 204 1
Where the same arrangement must be reported in more Member States, the
person is exempt in Italy if it proves the report to another State's
authority under art. 8-bis-ter (3), (4), (7), (8) dir. 2011/16. -/
def obbligoVersoAgenzia (f : FattiComunicazione) : Bool :=
  obbligoComunicazione f && !f.provaComunicazioneAltroStatoUE

/-! ## Art. 205 -/

/-- @fonte tu_adempimenti 205 1
«soggetto all'obbligo di comunicazione se sussiste almeno uno degli elementi
distintivi». -/
def meccanismoDaComunicare (s : Schema) : Bool :=
  meccanismoTransfrontaliero s && haElementoDistintivo s

/-- @fonte tu_adempimenti 205 3
Silence of the administration «non implica l'accettazione della validita' o
del trattamento fiscale». Silence never counts as acceptance. -/
def accettazioneDaSilenzio (_silenzio : Bool) : Bool := false

/-! ## Art. 206 — Oggetto della comunicazione -/

/-- Items of the report (c. 1 a)–h)). -/
inductive VoceComunicazione
  | a_identificazione | b_elementiDistintivi | c_sintesi | d_dataAvvio | e_disposizioniNazionali
  | f_valore | g_giurisdizioni | h_altriSoggetti
  deriving DecidableEq, Repr

def vociComunicazione : List VoceComunicazione :=
  [.a_identificazione, .b_elementiDistintivi, .c_sintesi, .d_dataAvvio, .e_disposizioniNazionali,
   .f_valore, .g_giurisdizioni, .h_altriSoggetti]

/-- @fonte tu_adempimenti 206 1 a
@fonte tu_adempimenti 206 1 b
@fonte tu_adempimenti 206 1 c
@fonte tu_adempimenti 206 1 d
@fonte tu_adempimenti 206 1 e
@fonte tu_adempimenti 206 1 f
@fonte tu_adempimenti 206 1 g
@fonte tu_adempimenti 206 1 h
Information to be reported: a) identity of non-exempt intermediaries and
taxpayers and associated enterprises; b) hallmarks; c) summary (without
trade or professional secrets or information against public policy);
d) start date; e) national provisions; f) value; g) jurisdictions;
h) any other person concerned.
@fonte tu_adempimenti 206 2
For intermediaries, only to the extent of their knowledge, possession or
control. Returns the items a reporting person must include. -/
def vociDovute (ruolo : RuoloPartecipante) (conosciute : VoceComunicazione → Bool) : List VoceComunicazione :=
  match ruolo with
  | .contribuente => vociComunicazione
  | .intermediario => vociComunicazione.filter conosciute

/-! ## Art. 207 — Termini -/

/-- @fonte tu_adempimenti 207 1 a
@fonte tu_adempimenti 207 1 b
Intermediaries report «entro trenta giorni a decorrere» from the day after
a) the arrangement is made available or implementation starts, or b) they
gave assistance or advice. Takes the earliest of the triggering events. -/
def terminePrimaComunicazione (eventi : List Data) : Option Data :=
  match eventi.map Data.toGiorno |>.min? with
  | some g => some (Data.ofGiorno (g + 30))
  | none => none

theorem termine_dac6 : terminePrimaComunicazione [⟨2026, 3, 10⟩] = some ⟨2026, 4, 9⟩ := by decide

/-- @fonte tu_adempimenti 207 2
For marketable arrangements, a periodic report «ogni tre mesi» updating
items a), d), g), h). -/
def vociRelazionePeriodica : List VoceComunicazione :=
  [.a_identificazione, .d_dataAvvio, .g_giurisdizioni, .h_altriSoggetti]

def mesiRelazionePeriodica (t : TipoMeccanismo) : Option Nat :=
  if t == .commerciabile then some 3 else none

/-- @fonte tu_adempimenti 207 3
The taxpayer reports within thirty days from the day after being informed
by the exempt intermediary. -/
def termineContribuente (informato : Data) : Data := informato.addGiorni 30

/-! ## Art. 208 — Scambio -/

/-- @fonte tu_adempimenti 208 1
@fonte tu_adempimenti 208 2
The Agenzia transmits to EU authorities «entro un mese a decorrere dalla fine
del trimestre» in which it received the information. -/
def termineTrasmissioneUE (ricezione : Data) : Data :=
  let meseFineTrim := ((ricezione.mese - 1) / 3) * 3 + 3
  let fine : Data := ⟨ricezione.anno, meseFineTrim, Data.giorniMese ricezione.anno meseFineTrim⟩
  fine.addMesi 1

theorem trasm_esempio : termineTrasmissioneUE ⟨2026, 2, 5⟩ = ⟨2026, 4, 30⟩ := by decide

/-- @fonte tu_adempimenti 208 3
Not transmitted if they may reveal trade, industrial or professional
secrets, commercial processes, or information contrary to public policy. -/
def trasmissibile (segreto ordinePubblico : Bool) : Bool := !segreto && !ordinePubblico

/-! ## Art. 209 — Conservazione -/

/-- @fonte tu_adempimenti 209 1 a
@fonte tu_adempimenti 209 1 b
Documents kept until 31 Dec of the fifth year after the report, or of the
seventh year after the year it was due, if omitted. -/
def termineConservazioneDAC6 (anno : Int) (omessa : Bool) : Data :=
  Data.fineAnno (anno + if omessa then 7 else 5)

/-!
@nonnormativo tu_adempimenti 205 2 delegation to MEF decree of technical rules and hallmark specification
@nonnormativo tu_adempimenti 207 4 delegation to the Agenzia director's measure of reporting modalities
-/

end LeanLeggi.Codice.Adempimenti.ParteB
