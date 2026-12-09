import LeanLeggi.Codice.Versamenti.VocabolarioB
/-!
# TU versamenti e riscossione, Parte II, Titolo I: artt. 121–135
(entrate riscosse mediante ruolo; crediti degli enti previdenziali)

@nonnormativo tu_versamenti 129 2 saving clause («Resta fermo quanto disposto dall'articolo 13, comma 3, del decreto-legge 30 dicembre 1993, n. 557») with no rule of its own
@nonnormativo tu_versamenti 131 8 saving clause («Resta salvo quanto previsto dall'articolo 1 del decreto legislativo 18 dicembre 1997, n. 462»)
-/
namespace LeanLeggi.Codice.Versamenti.ParteB
open LeanLeggi.Codice

/-! ## Art. 121 — Entrate riscosse mediante ruolo -/

/-- @fonte tu_versamenti 121 1
«si effettua mediante ruolo la riscossione coattiva delle entrate dello Stato
… e di quelle degli altri enti pubblici, anche previdenziali, esclusi quelli
economici.» Compulsory collection by roll is the rule for these creditors. -/
def ruoloObbligatorio (c : Creditore) : Bool :=
  match c with
  | .stato | .agenziaFiscale | .autoritaIndipendente | .entePrevidenziale
  | .altroEntePubblicoNonEconomico => true
  | _ => false

/-- @fonte tu_versamenti 121 2
«Puo' essere effettuata mediante ruolo affidato all'agente della riscossione
la riscossione coattiva delle entrate delle regioni, delle province, anche
autonome, dei comuni e degli altri enti locali, nonche' quella della tariffa
di cui all'articolo 156 del decreto legislativo 3 aprile 2006, n. 152.» -/
def ruoloFacoltativo (c : Creditore) : Bool :=
  match c with
  | .regione | .provincia | .comune | .altroEnteLocale | .gestoreTariffaIdrica => true
  | _ => false

/-- Facts deciding whether a receivable is collected by roll (art. 121). -/
structure Fatti121 where
  creditore : Creditore
  /-- the local entity has chosen to entrust collection to the agente (c. 2) -/
  sceltaAffidamentoAgente : Bool := false
  /-- already collected by roll under the rules in force on 1 July 1999 (c. 3) -/
  giaARuoloAl1Luglio1999 : Bool := false
  /-- c. 4: MEF authorization for this type of credit of a public-owned spa,
  given after assessing its public relevance -/
  autorizzazioneMef : Bool := false
  valutataRilevanzaPubblica : Bool := false
  /-- c. 5: injunction under art. 2, primo comma, r.d. 639/1910 issued,
  vidimata and made enforceable -/
  ingiunzioneEsecutiva : Bool := false

/-- @fonte tu_versamenti 121 3
«Continua, comunque, a effettuarsi mediante ruolo la riscossione delle
entrate gia' riscosse con tale sistema in base alle disposizioni vigenti alla
data del 1° luglio 1999.» -/
def ruoloPerContinuita (f : Fatti121) : Bool := f.giaARuoloAl1Luglio1999

/-- @fonte tu_versamenti 121 4
«Il Ministro … puo' autorizzare la riscossione coattiva mediante ruolo di
specifiche tipologie di crediti delle societa' per azioni a partecipazione
pubblica, previa valutazione della rilevanza pubblica di tali crediti.» -/
def autorizzazioneSpaValida (f : Fatti121) : Bool :=
  f.creditore == .spaPartecipazionePubblica && f.autorizzazioneMef && f.valutataRilevanzaPubblica

/-- @fonte tu_versamenti 121 5
«la societa' interessata procede all'iscrizione a ruolo dopo aver emesso,
vidimato e reso esecutiva un'ingiunzione conforme all'articolo 2, primo
comma» del r.d. 639/1910. -/
def iscrizioneSpaAmmessa (f : Fatti121) : Bool :=
  autorizzazioneSpaValida f && f.ingiunzioneEsecutiva

/-- Art. 121 as a whole: the receivable is collected by roll. -/
def riscossaMedianteRuolo (f : Fatti121) : Bool :=
  ruoloObbligatorio f.creditore
  || (ruoloFacoltativo f.creditore && f.sceltaAffidamentoAgente)
  || ruoloPerContinuita f
  || iscrizioneSpaAmmessa f

/-! ## Artt. 122, 124–126, 130 — Which provisions apply to which revenue -/

/-- Articles named in art. 122 (the extension also covers whole parts of
the TU, given as a flag). -/
def articoliEstesi122 : List Nat := [75, 76, 77, 79, 83, 86]

/-- @fonte tu_versamenti 122 1
«le disposizioni di cui agli articoli 75, 76, 77, 79, 83, 86, alla parte I,
titolo IV, capo I e capo II, sezione I, e al titolo VI, si applicano … anche
alle entrate riscosse mediante ruolo a norma dell'articolo 121 e alle
relative sanzioni e accessori», «salvo quanto previsto dagli articoli
seguenti». `inPartiEstese` = the provision lies in parte I, titolo IV, capo
I or capo II sezione I, or in titolo VI. The competence of each creditor is
respected (not modelled). -/
def estensione122 (r : Rif) (inPartiEstese : Bool) (e : Entrata) (aRuolo : Bool) : Bool :=
  e.impostaRedditi || (aRuolo && (articoliEstesi122.contains r.art || inPartiEstese))

/-- @fonte tu_versamenti 124 1
«Le disposizioni previste dagli articoli 91, comma 3, e 101, comma 5, si
applicano esclusivamente alle entrate per la cui iscrizione a ruolo e'
previsto un termine di decadenza.» `true` = no restriction from art. 124. -/
def limite124 (r : Rif) (e : Entrata) : Bool :=
  if r = ⟨91, some 3⟩ || r = ⟨101, some 5⟩ then e.termineDecadenzaIscrizione else true

/-- Articles reserved to income taxes by art. 125. -/
def soloImposteRedditi125 : List Nat := [75, 76, 77, 83, 86, 113, 114, 115, 116]

/-- @fonte tu_versamenti 125 1
«Le disposizioni previste dagli articoli 75, 76, 77, 83, 86, 113, 114, 115 e
116 si applicano alle sole imposte sui redditi.» -/
def limite125 (r : Rif) (e : Entrata) : Bool :=
  if soloImposteRedditi125.contains r.art then e.impostaRedditi else true

/-- @fonte tu_versamenti 126 1
«Le disposizioni contenute negli articoli 95, 97 e 107, si applicano
esclusivamente alle entrate tributarie dello Stato.» -/
def limite126 (r : Rif) (e : Entrata) : Bool :=
  if [95, 97, 107].contains r.art then e.creditore == .stato && e.tributaria else true

/-- @fonte tu_versamenti 130 1
«Le disposizioni previste dall'articolo 94, comma 1, nonche' i termini di
decadenza di cui all'articolo 101, comma 1, si applicano anche all'imposta
sul valore aggiunto.» -/
def estensioneIva130 (r : Rif) (e : Entrata) : Bool :=
  e.iva && (r = ⟨94, some 1⟩ || r = ⟨101, some 1⟩)

/-- Whether provision `r` applies to revenue `e`, combining artt. 122, 124,
125, 126 and 130. -/
def applicabile (r : Rif) (inPartiEstese : Bool) (e : Entrata) (aRuolo : Bool) : Bool :=
  (estensione122 r inPartiEstese e aRuolo || estensioneIva130 r e)
    && limite124 r e && limite125 r e && limite126 r e

/-- Art. 122 names art. 75 among the provisions extended to every revenue
collected by roll, but art. 125 reserves art. 75 to income taxes: for any
other revenue the extension is void (same for 76, 77, 83, 86; see
`AnomalieB.art122_vs_125` for all five, and art. 79, which survives). -/
theorem art122_svuotato_da_125 (e : Entrata) (h : e.impostaRedditi = false) (p : Bool) :
    applicabile ⟨75, none⟩ p e true = false := by
  simp [applicabile, limite125, soloImposteRedditi125, h]

/-! ## Art. 123 — Crediti di modesto ammontare -/

/-- @fonte tu_versamenti 123 1
«Per le entrate diverse da quelle di cui all'articolo 92 non si procede a
iscrizione a ruolo per somme inferiori a euro 10,33; tale importo puo' essere
elevato con il regolamento» (art. 16 c. 2 l. 146/1998). The regulation can
only raise the threshold. -/
def nonIscrivibile123 (diversaDaArt92 : Bool) (importo : Euro)
    (sogliaRegolamento : Option Euro) : Bool :=
  diversaDaArt92 && importo < max 1033 (sogliaRegolamento.getD 1033)

/-- Administrations to which the small-credit decrees apply. -/
inductive Amministrazione123
  | pa165 | entePubblicoEconomico | regione | altro
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti 123 2
Scope of the MEF decrees on «crediti di modesto ammontare e di qualsiasi
natura, anche tributaria»: all administrations of art. 1 c. 2 d.lgs.
165/2001, «compresi gli enti pubblici economici, escluse le regioni». -/
def ambitoDecretiModestoAmmontare (a : Amministrazione123) : Bool :=
  a == .pa165 || a == .entePubblicoEconomico

/-- @fonte tu_versamenti 123 3
The decrees fix the amounts deemed small, inclusive of interest and
penalties, and exclude any precautionary or enforcement action; they «non
devono in ogni caso intendersi come franchigia»: below or at the threshold
nothing is collected, above it the whole amount is. `soglia` comes from the
decree. -/
def importoDaRiscuotere123 (importoOnnicomprensivo soglia : Euro) : Euro :=
  if importoOnnicomprensivo ≤ soglia then 0 else importoOnnicomprensivo

/-- @fonte tu_versamenti 123 3
No precautionary, injunctive or enforcement action for small amounts. -/
def azioniEsecutiveAmmesse123 (importoOnnicomprensivo soglia : Euro) : Bool :=
  importoOnnicomprensivo > soglia

/-- @fonte tu_versamenti 123 4
«Sono esclusi i corrispettivi per servizi resi dalle pubbliche
amministrazioni a pagamento.» -/
def creditoSoggetto123 (a : Amministrazione123) (corrispettivoServizio : Bool) : Bool :=
  ambitoDecretiModestoAmmontare a && !corrispettivoServizio

/-- @fonte tu_versamenti 123 5
«Gli importi sono, in ogni caso, arrotondati all'unita' di euro. In sede di
prima applicazione dei decreti di cui al comma 2, l'importo minimo non puo'
essere inferiore a 12 euro.» A threshold fixed by decree is valid when in
whole euros and, at first application, at least 12 euro. -/
def sogliaValida123 (soglia : Euro) (primaApplicazione : Bool) : Bool :=
  soglia % 100 == 0 && (!primaApplicazione || soglia ≥ 1200)

/-- @fonte tu_versamenti 123 6
Local entities set, for each of their taxes, the amounts up to which
payments are not due and refunds not made; «In caso di inottemperanza, si
applica la disciplina prevista dai medesimi commi 2, 3, 4 e 5.» Returns the
threshold in force (the entity's own, or the one of the MEF decrees). -/
def sogliaEnteLocale123 (deliberata : Option Euro) (sogliaDecreti : Euro) : Euro :=
  deliberata.getD sogliaDecreti

/-- @fonte tu_versamenti 123 6
«gli importi fino a concorrenza dei quali i versamenti non sono dovuti»:
a payment is due only above the threshold in force. -/
def versamentoDovutoEnteLocale (importo : Euro) (deliberata : Option Euro) (sogliaDecreti : Euro) : Bool :=
  importo > sogliaEnteLocale123 deliberata sogliaDecreti

/-- @fonte tu_versamenti 123 6
«… o non sono effettuati i rimborsi»: the same threshold (fixed by the
entity for each of its taxes, or, failing that, the one of the decrees of
cc. 2–5) applies to refunds. Returns the refund actually made. -/
def rimborsoEnteLocale123 (credito : Euro) (deliberata : Option Euro) (sogliaDecreti : Euro) : Euro :=
  if credito > sogliaEnteLocale123 deliberata sogliaDecreti then credito else 0

/-! ## Art. 127 — Compensazione volontaria -/

/-- @fonte tu_versamenti 127 1
«Puo' essere effettuato mediante la compensazione volontaria di cui
all'articolo 108 il pagamento di tutte le entrate iscritte a ruolo
dall'Agenzia delle entrate nonche' dagli altri enti titolari del credito che
si avvalgono dell'Agenzia delle entrate-Riscossione.» -/
def compensazione108Ammessa (iscrittaDaAgenziaEntrate enteSiAvvaleDiAdER : Bool) : Bool :=
  iscrittaDaAgenziaEntrate || enteSiAvvaleDiAdER

/-! ## Art. 128 — Presupposti dell'iscrizione a ruolo -/

/-- @fonte tu_versamenti 128 1
Revenue «aventi causa in rapporti di diritto privato sono iscritte a ruolo
quando risultano da titolo avente efficacia esecutiva», unless a special law
provides otherwise or art. 131 (social-security bodies) applies. -/
def iscrivibile128 (e : Entrata) (titoloEsecutivo derogaLeggeSpeciale : Bool) : Bool :=
  if e.causaPrivatistica && e.creditore != .entePrevidenziale && !derogaLeggeSpeciale
  then titoloEsecutivo else true

/-! ## Art. 129 — Decreti di attuazione -/

/-- Decrees and measures named in art. 129 c. 1. -/
def decreti129 : List Rif := [⟨100, none⟩, ⟨101, some 4⟩, ⟨104, some 3⟩, ⟨111, none⟩, ⟨146, some 3⟩]

/-- @fonte tu_versamenti 129 1
«I decreti e i provvedimenti previsti dagli articoli 100, 101, comma 4, 104,
comma 3, 111 e 146, comma 3, sono adottati anche per le entrate diverse dalle
imposte sui redditi.» -/
def ambitoDecreto129 (r : Rif) (e : Entrata) : Bool :=
  e.impostaRedditi || decreti129.contains r

/-! ## Art. 131 — Crediti degli enti previdenziali -/

/-- @fonte tu_versamenti 131 1
Contributions not paid on time or due after an inspection «sono iscritti a
ruolo, unitamente alle sanzioni e alle somme aggiuntive calcolate fino alla
data di consegna del ruolo … al netto dei pagamenti effettuati
spontaneamente dal debitore.» `accessoriAllaConsegna` is computed by the
rules on sanctions up to the delivery date. -/
def importoIscritto131 (contributi accessoriAllaConsegna pagamentiSpontanei : Euro) : Euro :=
  max 0 (contributi + accessoriAllaConsegna - pagamentiSpontanei)

/-- Facts of the avviso bonario (art. 131 c. 2). -/
structure AvvisoBonario where
  ricezione : Giorno
  dovuto : Euro
  /-- amounts paid within the thirty days -/
  pagatoEntroTermine : Euro
  /-- a rateazione was requested after receipt -/
  rateazione : Bool := false
  /-- instalments due under the rateazione as defined -/
  rateDovute : Euro := 0

/-- @fonte tu_versamenti 131 2
«L'iscrizione a ruolo non e' eseguita, in tutto o in parte, se il debitore
provvede a pagare le somme dovute entro trenta giorni dalla data di
ricezione»; with a rateazione «si procede all'iscrizione a ruolo delle rate
dovute». Returns the amount to enter in the roll. -/
def daIscrivereDopoAvviso (a : AvvisoBonario) : Euro :=
  if a.rateazione then a.rateDovute else max 0 (a.dovuto - a.pagatoEntroTermine)

/-- @fonte tu_versamenti 131 2
«Fatto salvo quanto previsto dall'articolo 132, l'iscrizione a ruolo e'
eseguita nei sei mesi successivi alla data prevista per il versamento.» -/
def termineIscrizione131 (dataVersamento : DataCivile) : Giorno := aggiungiMesi dataVersamento 6

/-- @fonte tu_versamenti 131 3
«Se l'accertamento … e' impugnato davanti all'autorita' giudiziaria,
l'iscrizione a ruolo e' eseguita in presenza di provvedimento esecutivo del
giudice.» -/
def iscrizioneAmmessaInGiudizio (impugnato provvedimentoEsecutivo : Bool) : Bool :=
  !impugnato || provvedimentoEsecutivo

/-- @fonte tu_versamenti 131 4
With an administrative appeal, iscrizione «dopo la decisione del competente
organo amministrativo e comunque entro i termini di decadenza previsti
dall'articolo 132». -/
def iscrizioneDopoGravame (decisione : Option Giorno) (iscrizione termine132 : Giorno) : Bool :=
  match decisione with
  | some d => d ≤ iscrizione && iscrizione ≤ termine132
  | none => false

/-- @fonte tu_versamenti 131 5
«Contro l'iscrizione a ruolo il contribuente puo' proporre opposizione al
giudice del lavoro entro il termine di quaranta giorni dalla notifica della
cartella di pagamento.» The appeal is served on the creditor body at the
territorial office where the private party resides. -/
def opposizioneTempestiva131 (notificaCartella proposizione : Giorno) : Bool :=
  entro notificaCartella 40 proposizione

/-- @fonte tu_versamenti 131 6
Merits opposition follows artt. 442 ff. c.p.c.; «Nel corso del giudizio di
primo grado il giudice del lavoro puo' sospendere l'esecuzione del ruolo per
gravi motivi.» -/
def sospensioneRuolo131 (giudizioPrimoGrado graviMotivi : Bool) : Bool :=
  giudizioPrimoGrado && graviMotivi

/-- @fonte tu_versamenti 131 7
«Il ricorrente deve notificare il provvedimento di sospensione all'agente
della riscossione.» -/
def obbligoNotificaSospensione131 : Obbligo :=
  { obbligato := .ricorrente, destinatario := some .agenteRiscossione }

/-! ## Art. 132 — Decadenza per i crediti previdenziali -/

/-- @fonte tu_versamenti 132 1 a
Unpaid contributions: roll made enforceable by «il 31 dicembre dell'anno
successivo al termine fissato per il versamento»; on late filing or
acknowledgement of debt the term runs from the date the body learns of it. -/
def decadenza132a (termineVersamento : DataCivile) (conoscenzaEnte : Option DataCivile) : Giorno :=
  trentunoDicembre ((conoscenzaEnte.getD termineVersamento).anno + 1)

/-- @fonte tu_versamenti 132 1 b
Contributions due after an inspection: 31 December of the year after
notification, or, if appealed in court, of the year after the measure
became final. -/
def decadenza132b (notifica : DataCivile) (definitivoDopoGravame : Option DataCivile) : Giorno :=
  match definitivoDopoGravame with
  | some d => trentunoDicembre (d.anno + 1)
  | none => trentunoDicembre (notifica.anno + 1)

theorem esempio132a : civileDi (decadenza132a ⟨2027, 3, 16⟩ none) = ⟨2028, 12, 31⟩ := by decide

/-! ## Art. 133 — Rateazione -/

/-- @fonte tu_versamenti 133 1
Art. 105 (dilazione) applies to revenue entered in the roll by state
administrations, state agencies, independent authorities and social-security
bodies, without prejudice to the special rules on instalments of criminal
fines (art. 236 c. 1 d.P.R. 115/2002, art. 97 c. 3 d.lgs. 150/2022). -/
def rateazione105Diretta (c : Creditore) (penaPecuniaria : Bool) : Bool :=
  !penaPecuniaria &&
  match c with
  | .stato | .agenziaFiscale | .autoritaIndipendente | .entePrevidenziale => true
  | _ => false

/-- @fonte tu_versamenti 133 2
Other revenue: art. 105 applies too, «salvo diversa determinazione dell'ente
creditore», which takes effect «a decorrere dal trentesimo giorno successivo
alla ricezione della comunicazione». `ricezioneDeterminazione` = day the
agent received it. -/
def rateazione105Applicabile (c : Creditore) (penaPecuniaria : Bool)
    (ricezioneDeterminazione : Option Giorno) (oggi : Giorno) : Bool :=
  rateazione105Diretta c penaPecuniaria ||
  (!penaPecuniaria && match ricezioneDeterminazione with
    | some r => oggi < r + 30
    | none => true)

/-- @fonte tu_versamenti 133 3
«Le rate scadono l'ultimo giorno del mese.» -/
def scadenzaRata133 (meseRata : DataCivile) : Giorno := fineMeseSuccessivo meseRata 0

/-! ## Art. 134 — Accessori dei crediti previdenziali -/

/-- @fonte tu_versamenti 134 1
«In deroga all'articolo 111 … decorso il termine previsto dall'articolo 101,
le sanzioni e le somme aggiuntive dovute sono calcolate, secondo le
disposizioni che le regolano, dalla data della notifica e fino alla data del
pagamento.» `calcolo d` = sanctions for `d` days under their own rules. -/
def accessori134 (calcolo : Nat → Euro) (decorsoTermine101 : Bool) (notifica pagamento : Giorno) : Euro :=
  if decorsoTermine101 then calcolo (pagamento - notifica).toNat else 0

/-! ## Art. 135 — Sospensione amministrativa -/

/-- @fonte tu_versamenti 135 1
«In caso di impugnazione del ruolo, il soggetto creditore puo' con
provvedimento motivato, sospendere la riscossione anche per le entrate
diverse da quelle elencate dall'articolo 46» TU giustizia tributaria. -/
def sospensioneAmministrativa135 (ruoloImpugnato provvedimentoMotivato : Bool) : Bool :=
  ruoloImpugnato && provvedimentoMotivato

end LeanLeggi.Codice.Versamenti.ParteB
