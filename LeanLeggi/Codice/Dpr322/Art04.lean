import LeanLeggi.Codice.Dpr322.Art03
/-!
# D.P.R. 322/1998, art. 4: withholding agents' return and the certificazione
unica

@nonnormativo dpr_322_1998 4 3 delegation: ministerial decree may extend the single return to contributions due to other funds
-/
namespace LeanLeggi.Codice.Dpr322
open LeanLeggi.Codice

/-! ## Art. 4 — Dichiarazione e certificazioni dei sostituti d'imposta -/

/-- Facts about a payer. -/
structure FattiSostituto where
  /-- obliged to withhold at source under titolo III DPR 600/1973 (now TU
  versamenti, parte I, titolo II, capo II) -/
  obbligatoRitenute : Bool := false
  /-- pays compensation subject to withholding -/
  corrispondeSommeSoggetteARitenuta : Bool := false
  /-- intermediary or other party to fiscally relevant operations required
  to communicate data -/
  intermediarioTenutoComunicazione : Bool := false
  deriving Repr

/-- @fonte dpr_322_1998 4 1
Withholding agents paying compensation subject to withholding, and the
intermediaries and others required to communicate data, «presentano
annualmente una dichiarazione unica, anche ai fini dei contributi dovuti
all'… I.N.P.S. e dei premi dovuti all'… I.N.A.I.L., relativa a tutti i
percipienti». -/
def tenutoDichiarazioneSostituti (f : FattiSostituto) : Bool :=
  (f.obbligatoRitenute && f.corrispondeSommeSoggetteARitenuta) || f.intermediarioTenutoComunicazione

/-- @fonte dpr_322_1998 4 1
The bodies the single return serves. -/
def destinatariDichiarazioneUnica : List String := ["Agenzia delle entrate", "INPS", "INAIL"]

/-- @fonte dpr_322_1998 4 2
The return indicates the data required by the model «esclusi quelli che
l'Agenzia delle entrate, l'I.N.P.S. e l'I.N.A.I.L. sono in grado di acquisire
direttamente». -/
def datoDaIndicare (richiestoDalModello acquisibileDirettamente : Bool) : Bool :=
  richiestoDalModello && !acquisibileDirettamente

/-- @fonte dpr_322_1998 4 2
It «sostituisce le dichiarazioni previste ai fini contributivi e
assicurativi»: a separate contribution return is not due. -/
def dichiarazioneContributivaSeparataDovuta (presentataDichiarazioneUnica : Bool) : Bool :=
  !presentataDichiarazioneUnica

/-- @fonte dpr_322_1998 4 3-bis
Withholding agents (State administrations included) that withhold under artt.
23, 24, 25, 25-bis, 25-ter and 29 DPR 600/1973 (and art. 21 c. 15 L.
449/1997, art. 11 L. 413/1991) and must issue the certificazione unica
transmit the return for the previous calendar year «entro il 31 ottobre di
ciascun anno», «salvo quanto previsto al comma 6-quinquies». -/
def termineSostitutiCU (annoPresentazione : Nat) : Data := ⟨annoPresentazione, 10, 31⟩

/-- @fonte dpr_322_1998 4 4
Attestations of withholding payments and the other documents «sono
conservati per il periodo previsto dall'articolo 43» DPR 600/1973 (now TU
adempimenti art. 293: its end is an input) and shown on request; contribution
receipts follow the special laws. -/
def obbligoConservazioneAttestazioni (oggi fineTermineAccertamento : Data) (attestazioneContributiva : Bool) :
    Option Bool :=
  if attestazioneContributiva then none else some (entro oggi fineTermineAccertamento)

/-- @fonte dpr_322_1998 4 4-bis
«Salvo quanto previsto dal comma 3-bis», withholding agents, intermediaries
and the others of c. 1 file telematically (art. 3 cc. 2, 2-bis, 2-ter and 3)
the return for the previous calendar year «tra il 15 aprile e il 31 ottobre
di ciascun anno». -/
def finestraSostituti (annoPresentazione : Nat) : Data × Data :=
  (⟨annoPresentazione, 4, 15⟩, ⟨annoPresentazione, 10, 31⟩)

/-- @fonte dpr_322_1998 4 3-bis
@fonte dpr_322_1998 4 4-bis
Timeliness of the withholding return: agents bound to the CU (c. 3-bis) have
only the 31 October deadline; the others the 15 April – 31 October window. -/
def dichiarazioneSostitutiTempestiva (tenutoCU : Bool) (annoPresentazione : Nat) (presentazione : Data) : Bool :=
  if tenutoCU then entro presentazione (termineSostitutiCU annoPresentazione)
  else nellaFinestra presentazione (finestraSostituti annoPresentazione).1 (finestraSostituti annoPresentazione).2

/-- @fonte dpr_322_1998 4 6-bis
The constitutional bodies of art. 29 c. 3 DPR 600/1973 (Chambers,
Constitutional Court, Presidency, legislatures of the special-statute
regions; now TU versamenti art. 44 c. 3) paying compensation subject to
withholding «comunicano all'Agenzia delle entrate mediante appositi elenchi i
dati fiscali dei percipienti»; content and terms by provvedimento agreed with
them. -/
def comunicazioneElenchiOrgani (organoArt29c3 corrispondeSommeSoggetteARitenuta : Bool) : Bool :=
  organoArt29c3 && corrispondeSommeSoggetteARitenuta

/-- @fonte dpr_322_1998 4 6-ter
The subjects of c. 1 issue «un'apposita certificazione unica» stating the
total sums and values, withholdings, tax credits applied and social
contributions, and the other data of the approved scheme; it is single also
for the other social-security funds and replaces the contribution
certificates. -/
def tenutoCertificazioneUnica (f : FattiSostituto) : Bool := tenutoDichiarazioneSostituti f

/-- @fonte dpr_322_1998 4 6-ter
Content of the certificazione unica. -/
def contenutoCU : List String :=
  ["ammontare complessivo delle somme e valori", "ritenute operate", "detrazioni di imposta effettuate",
    "contributi previdenziali e assistenziali", "altri dati dello schema approvato"]

/-- @fonte dpr_322_1998 4 6-quater
Certificates «sono consegnate agli interessati entro il 16 marzo dell'anno
successivo a quello in cui le somme e i valori sono stati corrisposti ovvero
entro dodici giorni dalla richiesta degli stessi in caso di interruzione del
rapporto di lavoro». -/
def termineConsegnaCU (annoCorresponsione : Nat) (richiestaDopoInterruzione : Option Data) : Data :=
  match richiestaDopoInterruzione with
  | some r => r.piuGiorni 12
  | none => ⟨annoCorresponsione + 1, 3, 16⟩

/-- @fonte dpr_322_1998 4 6-quater
For dividends of art. 27 DPR 600/1973 the CU «puo' essere sostituita dalla
copia della comunicazione» of artt. 7, 8, 9 and 11 L. 1745/1962. -/
def sostituibileConComunicazione1745 (dividendoArt27 : Bool) : Bool := dividendoArt27

/-- Contents of a CU, for its transmission deadline. -/
inductive ContenutoCU
  | ordinario
  /-- only income from habitual professional self-employment -/
  | soloLavoroAutonomoProfessionale
  /-- only commissions (commissione, agenzia, mediazione, rappresentanza,
  procacciamento) for non-occasional services -/
  | soloProvvigioni
  /-- only exempt income or income not declarable through the precompilata -/
  | soloEsentiONonPrecompilata
  deriving DecidableEq, Repr

/-- @fonte dpr_322_1998 4 6-quinquies
Transmission deadline of a CU for sums paid in `annoCorresponsione`: 16 March
of the next year (first period); «Nel 2025» professional CUs by 31 March;
«Dal 2026» professional and commission CUs by 30 April; CUs with only exempt
or non-precompilata income by the withholding-return deadline (31 October,
c. 3-bis). «Nel 2025» is read as transmissions made in 2025, i.e. sums of
2024. -/
def termineTrasmissioneCU (c : ContenutoCU) (annoCorresponsione : Nat) : Data :=
  let y := annoCorresponsione + 1
  match c with
  | .ordinario => ⟨y, 3, 16⟩
  | .soloLavoroAutonomoProfessionale =>
    if y == 2025 then ⟨y, 3, 31⟩ else if y ≥ 2026 then ⟨y, 4, 30⟩ else ⟨y, 3, 16⟩
  | .soloProvvigioni => if y ≥ 2026 then ⟨y, 4, 30⟩ else ⟨y, 3, 16⟩
  | .soloEsentiONonPrecompilata => termineSostitutiCU y

/-- @fonte dpr_322_1998 4 6-quinquies
«Le trasmissioni in via telematica effettuate ai sensi del presente comma
sono equiparate a tutti gli effetti alla esposizione dei medesimi dati nella
dichiarazione di cui al comma 1.» -/
def datoEspostoNellaDichiarazione (trasmessoConCU espostoNelModello : Bool) : Bool :=
  trasmessoConCU || espostoNelModello

/-- How a CU went. -/
inductive EsitoCU
  | tempestivaCorretta
  /-- omitted, never corrected -/
  | omessa
  /-- late or wrong, corrected (or sent) on the given date -/
  | tardivaOErrata (errata : Bool) (trasmissioneCorretta : Data)
  deriving DecidableEq, Repr

/-- @fonte dpr_322_1998 4 6-quinquies
Sanction per CU, before the per-agent cap: «sanzione di cento euro» per
omitted, late or wrong CU (in derogation from the cumulative rule of art. 12
D.Lgs. 472/1997, now TU sanzioni art. 13); none for a wrong CU corrected
«entro i cinque giorni successivi alla scadenza indicata nel primo periodo»;
one third if «correttamente trasmessa entro sessanta giorni dai termini
previsti nel primo e nel terzo periodo». The first period is the 16 March
term; the third is the «Nel 2025» 31 March term (sums of 2024). Returns
(sanction in cents, reduced?). -/
def sanzioneCU (annoCorresponsione : Nat) (e : EsitoCU) : Euro × Bool :=
  let primo : Data := ⟨annoCorresponsione + 1, 3, 16⟩
  let terzo : Option Data := if annoCorresponsione + 1 == 2025 then some ⟨2025, 3, 31⟩ else none
  match e with
  | .tempestivaCorretta => (0, false)
  | .omessa => (10000, false)
  | .tardivaOErrata errata t =>
    if errata && entro t (primo.piuGiorni 5) then (0, false)
    else if entro t (primo.piuGiorni 60) || (terzo.map fun d => entro t (d.piuGiorni 60)).getD false then
      (10000 / 3, true)
    else (10000, false)

/-- @fonte dpr_322_1998 4 6-quinquies
Total for a withholding agent: sum of the per-CU sanctions, «con un massimo
di euro 50.000 per sostituto di imposta», and a maximum of 20,000 euro for
the reduced ones. -/
def sanzioneCUTotale (annoCorresponsione : Nat) (esiti : List EsitoCU) : Euro :=
  let s := esiti.map (sanzioneCU annoCorresponsione)
  let ridotte := ((s.filter (·.2)).map (·.1)).foldl (· + ·) 0
  let piene := ((s.filter (!·.2)).map (·.1)).foldl (· + ·) 0
  min 5000000 (piene + min 2000000 ridotte)

theorem cu_esempi :
    termineTrasmissioneCU .soloLavoroAutonomoProfessionale 2026 = ⟨2027, 4, 30⟩ ∧
    sanzioneCU 2026 (.tardivaOErrata true ⟨2027, 3, 20⟩) = (0, false) ∧
    sanzioneCU 2026 (.tardivaOErrata false ⟨2027, 4, 10⟩) = (3333, true) := by decide

set_option maxRecDepth 100000 in
/-- 510 omitted CUs: 51,000 euro, capped at 50,000. -/
theorem cu_massimo : sanzioneCUTotale 2026 (List.replicate 510 .omessa) = 5000000 := by decide

/-- @fonte dpr_322_1998 4 6-quinquies.1
For CUs of sums paid in 2015–2017, no sanction «se la trasmissione della
corretta certificazione e' effettuata entro il 31 dicembre del secondo anno
successivo al termine indicato dal primo periodo» of c. 6-quinquies. -/
def esoneroCU2015_2017 (annoCorresponsione : Nat) (trasmissioneCorretta : Data) : Bool :=
  2015 ≤ annoCorresponsione && annoCorresponsione ≤ 2017 &&
    entro trasmissioneCorretta (fineAnno (annoCorresponsione + 1 + 2))

/-- @fonte dpr_322_1998 4 6-sexies
The Agency makes the CU data available to the recipients «esclusivamente
nell'area autenticata del proprio sito internet»; recipients may delegate
access to an intermediary of art. 3 c. 3. -/
def accessoDatiCU (interessato delegatoIncaricatoArt3c3 areaAutenticata : Bool) : Bool :=
  areaAutenticata && (interessato || delegatoIncaricatoArt3c3)

/-- @fonte dpr_322_1998 4 6-septies
«A decorrere dall'anno d'imposta 2024» payers of compensation to taxpayers
under the regime forfettario (L. 190/2014 art. 1 cc. 54–89, now TU redditi
artt. 232 ss.) or the regime di vantaggio (D.L. 98/2011 art. 27 cc. 1–2) are
exempt from the CU obligations of cc. 6-ter, 6-quater and 6-quinquies. -/
def esoneroCUForfettari (annoImposta : Nat) (percipienteForfettarioOVantaggio : Bool) : Bool :=
  annoImposta ≥ 2024 && percipienteForfettarioOVantaggio

/-- @fonte dpr_322_1998 4 6-ter
@fonte dpr_322_1998 4 6-septies
CU due for a given payment. -/
def cuDovuta (f : FattiSostituto) (annoImposta : Nat) (percipienteForfettarioOVantaggio : Bool) : Bool :=
  tenutoCertificazioneUnica f && !esoneroCUForfettari annoImposta percipienteForfettarioOVantaggio

end LeanLeggi.Codice.Dpr322
