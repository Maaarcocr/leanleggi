import LeanLeggi.Codice.Adempimenti.VocabolarioA
/-!
# TU adempimenti e accertamento, artt. 109–119: concordato (norme finali),
comunicazioni di compliance, accordi preventivi, rettifiche in diminuzione,
procedure amichevoli UE (oggetto, definizioni, istanza)

@nonnormativo tu_adempimenti 114 1 delegation: modalities, sources and remedies for artt. 112–113 set by provvedimento
@nonnormativo tu_adempimenti 117 1 statement of the subject matter of the section
-/
namespace LeanLeggi.Codice.Adempimenti
open LeanLeggi.Codice

/-- @fonte tu_adempimenti 109 1
The art. 49 c. 12 expert commission is heard before the methodology for
section II taxpayers is approved. -/
def metodologiaApprovabile (commissioneSentita : Bool) : Bool := commissioneSentita

/-! ## Artt. 110–111 — Proroga versamenti 2024 -/

/-- @fonte tu_adempimenti 110 1
ISA taxpayers within the decree's revenue limit, due to pay by 30 June 2024,
may pay by 31 July 2024 without increase, or within 30 days after 31 July 2024
with «0,40 per cento» interest. Returns the amount due, `none` if late. -/
def versamentoProrogato2024 (ammessoArt110_111 : Bool) (importo : Euro) (versamento : Data) : Option Euro :=
  if entro versamento ⟨2024, 6, 30⟩ then some importo
  else if !ammessoArt110_111 then none
  else if entro versamento ⟨2024, 7, 31⟩ then some importo
  else if entro versamento ((Data.mk 2024 7 31).piuGiorni 30) then some (importo + pct importo 40 10000)
  else none

def ammessoArt110 (attivitaIsa : Bool) (ricavi limiteDecreto : Euro) : Bool :=
  attivitaIsa && ricavi ≤ limiteDecreto

theorem proroga_agosto : versamentoProrogato2024 true 100000 ⟨2024, 8, 30⟩ = some 100400 := by decide

/-- @fonte tu_adempimenti 111 1
art. 110 applies also to those with ISA exclusion causes, the D.L. 98/2011
art. 27 regime, the forfetario, and partners of art. 5, 124, 125 entities. -/
def ammessoArt111 (isaOCausaEsclusione regimeArt27 forfetario partecipanteArt5_124_125 : Bool) : Bool :=
  isaOCausaEsclusione || regimeArt27 || forfetario || partecipanteArt5_124_125

/-! ## Artt. 112–113 — Comunicazioni di compliance -/

/-- @fonte tu_adempimenti 112 1
The Agency makes available to the taxpayer or intermediary the information it
holds on revenues, income, turnover, production value, reliefs and credits
(«anche qualora gli stessi non risultino spettanti»); the taxpayer may report
unknown elements. -/
structure ComunicazioneCompliance where
  destinatario : String
  ricaviORedditi : Bool
  agevolazioniOCrediti : Bool
  creditiNonSpettanti : Bool

def comunicazioneAmmessa (c : ComunicazioneCompliance) (contribuente intermediario : String) : Bool :=
  c.destinatario == contribuente || c.destinatario == intermediario

/-- @fonte tu_adempimenti 113 1
Also information to evaluate and estimate revenues, income, turnover and
production value, including in relation to goods acquired or held. -/
def ambitoArt113 : List String := ["ricavi", "compensi", "redditi", "volume d'affari", "valore della produzione", "beni acquisiti o posseduti"]

/-! ## Art. 115 — Accordi preventivi -/

/-- Scopes of an advance agreement. -/
inductive AmbitoAccordo
  | prezziTrasferimentoEValoriUscitaIngresso   -- a)
  | utiliStabileOrganizzazione                 -- b)
  | esistenzaStabileOrganizzazione             -- c)
  | dividendiInteressiRoyalties                -- d)
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 115 1 a
Transfer-pricing methods (TU redditi art. 119 c. 8) and exit/entry values
(artt. 193, 192); for cooperative-compliance firms also normal value under
art. 119 c. 11. -/
def ambito115a (normaleValoreArt119c11 adempimentoCollaborativo : Bool) : Bool :=
  !normaleValoreArt119c11 || adempimentoCollaborativo
/-- @fonte tu_adempimenti 115 1 b
Attribution of profits and losses to permanent establishments. -/
def ambito115b : AmbitoAccordo := .utiliStabileOrganizzazione
/-- @fonte tu_adempimenti 115 1 c
Existence of an Italian permanent establishment (TU redditi art. 183 and
treaties). -/
def ambito115c : AmbitoAccordo := .esistenzaStabileOrganizzazione
/-- @fonte tu_adempimenti 115 1 d
Dividends, interest, royalties and other income to or from non-residents. -/
def ambito115d : AmbitoAccordo := .dividendiInteressiRoyalties

/-- @fonte tu_adempimenti 115 1
Enterprises with international activity have access to the procedure. -/
def accessoAccordo (attivitaInternazionale : Bool) : Bool := attivitaInternazionale

/-- @fonte tu_adempimenti 115 2
Unilateral agreements bind for the year of signature and «per i quattro
periodi d'imposta successivi», save changes of circumstances; retroactive
application allowed to open prior years (art. 293) if no audit has begun, by
ravvedimento or amending return without penalties. -/
def vincolaUnilaterale (annoStipula anno : Nat) (mutamentoCircostanze : Bool) : Bool :=
  annoStipula ≤ anno && anno ≤ annoStipula + 4 && !mutamentoCircostanze

def retroattivitaUnilaterale (termineArt293Aperto stesseCircostanze accessiIniziati : Bool) : Bool :=
  termineArt293Aperto && stesseCircostanze && !accessiIniziati

/-- @fonte tu_adempimenti 115 3
Bilateral agreements bind from periods agreed with the foreign authorities,
not before the period of the application; retroaction to earlier open periods
if a)–d) hold, without penalties. -/
def decorrenzaBilaterale (annoConvenuto annoIstanza : Nat) : Nat := max annoConvenuto annoIstanza

/-- @fonte tu_adempimenti 115 3 a
Same facts and law in those periods. -/
def retro115a (stesseCircostanze : Bool) : Bool := stesseCircostanze
/-- @fonte tu_adempimenti 115 3 b
Requested in the application. -/
def retro115b (richiestaNellIstanza : Bool) : Bool := richiestaNellIstanza
/-- @fonte tu_adempimenti 115 3 c
Foreign authorities agree. -/
def retro115c (consensoEstero : Bool) : Bool := consensoEstero
/-- @fonte tu_adempimenti 115 3 d
No audit begun to the taxpayer's knowledge. -/
def retro115d (accessiIniziati : Bool) : Bool := !accessiIniziati

def retroattivitaBilaterale (termineAperto a b c d : Bool) : Bool :=
  termineAperto && retro115a a && retro115b b && retro115c c && retro115d d

/-- @fonte tu_adempimenti 115 4 a
Fee 10,000 euro if group turnover < 100 million. -/
def commissione115a (fatturato : Euro) : Option Euro := if fatturato < 10000000000 then some 1000000 else none
/-- @fonte tu_adempimenti 115 4 b
30,000 euro if between 100 and 750 million. -/
def commissione115b (fatturato : Euro) : Option Euro :=
  if 10000000000 ≤ fatturato && fatturato ≤ 75000000000 then some 3000000 else none
/-- @fonte tu_adempimenti 115 4 c
50,000 euro if above 750 million. -/
def commissione115c (fatturato : Euro) : Option Euro := if fatturato > 75000000000 then some 5000000 else none

/-- @fonte tu_adempimenti 115 4
Admissibility of a bilateral request requires the fee. -/
def commissioneAccordo (fatturatoGruppo : Euro) : Euro :=
  ((commissione115a fatturatoGruppo <|> commissione115b fatturatoGruppo) <|> commissione115c fatturatoGruppo).getD 0

/-- @fonte tu_adempimenti 115 5
Renewal: fees halved. -/
def commissioneDovuta (fatturatoGruppo : Euro) (rinnovo : Bool) : Euro :=
  if rinnovo then commissioneAccordo fatturatoGruppo / 2 else commissioneAccordo fatturatoGruppo

theorem commissione_rinnovo : commissioneDovuta 20000000000 true = 1500000 := by decide

/-- @fonte tu_adempimenti 115 6
During the agreement, income-tax audit powers only on other matters. -/
def poteriIstruttoriAmmessi (questioneOggettoAccordo : Bool) : Bool := !questioneOggettoAccordo

/-- @fonte tu_adempimenti 115 7
Application to the competent Agency office per provvedimento; the office
verifies compliance and changes of circumstances. -/
def destinatarioIstanzaAccordo : Destinatario := .agenziaEntrate

/-- @fonte tu_adempimenti 115 8
References to D.L. 269/2003 art. 8 are to this article. -/
def rinvioArt8DL269 : String := "art. 115 TU adempimenti"

/-! ## Art. 116 — Rettifica in diminuzione -/

/-- @fonte tu_adempimenti 116 1 a
After MAP agreements, the Arbitration Convention 90/436 or Directive
2017/1852 procedures. -/
def rettifica116a (accordoProceduraAmichevole : Bool) : Bool := accordoProceduraAmichevole
/-- @fonte tu_adempimenti 116 1 b
After international cooperative audits with shared results. -/
def rettifica116b (controlloCooperazioneCondiviso : Bool) : Bool := controlloCooperazioneCondiviso
/-- @fonte tu_adempimenti 116 1 c
On application, after a definitive arm's-length upward adjustment by a treaty
State with adequate exchange of information (MAP remains available). -/
def rettifica116c (istanza rettificaDefinitivaAllungata trattatoConScambio : Bool) : Bool :=
  istanza && rettificaDefinitivaAllungata && trattatoConScambio

/-- @fonte tu_adempimenti 116 1
The downward adjustment of TU redditi art. 119 c. 8 may be granted in a)–c). -/
def rettificaInDiminuzione (a b c : Bool) : Bool := a || b || c

/-! ## Art. 118 — Definizioni -/

/-- Effects that qualify as double taxation. -/
inductive EffettoDoppiaImposizione
  | imposizioneAggiuntiva | aumentoImposte | riduzionePerdite
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 118 1 a
«Autorita' competente»: that of the Member State concerned. -/
def autoritaCompetente (stato : String) : String := "Autorita' competente di " ++ stato
/-- @fonte tu_adempimenti 118 1 b
«tribunale competente»: the court or other competent body of the State. -/
def tribunaleCompetente (stato : String) : String := "organo giurisdizionale di " ++ stato
/-- @fonte tu_adempimenti 118 1 c
«doppia imposizione»: taxation by Italy and another Member State of the same
income or capital under a treaty, causing 1) extra tax, 2) higher tax, 3)
cancellation or reduction of usable losses. -/
def doppiaImposizione (stessoReddito impostaConvenzionale : Bool) (effetti : List EffettoDoppiaImposizione) : Bool :=
  stessoReddito && impostaConvenzionale && !effetti.isEmpty
/-- @fonte tu_adempimenti 118 1 d
«soggetto interessato»: tax resident of Italy or another Member State whose
taxation is directly affected. -/
def soggettoInteressato (residenteUE direttamenteInteressato : Bool) : Bool := residenteUE && direttamenteInteressato

/-- Kinds of dispute-resolution opinion. -/
inductive TipoProcedura | parereIndipendente | offertaFinale deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 118 1 e
Independent-opinion procedure: opinion based on facts and law. -/
def procedura118e : TipoProcedura := .parereIndipendente
/-- @fonte tu_adempimenti 118 1 f
Final-offer procedure: opinion choosing one of the authorities' proposals. -/
def procedura118f : TipoProcedura := .offertaFinale

/-- @fonte tu_adempimenti 118 2
The Italian competent authority is the Agenzia delle entrate. -/
def autoritaCompetenteItalia : Destinatario := .agenziaEntrate

/-- @fonte tu_adempimenti 118 3
The Italian competent court is the territorially competent tax court
(TU giustizia art. 48). -/
def tribunaleCompetenteItalia : String := "corte di giustizia tributaria territorialmente competente (art. 48 TU giustizia)"

/-- @fonte tu_adempimenti 118 4
Undefined terms: meaning in the treaty applicable at the first notification;
failing that, the domestic tax-law meaning at that time, prevailing over other
domestic laws. -/
def significatoTermine (convenzione leggeFiscale altraLegge : Option String) : Option String :=
  convenzione <|> leggeFiscale <|> altraLegge

/-! ## Art. 119 — Istanza di apertura della procedura amichevole -/

/-- @fonte tu_adempimenti 119 1
Application to the Agency and the other authorities «entro tre anni» from the
first notification of the act (or adoption of the measure); after a PVC, from
notification of the assessment notice. -/
def dataDecorrenzaIstanza (primaNotifica : Data) (daPVC : Bool) (notificaAvviso : Option Data) : Option Data :=
  if daPVC then notificaAvviso else some primaNotifica

def istanzaTempestiva (decorrenza presentazione : Data) : Bool :=
  entro presentazione { decorrenza with anno := decorrenza.anno + 3 }

/-- @fonte tu_adempimenti 119 2
Not barred by definitive administrative procedures, no prior litigation
needed. -/
def istanzaPreclusaDaDefinitivita : Bool := false

/-- @fonte tu_adempimenti 119 3
Not admissible after a final judgment or a court-approved settlement (TU
giustizia artt. 99–100). -/
def istanzaAmmissibile (giudicato conciliazione : Bool) : Bool := !giudicato && !conciliazione

/-- @fonte tu_adempimenti 119 4
The application does not bar domestic remedies. -/
def ricorsoInternoPrecluso : Bool := false

/-- @fonte tu_adempimenti 119 5
If an appeal is filed, the case may be suspended (TU giustizia art. 88 c. 3
b)), suspending collection; then the art. 122 c. 1 / art. 123 cc. 1–2 terms
run from the suspension. -/
def decorrenzaTerminiProcedura (ricezioneIstanza : Data) (sospensione : Option Data) : Data :=
  sospensione.getD ricezioneIstanza

/-- @fonte tu_adempimenti 119 6
Filed simultaneously with all authorities, same content; to the Agency in
Italian or with official translation; annexes translated into Italian or
English (official Italian translation may be requested). -/
def istanzaFormaRegolare (simultanea italianoOTradotta allegatiItOEn : Bool) : Bool :=
  simultanea && italianoOTradotta && allegatiItOEn

/-- @fonte tu_adempimenti 119 7
The Agency acknowledges receipt and informs the other authorities «entro due
mesi». -/
def ricevutaTempestiva (ricezione attestazione : Data) : Bool := entroMesi ricezione attestazione 2

/-- @fonte tu_adempimenti 119 8
Authorities inform each other of the languages they will use. -/
def scambioLingueRegolare (lingueComunicateReciprocamente : Bool) : Bool := lingueComunicateReciprocamente

/-- Contents of the application, c. 9. -/
structure ContenutoIstanza where
  identificazione : Bool          -- a)
  periodi : List Nat              -- b)
  fattiDettagliati : Bool         -- c) 1)–4)
  documentiGiustificativi : Bool  -- d)
  norme : Bool                    -- e) (and which treaty if several)
  convenzioneScelta : Bool
  piuConvenzioni : Bool
  ulterioriElementi : Bool        -- f) 1)–4)
  altreIstanze : Bool             -- c. 10
  impegnoNonProseguire : Bool     -- c. 10

/-- @fonte tu_adempimenti 119 9 a
Name, address, tax code and identification of applicants and other persons. -/
def istanza119a (c : ContenutoIstanza) : Bool := c.identificazione
/-- @fonte tu_adempimenti 119 9 b
The tax periods concerned. -/
def istanza119b (c : ContenutoIstanza) : Bool := !c.periodi.isEmpty
/-- @fonte tu_adempimenti 119 9 c
Detailed facts, act, income, taxes and amounts in currencies. -/
def istanza119c (c : ContenutoIstanza) : Bool := c.fattiDettagliati
/-- @fonte tu_adempimenti 119 9 d
Copies of supporting documents. -/
def istanza119d (c : ContenutoIstanza) : Bool := c.documentiGiustificativi
/-- @fonte tu_adempimenti 119 9 e
Applicable domestic rules and treaties; with several treaties, the one
specified applies. -/
def istanza119e (c : ContenutoIstanza) : Bool := c.norme && (!c.piuConvenzioni || c.convenzioneScelta)
/-- @fonte tu_adempimenti 119 9 f
Explanation, litigation details, commitment to cooperate, copy of the
assessment or PVC. -/
def istanza119f (c : ContenutoIstanza) : Bool := c.ulterioriElementi

/-- @fonte tu_adempimenti 119 9
The application must contain a)–f). -/
def istanzaCompleta9 (c : ContenutoIstanza) : Bool :=
  istanza119a c && istanza119b c && istanza119c c && istanza119d c && istanza119e c && istanza119f c

/-- @fonte tu_adempimenti 119 10
Also: other MAP/dispute applications and the commitment not to pursue parallel
proceedings. -/
def istanzaCompleta (c : ContenutoIstanza) : Bool := istanzaCompleta9 c && c.altreIstanze && c.impegnoNonProseguire

/-- @fonte tu_adempimenti 119 11
Withdrawal: written notice to the Agency and all authorities simultaneously;
ends all procedures «con effetto immediato». -/
def proceduraInCorso (ritiroComunicato : Bool) : Bool := !ritiroComunicato

/-- @fonte tu_adempimenti 119 12
Resident natural persons and resident non-large enterprises (not in a large
group, Dir. 2013/34) may file application and withdrawal with the Agency only. -/
def soloAgenziaAmmesso (personaFisicaResidente impresaResidenteNonGrande : Bool) : Bool :=
  personaFisicaResidente || impresaResidenteNonGrande

/-- @fonte tu_adempimenti 119 13
The Agency notifies them to the other authorities «entro due mesi»; they are
deemed filed with all at that date. -/
def notificaTempestiva (ricezione notifica : Data) : Bool := entroMesi ricezione notifica 2
def dataPresentazioneConvenzionale (notifica : Data) : Data := notifica

end LeanLeggi.Codice.Adempimenti
