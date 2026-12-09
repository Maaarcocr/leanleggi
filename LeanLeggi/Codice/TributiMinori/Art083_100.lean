import LeanLeggi.Codice.TributiMinori.VocabolarioA
/-!
# TU tributi erariali minori, Titoli VIII–X: tasse sulle concessioni governative (artt. 83–91), tributi speciali (artt. 92–98-bis), disposizioni finali (artt. 99–100)

The amounts are in the tariff of allegato 4 and the tables of allegato 5:
inputs here, supplied in `Allegati` (Allegato4.lean, Allegato5.lean).

@nonnormativo tu_tributi_minori 85 3 mere authorization of a provvedimento to vary the payment method
@nonnormativo tu_tributi_minori 87 2 mere delegation of the features of the marche to a ministerial decree
@nonnormativo tu_tributi_minori 95 1 confirmation of the repeal of L. 948/1953 and incompatible rules
@nonnormativo tu_tributi_minori 99 1 list of repealed provisions
@nonnormativo tu_tributi_minori 99 2 renvoi clause for references to repealed provisions
-/
namespace LeanLeggi.Codice.TributiMinori
open LeanLeggi.Codice

/-! ## Art. 83 — Oggetto -/

/-- @fonte tu_tributi_minori 83 1
Administrative acts listed in the tariff of allegato 4 are subject to the
tasse sulle concessioni governative «nella misura e nei modi indicati nella
tariffa». `voceTariffa` = the amount of the tariff item, if the act is listed. -/
def tassaConcessione (voceTariffa : Option Euro) : Euro := voceTariffa.getD 0

/-! ## Art. 84 — Riscossione -/

inductive TipoTassaCG | rilascio | rinnovo | visto | vidimazione | annuale
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori 84 1
The issue tax is due on adoption of the act and paid «non oltre la consegna
di esso all'interessato»; the renewal tax when expired acts are made again. -/
def pagamentoTempestivoRilascio (pagamento consegna : Data) : Bool := pagamento.le consegna

/-- @fonte tu_tributi_minori 84 1
The renewal tax «va corrisposta allorquando gli atti, venuti a scadenza,
vengono di nuovo posti in essere»: returns the date by which it is due (the
renewal), or none when no renewal tax arises. -/
def scadenzaTassaRinnovo (scadenzaAtto : Data) (nuovoAtto : Option Data) : Option Data :=
  match nuovoAtto with
  | some d => if scadenzaAtto.le d then some d else none
  | none => none

/-- @fonte tu_tributi_minori 84 2
Visa and authentication taxes are paid «al momento dell'espletamento di tali
formalita'». -/
def pagamentoTempestivoFormalita (pagamento formalita : Data) : Bool := pagamento.le formalita

/-- @fonte tu_tributi_minori 84 3
Where the tariff says so, acts «la cui validita' superi l'anno» pay an annual
tax for each year after the year of issue, by the tariff's deadline. Years in
which the annual tax is due (the act being valid in them). -/
def anniTassaAnnuale (emissione scadenza : Data) (previstaInTariffa : Bool) : List Nat :=
  if previstaInTariffa && (emissione.piuMesi 12).lt scadenza then
    (List.range (scadenza.anno - emissione.anno)).map (emissione.anno + 1 + ·)
  else []

theorem annuale_es : anniTassaAnnuale ⟨2027, 3, 1⟩ ⟨2030, 3, 1⟩ true = [2028, 2029, 2030] := by decide
/-- An act issued in June and expiring the next May is valid less than a year:
no annual tax. -/
theorem annuale_breve : anniTassaAnnuale ⟨2027, 6, 1⟩ ⟨2028, 5, 31⟩ true = [] := by decide

/-! ## Art. 85 — Modalità di pagamento -/

inductive ModoPagamentoCG
  /-- @fonte tu_tributi_minori 85 1 a
  ordinary: postal current account of the Agenzia delle entrate or approved
  payment form -/
  | ordinario
  /-- @fonte tu_tributi_minori 85 1 b
  extraordinary: special marche cancelled by the public officer issuing the act
  or other designated offices -/
  | straordinarioMarche
  /-- @fonte tu_tributi_minori 85 1 c
  other ways set by the single tariff items -/
  | altroTariffa
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori 85 4
From 1 June 2005, where payment by marche is provided, payment is made
telematically (TU registro art. 141 c. 1 lett. a). -/
def pagamentoTelematico (dataPagamento : Data) (m : ModoPagamentoCG) : Bool :=
  m == .straordinarioMarche && (⟨2005, 6, 1⟩ : Data).le dataPagamento

/-- @fonte tu_tributi_minori 85 1
Taxes are paid as the tariff provides, in the ways a)–c); after 1 June 2005
marche give way to telematic payment (c. 4). -/
def modoEffettivo (dataPagamento : Data) (previstoTariffa : ModoPagamentoCG) : String :=
  if pagamentoTelematico dataPagamento previstoTariffa then "telematico"
  else match previstoTariffa with
    | .ordinario => "conto corrente postale o modello di pagamento"
    | .straordinarioMarche => "marche"
    | .altroTariffa => "modo previsto dalla voce di tariffa"

/-- @fonte tu_tributi_minori 85 2
When the amount depends on population, it is the population of «l'ultimo
censimento pubblicati nella Gazzetta Ufficiale». `censimenti` = (year,
population), oldest first. -/
def popolazioneRilevante (censimenti : List (Nat × Nat)) : Option Nat :=
  censimenti.getLast?.map (·.2)

/-! ## Artt. 86–89 -/

/-- @fonte tu_tributi_minori 86 1
Ordinary payments go to the Agenzia delle entrate office competent to issue
the act or receive the declaration. -/
def ufficioVersamento (ufficioCompetenteAtto : String) : String := ufficioCompetenteAtto

/-- @fonte tu_tributi_minori 87 1
The marche «sono equiparate a tutti gli effetti, anche penali, alle marche
da bollo». -/
def marcaEquiparataBollo : Bool := true

/-- Who benefits from booking on credit. -/
inductive Prenotante | stato | amministrazioneParificata | fondoEdificiCulto | ammessoGratuitoPatrocinio | altro
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori 88 1
Taxes on acts in proceedings concerning the State, administrations treated
as the State, the Fondo edifici di culto and persons admitted to legal aid
«sono prenotate a debito» (recovery per the legal-aid law). -/
def prenotataADebito (p : Prenotante) : Bool := p != .altro

/-- @fonte tu_tributi_minori 89 1
«Gli atti per i quali sono dovute le tasse non sono efficaci sino a quando
queste non siano pagate.» -/
def attoEfficace (tassaDovuta pagata : Bool) : Bool := !tassaDovuta || pagata

/-! ## Artt. 90–91 — Esenzioni -/

/-- @fonte tu_tributi_minori 90 1
Acts concerning amateur sports companies and associations are exempt. -/
def esenteSportDilettantistico (sportivaDilettantistica : Bool) : Bool := sportivaDilettantistica

/-- @fonte tu_tributi_minori 90 2
Deeds of incorporation, statutes and other acts needed for statutory duties
of political movements and parties are exempt. -/
def esentePartitiPolitici (attoPartitoObbligatorio : Bool) : Bool := attoPartitoObbligatorio

/-- @fonte tu_tributi_minori 91 1
Exemptions and reliefs in force on 31 December 1972 for cooperatives, their
consortia and mutual aid societies remain. @parziale the reliefs themselves
are in earlier laws: an input. -/
def esenzioneCooperative (cooperativaConsorzioOMutuoSoccorso esenzioneVigente1972 : Bool) : Bool :=
  cooperativaConsorzioOMutuoSoccorso && esenzioneVigente1972

/-! ## Artt. 92–98-bis — Tributi speciali -/

/-- @fonte tu_tributi_minori 92 1
Rights, proceeds and fees charged to citizens or bodies to be paid to State
employees are abolished, except those in the tables of allegato 5. -/
def dirittoMantenuto (inTabelleAllegato5 : Bool) : Bool := inTabelleAllegato5

/-- @fonte tu_tributi_minori 93 1
The rights kept are named «tributi speciali» and paid into the State budget
«entro trenta giorni dalla loro riscossione». -/
def termineVersamentoTributoSpeciale (riscossione : Giorno) : Giorno := riscossione + 30

/-- @fonte tu_tributi_minori 94 1
The title does not apply to the staff of the land registry offices. -/
def titoloApplicabile (personaleRegistriImmobiliari : Bool) : Bool := !personaleRegistriImmobiliari

inductive EnteEsente | regione | provincia | cittaMetropolitana | comune | enteBeneficenza | altro
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori 96 1
Regions (also autonomous), provinces, metropolitan cities, municipalities and
charities are exempt from the tributi speciali of table A (allegato 5) and
from cadastral services fees (TU registro allegato 2). -/
def enteEsenteTributiSpeciali (e : EnteEsente) : Bool := e != .altro

/-- @fonte tu_tributi_minori 96 2
Automated services identified by provvedimento are exempt from table A
tributi speciali. -/
def servizioAutomatizzatoEsente (automatizzato individuatoProvvedimento : Bool) : Bool :=
  automatizzato && individuatoProvvedimento

/-- @fonte tu_tributi_minori 97 1
For services of maritime, air and border health offices and border, port,
airport and inland-customs veterinary offices, table B tariffs «sono
raddoppiate». -/
def tariffaSanitaria (tariffaB : Euro) : Euro := 2 * tariffaB

/-- @fonte tu_tributi_minori 97 2
Outside hours or outside the customs area, at the operator's request and in
his main interest, «ulteriormente raddoppiate». -/
def tariffaSanitariaFuoriOrario (tariffaB : Euro) (fuoriOrarioARichiesta : Bool) : Euro :=
  if fuoriOrarioARichiesta then 2 * tariffaSanitaria tariffaB else tariffaSanitaria tariffaB

theorem fuori_orario : tariffaSanitariaFuoriOrario 1000 true = 4000 := by decide

/-- @fonte tu_tributi_minori 98 1
Voluntary collection of mortgage taxes and tributi speciali follows TU
versamenti art. 23. @parziale pure renvoi. -/
def riscossioneVolontariaRinvio : String := "TU versamenti art. 23"

/-- @fonte tu_tributi_minori 98-bis 1
For art. 14 of the tariff (allegato 4), «stazioni radioelettriche» include
«le apparecchiature terminali per il servizio radiomobile terrestre di
comunicazione». -/
def stazioneRadioelettrica (stazioneArt160 terminaleRadiomobile : Bool) : Bool :=
  stazioneArt160 || terminaleRadiomobile

/-! ## Art. 100 — Decorrenza -/

/-- @fonte tu_tributi_minori 100 1
The testo unico applies «a decorrere dal 1° gennaio 2027». -/
def tuApplicabile (d : Data) : Bool := (⟨2027, 1, 1⟩ : Data).le d

end LeanLeggi.Codice.TributiMinori
