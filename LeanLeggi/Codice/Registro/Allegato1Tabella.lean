import LeanLeggi.Codice.Registro.Allegato1
/-!
# TU imposta di registro — Allegato 1: tabella

«Atti per i quali non vi e' obbligo di chiedere la registrazione» (TU art. 7).
Each article of the tabella is a constructor of `AttoTabella1`; TU art. 7
(`attoInTabella`) takes the article number, and `attoInTabellaVoce` applies it.

Tabella art. 15 is missing from `data/allegati/tu_registro__Allegato_1.txt`
(the extraction cut the last line); its text is taken from
`data/akn/tu_registro.xml`.
-/
namespace LeanLeggi.Codice.Registro.Allegati
open LeanLeggi.Codice LeanLeggi.Codice.Registro

/-- @fonte tu_registro all.1 tabella.1
@fonte tu_registro all.1 tabella.2
@fonte tu_registro all.1 tabella.3.1.a
@fonte tu_registro all.1 tabella.3.1.b
@fonte tu_registro all.1 tabella.4
@fonte tu_registro all.1 tabella.5
@fonte tu_registro all.1 tabella.6
@fonte tu_registro all.1 tabella.7
@fonte tu_registro all.1 tabella.8.1
@fonte tu_registro all.1 tabella.9
@fonte tu_registro all.1 tabella.10
@fonte tu_registro all.1 tabella.11
@fonte tu_registro all.1 tabella.12
@fonte tu_registro all.1 tabella.13
@fonte tu_registro all.1 tabella.14
@fonte tu_registro all.1 tabella.15
The acts of the tabella, one constructor per article (art. 3 per letter). -/
inductive AttoTabella1
  /-- 1 «Atti del potere legislativo, atti relativi a referendum, atti posti in
  essere dall'amministrazione dello Stato, dalle regioni, province e comuni
  diversi da quelli relativi alla gestione dei loro patrimoni.» -/
  | t1
  /-- 2 «Atti, diversi da quelli espressamente contemplati nella tariffa,
  parte I, dell'autorita' giudiziaria in sede civile e penale, della Corte
  costituzionale, del Consiglio di Stato, della Corte dei conti, dei Tribunali
  amministrativi regionali, delle Corti di giustizia tributarie e degli organi
  di giurisdizioni speciali …; atti del contenzioso in materia elettorale e dei
  procedimenti disciplinari; procure alle liti.» -/
  | t2
  /-- 3 a) acts made to be produced «in procedimenti amministrativi, non
  giurisdizionali, iniziati d'ufficio o a richiesta di parte per ottenere
  provvedimenti di interesse pubblico» -/
  | t3a
  /-- 3 b) acts made to be produced «a enti di assistenza, beneficenza e
  previdenza, relativi a persone non assoggettate alle imposte sul reddito» -/
  | t3b
  /-- 4 «Atti di ultima volonta'.» -/
  | t4
  /-- 5 acts for the application, collection and refund of taxes, incl.
  judgments; guarantees required by law and their cancellation; acts on
  compulsory military or substitute civil service -/
  | t5
  /-- 6 «Atti per la formazione del catasto dei terreni e dei fabbricati.» -/
  | t6
  /-- 7 insurance, reinsurance and life-annuity contracts subject to the TU
  tributi minori titolo I tax and related acts; acts of authorized investment
  funds (institution, subscription, redemption of units) -/
  | t7
  /-- 8 c. 1 shares, bonds, other serial securities, government securities,
  and acts on their movement and sale and on currency and bullion, save
  tariff parte I art. 12 and parte II art. 2 -/
  | t8
  /-- 9 other acts of the companies and entities of tariff parte I art. 4,
  incl. appointment of officers and capital changes of cooperatives and
  mutual-aid societies -/
  | t9
  /-- 10 acts of the giudici di pace; acts under L. 533/1973; acts of TU art.
  178; employment contracts; mezzadria, colonia, soccida; grazing contracts -/
  | t10
  /-- 11 bills of exchange, cheques and acts on them; protests -/
  | t11
  /-- 12 «Atti di natura traslativa o dichiarativa aventi ad oggetto veicoli
  iscritti nel pubblico registro automobilistico.» -/
  | t12
  /-- 13 auction reports and nominations under art. 583 c.p.c. drawn up by
  delegated notaries -/
  | t13
  /-- 14 acts of political movements and parties required by law -/
  | t14
  /-- 15 «Contratti di arruolamento, esenti dalle imposte di bollo e di
  registro ai sensi dell'articolo 175 del testo unico.» -/
  | t15
  deriving DecidableEq, Repr

/-- Article number of a tabella act, as TU art. 7 c. 1 counts them. -/
def articoloTabella : AttoTabella1 → Nat
  | .t1 => 1 | .t2 => 2 | .t3a => 3 | .t3b => 3 | .t4 => 4 | .t5 => 5 | .t6 => 6
  | .t7 => 7 | .t8 => 8 | .t9 => 9 | .t10 => 10 | .t11 => 11 | .t12 => 12
  | .t13 => 13 | .t14 => 14 | .t15 => 15

/-- @fonte tu_registro all.1 tabella.3.notaI
«Ai fini della lettera b) all'atto deve essere allegato il certificato del
competente ufficio dell'Agenzia delle entrate attestante che il richiedente
non e' assoggettato a tributo.» Whether the act is in the tabella. -/
def inTabella (a : AttoTabella1) (certificatoAllegato : Bool) : Bool :=
  match a with
  | .t3b => certificatoAllegato
  | _ => true

/-- @fonte tu_registro all.1 tabella.8.2
«Per le sentenze, gli atti pubblici e le scritture private relative alla
negoziazione dei titoli indicati nel comma 1 si applica rispettivamente quanto
previsto dalla tariffa, parte I, articoli 8 e 12 e dalla medesima tariffa,
parte II, articolo 2.» -/
def voceNegoziazioneTitoli (forma : FormaAtto) (sentenza : VoceTariffa1) : VoceTariffa1 :=
  match forma with
  | .attoGiurisdizionale => sentenza
  | .attoPubblico | .scritturaPrivataAutenticata => .I_12
  | _ => .II_2_1

/-- @fonte tu_registro all.1 I.4.notaIII
«Per gli atti propri delle societa' ed enti diversi da quelli indicati nel
presente articolo si applica l'articolo 9 della tabella, di cui al presente
allegato.» -/
def attoSocietarioAltro : AttoTabella1 := .t9

/-- TU art. 7 c. 1 with the tabella: no obligation, fixed 200 euro if
presented (the parte I art. 12 measure); for articles other than 4, 5, 11 and
12, a public or authenticated act falls outside art. 7 (`none`). An act
under tabella art. 3 b) without the certificate is not in the tabella. -/
def attoInTabellaVoce (a : AttoTabella1) (certificatoAllegato : Bool) (forma : FormaAtto) :
    Option (Obbligo × Misura) :=
  if inTabella a certificatoAllegato then attoInTabella (articoloTabella a) forma fissa200 else none

/-- Scope of tariff parte I art. 12 over the tabella: public acts and
authenticated deeds «aventi per oggetto gli atti previsti nella stessa
tabella, esclusi quelli di cui agli articoli 4, 5, 11, 13 e 14» pay the fixed
200 euro in termine fisso. -/
def autenticatoTabellaInI_12 (a : AttoTabella1) : Bool :=
  !([4, 5, 11, 13, 14].contains (articoloTabella a))

/-- A will (tabella art. 4) as a public act: still no obligation, 200 euro if
presented. -/
theorem testamentoPubblico :
    attoInTabellaVoce .t4 false .attoPubblico = some (.nessuno, .fissa 20000) := by decide

/-- A sale of a car (tabella art. 12) by private deed: no obligation. -/
theorem autoveicolo :
    attoInTabellaVoce .t12 false .scritturaPrivataNonAutenticata = some (.nessuno, .fissa 20000) := by
  decide

end LeanLeggi.Codice.Registro.Allegati
