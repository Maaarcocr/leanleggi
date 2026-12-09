import LeanLeggi.Codice.ImposteRedditi.Art187_190
/-!
# TU imposte sui redditi — Allegato A (art. 188)
«Tipologie di societa' e imposte rientranti nell'ambito di applicazione del
regime delle operazioni straordinarie fra soggetti residenti in Stati membri
dell'Unione europea»: tabella 1 (companies), tabella 2 (taxes).

Item numbering: `1.<lettera>` for the entries of tabella 1 (`1.a-bis`,
`1.a-ter`, `1.k-bis` for «a bis)», «a ter)», «k bis)»), `1.nota1` for its
footnote, `2.<n>` for the rows of tabella 2.

Entries c, d, i, m, n, u, w, x, y, k bis of tabella 1 and the whole of
tabella 2 are «Parte di provvedimento in formato grafico» in the Normattiva
export; their text is taken from the Gazzetta Ufficiale publication (S.O. n.
26/L to G.U. n. 152 of 3 July 2026, pp. 329–332). Tabella 2 rows are
numbered `2.1`–`2.28` in the order printed.
-/
namespace LeanLeggi.Codice.ImposteRedditi.Allegati
open LeanLeggi.Codice LeanLeggi.Codice.ImposteRedditi.ParteB

/-- The legal system under which a company is constituted (one per entry of
tabella 1, entry a) being the EU-law forms). -/
inductive Ordinamento
  | belgio | bulgaria | cechia | danimarca | germania | estonia | irlanda | grecia
  | spagna | francia | italia | cipro | lettonia | lituania | lussemburgo | ungheria
  | malta | paesiBassi | austria | polonia | portogallo | romania | slovenia
  | slovacchia | finlandia | svezia | regnoUnito | croazia
  /-- any other legal system (no entry) -/
  | altro
  deriving DecidableEq, Repr

/-- Facts about a company for tabella 1. Names are compared verbatim with the
denominations in the annex. -/
structure SocietaTabella1 where
  ordinamento : Ordinamento
  /-- the company's legal form, as denominated in the annex (e.g.
  «Aktiengesellschaft») -/
  denominazione : String := ""
  /-- a) SE under Reg. (CE) 2157/2001 / Dir. 2001/86/CE, or SCE under Reg.
  (CE) 1435/2003 / Dir. 2003/72/CE -/
  seOSce : Bool := false
  /-- constituted under the legislation of its legal system -/
  costituitaSecondoOrdinamento : Bool := false
  /-- subject to that State's corporate tax (b, f, k, p, s: «soggette
  all'imposta … sulle societa'»; k bis: «sugli utili») -/
  soggettaImpostaSocietaNazionale : Bool := false
  /-- c), v), l): carries on commercial (v: or industrial) activity -/
  attivitaCommerciale : Bool := false
  /-- e) taxable income computed and taxed under the general rules for
  «aktieselskaber» -/
  tassataComeAktieselskaber : Bool := false
  /-- j) public-law body operating under private law; k) public institution
  or undertaking of industrial and commercial character; l) public or
  private «ente»; v) other legal person -/
  entePubblicoOAltroEnte : Bool := false
  /-- k) «societes civiles» automatically subject to corporate tax -/
  soggettaAutomaticamenteIS : Bool := false
  /-- v) commercial company or civil company in commercial form -/
  formaCommerciale : Bool := false
  deriving DecidableEq, Repr

def SocietaTabella1.denominazioneIn (s : SocietaTabella1) (l : List String) : Bool := l.contains s.denominazione

/-- @fonte tu_imposte_redditi all.A 1.a
«le societa' (SE) costituite a norma del regolamento (CE) n. 2157/2001 … e
le societa' cooperative (SCE) costituite a norma del regolamento (CE) n.
1435/2003».
@fonte tu_imposte_redditi all.A 1.b
Belgian «societe' anonyme»/«naamloze vennootschap», … «societe' en
commandite simple»/«gewone commanditaire vennootschap», public undertakings
in those forms, «e altre societa' costituite in conformita' della
legislazione belga e soggette all'imposta belga sulle societa'».
@fonte tu_imposte_redditi all.A 1.e
Danish «aktieselskab» and «anpartsselskab»; other companies taxed under the
corporate tax law insofar as their income is computed and taxed under the
general rules for «aktieselskaber».
@fonte tu_imposte_redditi all.A 1.f
German «Aktiengesellschaft», «Kommanditgesellschaft auf Aktien»,
«Gesellschaft mit beschränkter Haftung», «Versicherungsverein auf
Gegenseitigkeit», «Erwerbs-und Wirtschaftsgenossenschaft», «Betriebe
gewerblicher Art von juristischen Personen des öffentlichen Rechts» and
other companies under German law subject to German corporate tax.
@fonte tu_imposte_redditi all.A 1.g
Estonian «täisühing», «usaldusühing», «osaühing», «aktsiaselts»,
«tulundusühistu».
@fonte tu_imposte_redditi all.A 1.h
«le societa' registrate o costituite a norma del diritto irlandese, gli enti
registrati sotto il regime dell'«Industrial and Provident Societies Act», le
«building societies» … e le «trustee savings banks»».
@fonte tu_imposte_redditi all.A 1.j
Spanish «sociedad anonima», «sociedad comanditaria por acciones»,
«sociedad de responsabilidad limitada» and public-law bodies operating
under private law.
@fonte tu_imposte_redditi all.A 1.k
French «societe' anonyme», «societe' en commandite par actions», «societe'
a' responsabilite' limitee», «societes par actions simplifiees», «societes
d'assurances mutuelles», «caisses d'epargne et de prevoyance», «societes
civiles» automatically subject to corporate tax, «cooperatives», «unions de
cooperatives», public industrial and commercial institutions and
undertakings, and other companies subject to French corporate tax.
@fonte tu_imposte_redditi all.A 1.l
Italian «societa' per azioni», «societa' in accomandita per azioni»,
«societa' a responsabilita' limitata», «societa' cooperative», «societa' di
mutua assicurazione», «nonche' gli enti pubblici e privati che esercitano
attivita' unicamente o parzialmente commerciali».
@fonte tu_imposte_redditi all.A 1.o
«le societa' costituite in conformita' della legislazione lituana».
@fonte tu_imposte_redditi all.A 1.p
Luxembourg «societe' anonyme», «societe' en commandite par actions»,
«societe' a' responsabilite' limitee», «societe' cooperative», «societe'
cooperative organisee comme une societe' anonyme», «association
d'assurances mutuelles», «association d'epargne-pension», «entreprise de
nature commerciale, industrielle ou miniere de l'Etat, …» and other
companies subject to Luxembourg corporate tax.
@fonte tu_imposte_redditi all.A 1.q
Hungarian «közkereseti tarsasag», «beteti tarsasag», «közös vallalat»,
«korlatolt felel6ssegu tarsasag», «reszvenytarsasag», «egyesi.les»,
«közhasznu' tarsasag», «szövetkezet» (spelled as in the source).
@fonte tu_imposte_redditi all.A 1.r
Maltese «Kumpaniji ta' Responsabilita' Limitata», «Soejetajiet en
commandite li l-kapital taghhom maqsum f'azzjonijiet».
@fonte tu_imposte_redditi all.A 1.s
Dutch «naamloze vennootschap», «besloten vennootschap met beperkte
aansprakelijkheid», «open commanditaire vennootschap», «coöperatie»,
«onderlinge waarborgmaatschappij», «fonds voor gemene rekening»,
«vereniging op coöperatieve grondslag», «vereniging welke op onderlinge
grondslag als verzekeraar of kredietinstelling optreedt» and other
companies subject to Dutch corporate tax.
@fonte tu_imposte_redditi all.A 1.t
Austrian «Aktiengesellschaft», «Gesellschaft mit beschränkter Haftung»,
«Erwerbs - und Wirtschaftsgenossenschaften».
@fonte tu_imposte_redditi all.A 1.v
«le societa' commerciali o le societa' civili di forma commerciale, nonche'
altre persone giuridiche che esercitano attivita' commerciali o
industriali, costituite conformemente al diritto portoghese».
@fonte tu_imposte_redditi all.A 1.z
Finnish «osakeyhtiö»/«aktiebolag», «osuuskunta»/«andelslag»,
«säästöpankki»/«sparbank», «vakuutusyhtiö»/«försäkringsbolag».
@fonte tu_imposte_redditi all.A 1.a-bis
Swedish «aktiebolag», «bankaktiebolag», «försäkringsaktiebolag»,
«ekonomiska föreningar», «sparbanker», «ömsesidiga försäkringsbolag».
@fonte tu_imposte_redditi all.A 1.a-ter
«le societa' costituite conformemente al diritto del Regno Unito».
Tabella 1, entries whose content is wholly in the text. -/
def tabella1Testuale (s : SocietaTabella1) : Bool :=
  s.seOSce ||
  match s.ordinamento with
  | .belgio =>
      s.denominazioneIn ["societe' anonyme", "naamloze vennootschap",
        "societe' en commandite par actions", "commanditaire vennootschap op aandelen",
        "societe' privee a' responsabilite' limitee", "besloten vennootschap met beperkte aansprakelijkheid",
        "societe' cooperative a' responsabilite' limitee", "coöperatieve vennootschap met beperkte aansprakelijkheid",
        "societe' cooperative a' responsabilite' illimitee", "coöperatieve vennootschap met onbeperkte aansprakelijkheid",
        "societe' en nom collectif", "vennootschap onder firma",
        "societe' en commandite simple", "gewone commanditaire vennootschap"] ||
      (s.costituitaSecondoOrdinamento && s.soggettaImpostaSocietaNazionale)
  | .danimarca =>
      s.denominazioneIn ["aktieselskab", "anpartsselskab"] ||
      (s.soggettaImpostaSocietaNazionale && s.tassataComeAktieselskaber)
  | .germania =>
      s.denominazioneIn ["Aktiengesellschaft", "Kommanditgesellschaft auf Aktien",
        "Gesellschaft mit beschränkter Haftung", "Versicherungsverein auf Gegenseitigkeit",
        "Erwerbs-und Wirtschaftsgenossenschaft",
        "Betriebe gewerblicher Art von juristischen Personen des öffentlichen Rechts"] ||
      (s.costituitaSecondoOrdinamento && s.soggettaImpostaSocietaNazionale)
  | .estonia =>
      s.denominazioneIn ["täisühing", "usaldusühing", "osaühing", "aktsiaselts", "tulundusühistu"]
  | .irlanda =>
      s.costituitaSecondoOrdinamento ||
      s.denominazioneIn ["Industrial and Provident Societies Act", "building societies",
        "trustee savings banks"]
  | .spagna =>
      s.denominazioneIn ["sociedad anonima", "sociedad comanditaria por acciones",
        "sociedad de responsabilidad limitada"] || s.entePubblicoOAltroEnte
  | .francia =>
      s.denominazioneIn ["societe' anonyme", "societe' en commandite par actions",
        "societe' a' responsabilite' limitee", "societes par actions simplifiees",
        "societes d'assurances mutuelles", "caisses d'epargne et de prevoyance",
        "cooperatives", "unions de cooperatives"] ||
      (s.denominazioneIn ["societes civiles"] && s.soggettaAutomaticamenteIS) ||
      s.entePubblicoOAltroEnte ||
      (s.costituitaSecondoOrdinamento && s.soggettaImpostaSocietaNazionale)
  | .italia =>
      s.denominazioneIn ["societa' per azioni", "societa' in accomandita per azioni",
        "societa' a responsabilita' limitata", "societa' cooperative",
        "societa' di mutua assicurazione"] ||
      (s.entePubblicoOAltroEnte && s.attivitaCommerciale)
  | .lituania => s.costituitaSecondoOrdinamento
  | .lussemburgo =>
      s.denominazioneIn ["societe' anonyme", "societe' en commandite par actions",
        "societe' a' responsabilite' limitee", "societe' cooperative",
        "societe' cooperative organisee comme une societe' anonyme",
        "association d'assurances mutuelles", "association d'epargne-pension",
        "entreprise de nature commerciale, industrielle ou miniere de l'Etat, des communes, des syndicats de communes, des etablissements publics et des autres personnes morales de droit public"] ||
      (s.costituitaSecondoOrdinamento && s.soggettaImpostaSocietaNazionale)
  | .ungheria =>
      s.denominazioneIn ["közkereseti tarsasag", "beteti tarsasag", "közös vallalat",
        "korlatolt felel6ssegu tarsasag", "reszvenytarsasag", "egyesi.les",
        "közhasznu' tarsasag", "szövetkezet"]
  | .malta =>
      s.denominazioneIn ["Kumpaniji ta' Responsabilita' Limitata",
        "Soejetajiet en commandite li l-kapital taghhom maqsum f'azzjonijiet"]
  | .paesiBassi =>
      s.denominazioneIn ["naamloze vennootschap", "besloten vennootschap met beperkte aansprakelijkheid",
        "open commanditaire vennootschap", "coöperatie", "onderlinge waarborgmaatschappij",
        "fonds voor gemene rekening", "vereniging op coöperatieve grondslag",
        "vereniging welke op onderlinge grondslag als verzekeraar of kredietinstelling optreedt"] ||
      (s.costituitaSecondoOrdinamento && s.soggettaImpostaSocietaNazionale)
  | .austria =>
      s.denominazioneIn ["Aktiengesellschaft", "Gesellschaft mit beschränkter Haftung",
        "Erwerbs - und Wirtschaftsgenossenschaften"]
  | .portogallo =>
      s.costituitaSecondoOrdinamento && (s.formaCommerciale || (s.entePubblicoOAltroEnte && s.attivitaCommerciale))
  | .finlandia =>
      s.denominazioneIn ["osakeyhtiö", "aktiebolag", "osuuskunta", "andelslag",
        "säästöpankki", "sparbank", "vakuutusyhtiö", "försäkringsbolag"]
  | .svezia =>
      s.denominazioneIn ["aktiebolag", "bankaktiebolag", "försäkringsaktiebolag",
        "ekonomiska föreningar", "sparbanker", "ömsesidiga försäkringsbolag"]
  | .regnoUnito => s.costituitaSecondoOrdinamento
  | _ => false

/-- @fonte tu_imposte_redditi all.A 1.c
«le societa' di diritto bulgaro denominate: «събирателното дружество»,
«командитното дружество», «дружеството с ограничена отговорност»,
«акционерното дружество», «командитното дружество с акции», «кооперации»,
«кооперативни съюзи» e «държавни предприятия» costituite in conformita'
della legislazione bulgara e dedite ad attivita' commerciali».
@fonte tu_imposte_redditi all.A 1.d
«le societa' di diritto ceco denominate «akciová společnost» e «společnost s
ručením omezeným»».
@fonte tu_imposte_redditi all.A 1.i
«le societa' di diritto greco denominate «ανώνυμη εταιρεία» e «εταιρεία
περιορισμένης ευθύνης (Ε.Π.Ε.)»».
@fonte tu_imposte_redditi all.A 1.m
«nel diritto cipriota: «εταιρείες», ai sensi della legislazione sull'imposta
sul reddito» (the qualifier is part of the definition of the term, so the
test is on the name).
@fonte tu_imposte_redditi all.A 1.n
«le societa' di diritto lettone denominate «akciju sabiedrība» e «sabiedrība
ar ierobežotu atbildību»».
@fonte tu_imposte_redditi all.A 1.u
«le societa' di diritto polacco denominate «spółka akcyjna» e «spółka z
ograniczoną odpowiedzialnością»».
@fonte tu_imposte_redditi all.A 1.w
«le societa' di diritto rumeno denominate: «societăți pe acțiuni»,
«societăți în comandită pe acțiuni» e «societăți cu răspundere limitată»».
@fonte tu_imposte_redditi all.A 1.x
«le societa' di diritto sloveno denominate «delniška družba», «komanditna
družba» e «družba z omejeno odgovornostjo»».
@fonte tu_imposte_redditi all.A 1.y
«le societa' di diritto slovacco denominate «akciová spoločnosť»,
«spoločnosť s ručením obmedzeným» e «komanditná spoločnosť»».
@fonte tu_imposte_redditi all.A 1.k-bis
«le societa' di diritto croato denominate «dioničko društvo», «društvo s
ograničenom odgovornošću», e altre societa' costituite conformemente al
diritto croato e soggette all'imposta croata sugli utili».
Tabella 1, the entries that Normattiva serves as «Parte di provvedimento in
formato grafico». Text from the Gazzetta Ufficiale publication (S.O. n. 26/L
to G.U. n. 152 of 3 July 2026, pp. 329–331); the names are spelled as printed
there (the PDF text layer is garbled for these words — shifted Latin glyphs,
Greek and Cyrillic fonts without a Unicode map — so they were read from the
rendered page and checked against the glyph substitution). No amendment of
the annex is recorded in the consolidated text. -/
def tabella1Grafica (s : SocietaTabella1) : Bool :=
  match s.ordinamento with
  | .bulgaria =>
      s.denominazioneIn ["събирателното дружество", "командитното дружество",
        "дружеството с ограничена отговорност", "акционерното дружество",
        "командитното дружество с акции", "кооперации", "кооперативни съюзи",
        "държавни предприятия"] &&
      s.costituitaSecondoOrdinamento && s.attivitaCommerciale
  | .cechia => s.denominazioneIn ["akciová společnost", "společnost s ručením omezeným"]
  | .grecia => s.denominazioneIn ["ανώνυμη εταιρεία", "εταιρεία περιορισμένης ευθύνης (Ε.Π.Ε.)"]
  | .cipro => s.denominazioneIn ["εταιρείες"]
  | .lettonia => s.denominazioneIn ["akciju sabiedrība", "sabiedrība ar ierobežotu atbildību"]
  | .polonia => s.denominazioneIn ["spółka akcyjna", "spółka z ograniczoną odpowiedzialnością"]
  | .romania =>
      s.denominazioneIn ["societăți pe acțiuni", "societăți în comandită pe acțiuni",
        "societăți cu răspundere limitată"]
  | .slovenia =>
      s.denominazioneIn ["delniška družba", "komanditna družba", "družba z omejeno odgovornostjo"]
  | .slovacchia =>
      s.denominazioneIn ["akciová spoločnosť", "spoločnosť s ručením obmedzeným", "komanditná spoločnosť"]
  | .croazia =>
      s.denominazioneIn ["dioničko društvo", "društvo s ograničenom odgovornošću"] ||
      (s.costituitaSecondoOrdinamento && s.soggettaImpostaSocietaNazionale)
  | _ => false

/-- @fonte tu_imposte_redditi all.A 1.nota1
«Da considerare automaticamente aggiornata in conformita' con eventuali
modifiche dell'allegato alla direttiva 2009/133/CE del Consiglio del 19
ottobre 2009» (also art. 188 c. 1 a)). A form added by an amendment of that
annex (input) is in tabella 1. -/
def inTabella1 (s : SocietaTabella1) (aggiuntaDaModificaDirettiva : Bool := false) : Bool :=
  tabella1Testuale s || tabella1Grafica s || aggiuntaDaModificaDirettiva

/-- A tax of tabella 2: the State it is listed for and its name as printed. -/
structure ImpostaTabella2 where
  stato : Ordinamento
  nome : String
  deriving DecidableEq, Repr

/-- «TABELLA 2 ELENCO DELLE IMPOSTE», one row per dash, in the order printed
(Croatia comes after France). Text from the Gazzetta Ufficiale publication
(S.O. n. 26/L to G.U. n. 152 of 3 July 2026, pp. 331–332): Normattiva serves
the whole table as «Parte di provvedimento in formato grafico». No amendment
is recorded in the consolidated text.
@fonte tu_imposte_redditi all.A 2.1
«— impôt des sociétés/vennootschapsbelasting in Belgio»
@fonte tu_imposte_redditi all.A 2.2
«— корпоративен данък in Bulgaria»
@fonte tu_imposte_redditi all.A 2.3
«— daň z příjmů právnických osob nella Repubblica ceca»
@fonte tu_imposte_redditi all.A 2.4
«— selskabsskat in Danimarca»
@fonte tu_imposte_redditi all.A 2.5
«— Körperschaftssteuer in Germania»
@fonte tu_imposte_redditi all.A 2.6
«— tulumaks in Estonia»
@fonte tu_imposte_redditi all.A 2.7
«— corporation tax in Irlanda»
@fonte tu_imposte_redditi all.A 2.8
«— φόρος εισοδήματος νομικών προσώπων κερδοσκοπικού χαρακτήρα in Grecia»
@fonte tu_imposte_redditi all.A 2.9
«— impuesto sobre sociedades in Spagna»
@fonte tu_imposte_redditi all.A 2.10
«— impôt sur les sociétés in Francia»
@fonte tu_imposte_redditi all.A 2.11
«— porez na dobit in Croazia»
@fonte tu_imposte_redditi all.A 2.12
«— imposta sul reddito delle società in Italia»
@fonte tu_imposte_redditi all.A 2.13
«— φόρος εισοδήματος a Cipro»
@fonte tu_imposte_redditi all.A 2.14
«— uzņēmumu ienākuma nodoklis in Lettonia»
@fonte tu_imposte_redditi all.A 2.15
«— pelno mokestis in Lituania»
@fonte tu_imposte_redditi all.A 2.16
«— impôt sur le revenu des collectivités in Lussemburgo»
@fonte tu_imposte_redditi all.A 2.17
«— társasági adó in Ungheria»
@fonte tu_imposte_redditi all.A 2.18
«— taxxa fuq l-income a Malta»
@fonte tu_imposte_redditi all.A 2.19
«— vennootschapsbelasting nei Paesi Bassi»
@fonte tu_imposte_redditi all.A 2.20
«— Körperschaftssteuer in Austria»
@fonte tu_imposte_redditi all.A 2.21
«— podatek dochodowy od osób prawnych in Polonia»
@fonte tu_imposte_redditi all.A 2.22
«— imposto sobre o rendimento das pessoas colectivas in Portogallo»
@fonte tu_imposte_redditi all.A 2.23
«— impozit pe profit in Romania»
@fonte tu_imposte_redditi all.A 2.24
«— davek od dobička pravnih oseb in Slovenia»
@fonte tu_imposte_redditi all.A 2.25
«— daň z príjmov právnických osôb in Slovacchia»
@fonte tu_imposte_redditi all.A 2.26
«— yhteisöjen tulovero/inkomstskatten för samfund in Finlandia»
@fonte tu_imposte_redditi all.A 2.27
«— statlig inkomstskatt in Svezia»
@fonte tu_imposte_redditi all.A 2.28
«— corporation tax nel Regno Unito» -/
def tabella2 : List ImpostaTabella2 := [
  ⟨.belgio, "impôt des sociétés/vennootschapsbelasting"⟩,
  ⟨.bulgaria, "корпоративен данък"⟩,
  ⟨.cechia, "daň z příjmů právnických osob"⟩,
  ⟨.danimarca, "selskabsskat"⟩,
  ⟨.germania, "Körperschaftssteuer"⟩,
  ⟨.estonia, "tulumaks"⟩,
  ⟨.irlanda, "corporation tax"⟩,
  ⟨.grecia, "φόρος εισοδήματος νομικών προσώπων κερδοσκοπικού χαρακτήρα"⟩,
  ⟨.spagna, "impuesto sobre sociedades"⟩,
  ⟨.francia, "impôt sur les sociétés"⟩,
  ⟨.croazia, "porez na dobit"⟩,
  ⟨.italia, "imposta sul reddito delle società"⟩,
  ⟨.cipro, "φόρος εισοδήματος"⟩,
  ⟨.lettonia, "uzņēmumu ienākuma nodoklis"⟩,
  ⟨.lituania, "pelno mokestis"⟩,
  ⟨.lussemburgo, "impôt sur le revenu des collectivités"⟩,
  ⟨.ungheria, "társasági adó"⟩,
  ⟨.malta, "taxxa fuq l-income"⟩,
  ⟨.paesiBassi, "vennootschapsbelasting"⟩,
  ⟨.austria, "Körperschaftssteuer"⟩,
  ⟨.polonia, "podatek dochodowy od osób prawnych"⟩,
  ⟨.portogallo, "imposto sobre o rendimento das pessoas colectivas"⟩,
  ⟨.romania, "impozit pe profit"⟩,
  ⟨.slovenia, "davek od dobička pravnih oseb"⟩,
  ⟨.slovacchia, "daň z príjmov právnických osôb"⟩,
  ⟨.finlandia, "yhteisöjen tulovero/inkomstskatten för samfund"⟩,
  ⟨.svezia, "statlig inkomstskatt"⟩,
  ⟨.regnoUnito, "corporation tax"⟩]


def inTabella2 (i : ImpostaTabella2) : Bool := tabella2.contains i

/-- @fonte tu_imposte_redditi 188 1 a
«… e siano sottoposti a una delle imposte indicate nella tabella 2, allegato
A del presente testo unico o ad altra che in futuro la sostituisca, senza
possibilita' di opzione». The tax a company pays is checked against
`tabella2` (any listed tax, as the article says «una delle imposte», not
the one of its own State); a later tax replacing a listed one, and the
absence of an option, are facts. -/
def soggettoTabella2 (imposta : ImpostaTabella2) (impostaSostitutiva senzaOpzione : Bool) : Bool :=
  (inTabella2 imposta || impostaSostitutiva) && senzaOpzione

/-- @fonte tu_imposte_redditi 188 1 a
«… che appartengano alle categorie indicate nella tabella 1, allegato A …, e
siano sottoposti a una delle imposte indicate nella tabella 2, allegato A …
senza possibilita' di opzione». Builds the `A188.Soggetto` of an EU company
from the Allegato A tests, both now computed from the encoded tables. -/
def soggettoAllegatoA (s : SocietaTabella1) (aggiuntaDaModificaDirettiva : Bool)
    (residenteItalia residenteUE nonResidenteExtraUEPerConvenzione : Bool)
    (imposta : ImpostaTabella2) (impostaSostitutiva senzaOpzione : Bool) : A188.Soggetto :=
  { formaAmmessa := inTabella1 s aggiuntaDaModificaDirettiva
    residenteItalia, residenteUE, nonResidenteExtraUEPerConvenzione
    soggettoAImpostaTabella2 := soggettoTabella2 imposta impostaSostitutiva senzaOpzione }

/-- A German GmbH and an Italian srl are in tabella 1. -/
theorem gmbh_srl :
    inTabella1 { ordinamento := .germania, denominazione := "Gesellschaft mit beschränkter Haftung" } = true ∧
    inTabella1 { ordinamento := .italia, denominazione := "societa' a responsabilita' limitata" } = true := by decide

/-- An Italian «societa' in nome collettivo» is not in tabella 1, whereas
the Belgian «societe' en nom collectif» is. -/
theorem snc_esclusa_belga_inclusa :
    inTabella1 { ordinamento := .italia, denominazione := "societa' in nome collettivo" } = false ∧
    inTabella1 { ordinamento := .belgio, denominazione := "societe' en nom collectif" } = true := by decide

/-- A French «societe' civile» is in tabella 1 only if automatically subject
to corporate tax. -/
theorem societe_civile :
    inTabella1 { ordinamento := .francia, denominazione := "societes civiles" } = false ∧
    inTabella1 { ordinamento := .francia, denominazione := "societes civiles",
                 soggettaAutomaticamenteIS := true } = true := by decide


/-- A Polish «spółka z ograniczoną odpowiedzialnością» and a Croatian
«dioničko društvo» are in tabella 1; a Bulgarian «акционерното дружество»
only if constituted under Bulgarian law and carrying on commercial activity
(entry c)). -/
theorem voci_grafiche_tabella1 :
    inTabella1 { ordinamento := .polonia, denominazione := "spółka z ograniczoną odpowiedzialnością" } = true ∧
    inTabella1 { ordinamento := .croazia, denominazione := "dioničko društvo" } = true ∧
    inTabella1 { ordinamento := .bulgaria, denominazione := "акционерното дружество" } = false ∧
    inTabella1 { ordinamento := .bulgaria, denominazione := "акционерното дружество",
                 costituitaSecondoOrdinamento := true, attivitaCommerciale := true } = true := by decide

/-- A Czech «veřejná obchodní společnost» (general partnership) is not in
entry d), which lists only «akciová společnost» and «společnost s ručením
omezeným»; a Greek Ε.Π.Ε. is in entry i). -/
theorem ceca_greca :
    inTabella1 { ordinamento := .cechia, denominazione := "veřejná obchodní společnost" } = false ∧
    inTabella1 { ordinamento := .grecia, denominazione := "εταιρεία περιορισμένης ευθύνης (Ε.Π.Ε.)" } = true := by decide

/-- Tabella 2 has 28 rows, one for each State of tabella 1 (every
`Ordinamento` but `altro`), and no State twice. -/
theorem tabella2_un_imposta_per_stato :
    tabella2.length = 28 ∧
    [Ordinamento.belgio, .bulgaria, .cechia, .danimarca, .germania, .estonia, .irlanda, .grecia,
      .spagna, .francia, .italia, .cipro, .lettonia, .lituania, .lussemburgo, .ungheria,
      .malta, .paesiBassi, .austria, .polonia, .portogallo, .romania, .slovenia,
      .slovacchia, .finlandia, .svezia, .regnoUnito, .croazia].all
      (fun o => (tabella2.filter (·.stato == o)).length == 1) = true ∧
    tabella2.all (·.stato != .altro) = true := by decide

/-- A German GmbH resident in Germany and subject without option to the
«Körperschaftssteuer» is an eligible EU participant of art. 188; the same
company paying a tax not in tabella 2 (and not replacing one) is not. -/
theorem gmbh_ammessa :
    let g : SocietaTabella1 := { ordinamento := .germania, denominazione := "Gesellschaft mit beschränkter Haftung" }
    A188.ammesso (soggettoAllegatoA g false false true true ⟨.germania, "Körperschaftssteuer"⟩ false true) = true ∧
    A188.ammesso (soggettoAllegatoA g false false true true ⟨.germania, "Gewerbesteuer"⟩ false true) = false := by decide

end LeanLeggi.Codice.ImposteRedditi.Allegati
