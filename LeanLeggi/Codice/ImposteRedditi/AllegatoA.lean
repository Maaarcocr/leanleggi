import LeanLeggi.Codice.ImposteRedditi.Art187_190
/-!
# TU imposte sui redditi — Allegato A (art. 188)
«Tipologie di societa' e imposte rientranti nell'ambito di applicazione del
regime delle operazioni straordinarie fra soggetti residenti in Stati membri
dell'Unione europea»: tabella 1 (companies), tabella 2 (taxes).

Item numbering: `1.<lettera>` for the entries of tabella 1 (`1.a-bis`,
`1.a-ter`, `1.k-bis` for «a bis)», «a ter)», «k bis)»), `1.nota1` for its
footnote, `2` for tabella 2.

In the source several entries (c, d, i, m, n, u, w, x, y, k bis) and the whole
of tabella 2 are «Parte di provvedimento in formato grafico»: the legal-form
names they contain are not in the text and are taken as an input
(`denominazioneParteGrafica`), and those entries are marked partial.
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
  /-- partial entries: the form is one of those in the graphic part of the
  entry for its legal system (input: the names are not in the source) -/
  denominazioneParteGrafica : Bool := false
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
«le societa' di diritto bulgaro denominate: [formato grafico] costituite in
conformita' della legislazione bulgara e dedite ad attivita' commerciali».
@fonte tu_imposte_redditi all.A 1.d
«le societa' di diritto ceco denominate [formato grafico]».
@fonte tu_imposte_redditi all.A 1.i
«le societa' di diritto greco denominate [formato grafico]».
@fonte tu_imposte_redditi all.A 1.m
«nel diritto cipriota: [formato grafico], ai sensi della legislazione
sull'imposta sul reddito».
@fonte tu_imposte_redditi all.A 1.n
«le societa' di diritto lettone denominate [formato grafico]».
@fonte tu_imposte_redditi all.A 1.u
«le societa' di diritto polacco denominate [formato grafico]».
@fonte tu_imposte_redditi all.A 1.w
«le societa' di diritto rumeno denominate: [formato grafico]».
@fonte tu_imposte_redditi all.A 1.x
«le societa' di diritto sloveno denominate [formato grafico]».
@fonte tu_imposte_redditi all.A 1.y
«le societa' di diritto slovacco denominate [formato grafico]».
@fonte tu_imposte_redditi all.A 1.k-bis
«le societa' di diritto croato denominate [formato grafico], e altre
societa' costituite conformemente al diritto croato e soggette all'imposta
croata sugli utili».
Tabella 1, entries whose list of names is in graphic form.
@parziale the legal-form names are «Parte di provvedimento in formato grafico» in the source: membership in them is the input `denominazioneParteGrafica` -/
def tabella1Grafica (s : SocietaTabella1) : Bool :=
  match s.ordinamento with
  | .bulgaria => s.denominazioneParteGrafica && s.costituitaSecondoOrdinamento && s.attivitaCommerciale
  | .cechia | .grecia | .cipro | .lettonia | .polonia | .romania | .slovenia | .slovacchia =>
      s.denominazioneParteGrafica
  | .croazia =>
      s.denominazioneParteGrafica || (s.costituitaSecondoOrdinamento && s.soggettaImpostaSocietaNazionale)
  | _ => false

/-- @fonte tu_imposte_redditi all.A 1.nota1
«Da considerare automaticamente aggiornata in conformita' con eventuali
modifiche dell'allegato alla direttiva 2009/133/CE del Consiglio del 19
ottobre 2009» (also art. 188 c. 1 a)). A form added by an amendment of that
annex (input) is in tabella 1. -/
def inTabella1 (s : SocietaTabella1) (aggiuntaDaModificaDirettiva : Bool := false) : Bool :=
  tabella1Testuale s || tabella1Grafica s || aggiuntaDaModificaDirettiva

/-- @fonte tu_imposte_redditi all.A 2
«TABELLA 2 ELENCO DELLE IMPOSTE»: the taxes of art. 188 c. 1 a) («sottoposti
a una delle imposte indicate nella tabella 2 … o ad altra che in futuro la
sostituisca, senza possibilita' di opzione»).
@parziale the whole table is «Parte di provvedimento in formato grafico» in the source: whether a tax is listed is an input -/
def soggettoTabella2 (impostaElencata impostaSostitutiva senzaOpzione : Bool) : Bool :=
  (impostaElencata || impostaSostitutiva) && senzaOpzione

/-- @fonte tu_imposte_redditi 188 1 a
«… che appartengano alle categorie indicate nella tabella 1, allegato A …, e
siano sottoposti a una delle imposte indicate nella tabella 2, allegato A …
senza possibilita' di opzione». Builds the `A188.Soggetto` of an EU company
from the Allegato A tests.
@parziale tabella 2 and some tabella 1 names are in graphic form in the source -/
def soggettoAllegatoA (s : SocietaTabella1) (aggiuntaDaModificaDirettiva : Bool)
    (residenteItalia residenteUE nonResidenteExtraUEPerConvenzione : Bool)
    (impostaElencata impostaSostitutiva senzaOpzione : Bool) : A188.Soggetto :=
  { formaAmmessa := inTabella1 s aggiuntaDaModificaDirettiva
    residenteItalia, residenteUE, nonResidenteExtraUEPerConvenzione
    soggettoAImpostaTabella2 := soggettoTabella2 impostaElencata impostaSostitutiva senzaOpzione }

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

end LeanLeggi.Codice.ImposteRedditi.Allegati
