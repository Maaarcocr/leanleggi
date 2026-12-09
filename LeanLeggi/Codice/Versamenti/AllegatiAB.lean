import LeanLeggi.Codice.Versamenti.Art048_055
/-!
# TU versamenti e riscossione — Allegati A and B (art. 53)
Allegato A (company forms, art. 53 c. 1 a) and c. 4 a)) and Allegato B
(taxes, art. 53 c. 4 a), b) and c) 2)) of the interest-and-royalties
exemption (Directive 2003/49/CE).

The Normattiva export (vigenza 9 Dec 2026) gives each annex only as its
heading and «Parte di provvedimento in formato grafico». The text encoded
here is that of the Gazzetta Ufficiale publication (D.Lgs. 33/2025, S.O. n.
8/L to G.U. n. 71 of 26 March 2025, pp. 149–151). The PDF text layer is
garbled for the entries in non-Latin scripts and for several Central-European
ones (fonts without a Unicode map), so those names were read from the
rendered page. Names are spelled as printed, typos included (e.g. p)
«aktieboag», bb) «spólka», cc) «delnška družba»: see `AnomalieAllegatiGU`).
No amendment of either annex is recorded in the consolidated text, and no
decree under art. 53 c. 8 is quoted in it.

Item numbering: `all.A <lettera>` for the entries a)–gg) of Allegato A
(letters as printed: a)–v), z), aa)–gg)); `all.B <n>` for the items 1)–28)
of Allegato B.
-/
namespace LeanLeggi.Codice.Versamenti.Allegati53
open LeanLeggi.Codice LeanLeggi.Codice.Versamenti

/-- The State under whose law a company is constituted (Allegato A) or which
levies a tax (Allegato B). -/
inductive Stato
  | belgio | danimarca | germania | grecia | spagna | francia | irlanda | italia
  | lussemburgo | paesiBassi | austria | portogallo | finlandia | svezia | regnoUnito
  | cechia | estonia | cipro | lettonia | lituania | ungheria | malta | polonia
  | slovenia | slovacchia | bulgaria | romania | croazia
  /-- any other State (no entry) -/
  | altro
  deriving DecidableEq, Repr

/-- Facts about a company for Allegato A. Names are compared verbatim with
the denominations as printed in the annex. -/
structure SocietaAllegatoA where
  stato : Stato
  /-- the company's legal form, as denominated in the annex -/
  denominazione : String := ""
  /-- constituted under the law of `stato` (n), q), v), ee), gg)) -/
  costituitaSecondoOrdinamento : Bool := false
  /-- a) and e) «enti di diritto pubblico»; f) «stabilimenti ed imprese
  pubblici»; n) «imprese pubbliche»; t) «enti di diritto pubblico» -/
  entePubblico : Bool := false
  /-- h) «enti pubblici e privati» (an entity that is not a company) -/
  ente : Bool := false
  /-- a), e) operating «in regime di diritto privato» -/
  operaInDirittoPrivato : Bool := false
  /-- f) «a carattere industriale e commerciale»; h) «che esercitano attività
  industriali e commerciali» -/
  attivitaIndustrialeECommerciale : Bool := false
  /-- ee) «dedite ad attività commerciali» -/
  attivitaCommerciale : Bool := false
  /-- n) «società commerciali e società civili di forma commerciale» -/
  formaCommerciale : Bool := false
  /-- n) «le cooperative» -/
  cooperativa : Bool := false
  /-- g) «enti registrati sotto il regime degli Industrial and Provident
  Societies Acts» -/
  registratoIPSActs : Bool := false
  /-- g) «building societies» registered under the «Building Societies Acts» -/
  buildingSociety : Bool := false
  /-- t) «società conformemente alla normativa societaria» -/
  societaNormativaSocietaria : Bool := false
  /-- t) «ogni altro ente considerato una società conformemente alla
  normativa in materia di imposta sul reddito» -/
  societaAiFiniImpostaReddito : Bool := false
  /-- gg) «soggette all'imposta croata sugli utili» -/
  soggettaImpostaUtili : Bool := false
  deriving DecidableEq, Repr

def SocietaAllegatoA.denominazioneIn (s : SocietaAllegatoA) (l : List String) : Bool :=
  l.contains s.denominazione

/-- @fonte tu_versamenti all.A a
«Le società di diritto belga denominate «société anonyme/naamloze
vennootschap», «société en commandite par actions/commanditaire vennootschap
op aandelen», «société privée à responsabilité limitée/besloten vennootschap
met beperkte aansprakelijkheid», nonché gli enti di diritto pubblico che
operano in regime di diritto privato» (each French/Dutch pair is one form;
either name, or the pair as printed, matches).
@fonte tu_versamenti all.A b
«le società di diritto danese denominate «aktieselskab» e «anpartsselskab»».
@fonte tu_versamenti all.A c
«le società di diritto tedesco denominate «Aktiengesellschaft»,
«Kommanditgesellschaft auf Aktien», «Gesellschaft mit beschränk ter Haftung» e
«bergrechtliche Gewerkschaft»» (the space in «beschränk ter» is a typo of the
print; the name is encoded as «Gesellschaft mit beschränkter Haftung»).
@fonte tu_versamenti all.A d
«le società di diritto greco denominate «ανώνυμη εταιρεία»».
@fonte tu_versamenti all.A e
«le società di diritto spagnolo denominate «sociedad anònima», «sociedad
comanditaria por acciones», «sociedad de responsabilidad limitada», nonché gli
enti di diritto pubblico che operano in regime di diritto privato».
@fonte tu_versamenti all.A f
«le società di diritto francese denominate «societé anonyme», «societé en
commandite par actions», «societé à responsabilité limitée», nonché gli
stabilimenti ed imprese pubblici a carattere industriale e commerciale».
@fonte tu_versamenti all.A g
«le società di diritto irlandese denominate «public companies limited by
shares or by guarantee», «private companies limited by shares or by
guarantee» gli enti registrati sotto il regime degli «Industrial and
Provident Societies Acts» o le «building societies» registrate sotto il
regime dei «Building Societies Acts»».
@fonte tu_versamenti all.A h
«le società di diritto italiano denominate «società per azioni», «società in
accomandita per azioni», «società a responsabilità limitata», nonché gli enti
pubblici e privati che esercitano attività industriali e commerciali».
@fonte tu_versamenti all.A i
«le società di diritto lussemburghese denominate «société anonyme», «société
en commandite par actions» e «société à responsabilité limitée»».
@fonte tu_versamenti all.A l
«le società di diritto olandese denominate «naamloze vennootschap» e
«besloten vennootschap met beperkte aansprakelijkheid»».
@fonte tu_versamenti all.A m
«le società di diritto austriaco denominate: «Aktiengesellschaft» e
«Gesellschaft mit beschränkter Haftung»».
@fonte tu_versamenti all.A n
«le società commerciali e società civili di forma commerciale, le
cooperative e le imprese pubbliche costituite conformemente al diritto
portoghese».
@fonte tu_versamenti all.A o
«le società di diritto finlandese denominate: «osakeyhtiö/aktiebolag»,
«osuuskunta/andelslag», «säästöpankki/sparbank» e
«vakuutusyhtiö/försäkringsbolag»».
@fonte tu_versamenti all.A p
«le società di diritto svedese denominate «aktieboag» e
«försäkringsaktiebolag»».
@fonte tu_versamenti all.A q
«le società costituite conformemente al diritto del Regno Unito».
@fonte tu_versamenti all.A r
«le società di diritto ceco denominate «akciovà společnost», «společnost s
ručením omezeným», «veřejná obchodní společnost», «komanditní společnost»,
«družstvo»».
@fonte tu_versamenti all.A s
«le società di diritto estone denominate «täisühing», «usaldusühing»,
«osaühing», «aktsiaselts» «tulundusühistu»».
@fonte tu_versamenti all.A t
«le società di diritto cipriota denominate società conformemente alla
normativa societaria, gli enti di diritto pubblico nonché ogni altro ente
considerato una società conformemente alla normativa in materia di imposta
sul reddito».
@fonte tu_versamenti all.A u
«le società di diritto lettone denominate «akciju sabiedriba» «sabiedriba
ar ierobežotu atbildibu»».
@fonte tu_versamenti all.A v
«le società costituite conformemente al diritto della Lituania».
@fonte tu_versamenti all.A z
«le società di diritto ungherese denominate «közkereseti társaság», «betéti
társaság», «közös vállalat», «korlátolt felelösségü társaság»,
«részvenytársaság», «egyesülés», «közhasznú társaság», «szövetkezet»».
@fonte tu_versamenti all.A aa
«le società di diritto maltese denominate «Kumpaniji ta' Responsabilità
limitata» «Socjetajiet in akkomandita li l-kapitaltaghhom maqsum
fazzjonijiet»».
@fonte tu_versamenti all.A bb
«le società di diritto polacco denominate «spólka akcyjna», «spólka z
ograniczoną odpowiedzialnością»».
@fonte tu_versamenti all.A cc
«le società di diritto sloveno denominate «delnška družba», «komanditna
delniška družba», «komanditna družba», «družba z omejeno odgovornostjo»,
«družba z neomejeno odgovornostjo»».
@fonte tu_versamenti all.A dd
«le società di diritto slovacco denominate «akciová spoločnos»,
«spolocnost's ručením obmedzeným», «komanditná spoločnos», «verejná obchodná
spoločnos», «družstvo»».
@fonte tu_versamenti all.A ee
«le società di diritto bulgaro denominate «събирателно дружество»,
«командитно дружество», «дружество с ограничена отговорност», «акционерно
дружество», «командитно дружество с акции», «кооперации», «кооперативни
съюзи», «държавни предприятия» costituite in conformità della legislazione
bulgara e dedite ad attività commerciali».
@fonte tu_versamenti all.A ff
«le società di diritto rumeno denominate «societăți pe acțiuni», «societăți
în comandită pe acțiuni», «societăți cu răspundere limitată»».
@fonte tu_versamenti all.A gg
«le società di diritto croato denominate «dionicko drustvo», «drustvo s
ogranicenom odgovornoscu» e altre società costituite conformemente al
diritto croato e soggette all'imposta croata sugli utili».
Allegato A, «(art. 53, comma 4, lettera a)»: whether a company has one of
the forms listed. -/
def inAllegatoA (s : SocietaAllegatoA) : Bool :=
  match s.stato with
  | .belgio =>
      s.denominazioneIn ["société anonyme/naamloze vennootschap", "société anonyme", "naamloze vennootschap",
        "société en commandite par actions/commanditaire vennootschap op aandelen",
        "société en commandite par actions", "commanditaire vennootschap op aandelen",
        "société privée à responsabilité limitée/besloten vennootschap met beperkte aansprakelijkheid",
        "société privée à responsabilité limitée", "besloten vennootschap met beperkte aansprakelijkheid"] ||
      (s.entePubblico && s.operaInDirittoPrivato)
  | .danimarca => s.denominazioneIn ["aktieselskab", "anpartsselskab"]
  | .germania =>
      s.denominazioneIn ["Aktiengesellschaft", "Kommanditgesellschaft auf Aktien",
        "Gesellschaft mit beschränkter Haftung", "bergrechtliche Gewerkschaft"]
  | .grecia => s.denominazioneIn ["ανώνυμη εταιρεία"]
  | .spagna =>
      s.denominazioneIn ["sociedad anònima", "sociedad comanditaria por acciones",
        "sociedad de responsabilidad limitada"] ||
      (s.entePubblico && s.operaInDirittoPrivato)
  | .francia =>
      s.denominazioneIn ["societé anonyme", "societé en commandite par actions",
        "societé à responsabilité limitée"] ||
      (s.entePubblico && s.attivitaIndustrialeECommerciale)
  | .irlanda =>
      s.denominazioneIn ["public companies limited by shares or by guarantee",
        "private companies limited by shares or by guarantee"] ||
      s.registratoIPSActs || s.buildingSociety
  | .italia =>
      s.denominazioneIn ["società per azioni", "società in accomandita per azioni",
        "società a responsabilità limitata"] ||
      ((s.ente || s.entePubblico) && s.attivitaIndustrialeECommerciale)
  | .lussemburgo =>
      s.denominazioneIn ["société anonyme", "société en commandite par actions",
        "société à responsabilité limitée"]
  | .paesiBassi =>
      s.denominazioneIn ["naamloze vennootschap", "besloten vennootschap met beperkte aansprakelijkheid"]
  | .austria => s.denominazioneIn ["Aktiengesellschaft", "Gesellschaft mit beschränkter Haftung"]
  | .portogallo =>
      s.costituitaSecondoOrdinamento && (s.formaCommerciale || s.cooperativa || s.entePubblico)
  | .finlandia =>
      s.denominazioneIn ["osakeyhtiö/aktiebolag", "osakeyhtiö", "aktiebolag",
        "osuuskunta/andelslag", "osuuskunta", "andelslag",
        "säästöpankki/sparbank", "säästöpankki", "sparbank",
        "vakuutusyhtiö/försäkringsbolag", "vakuutusyhtiö", "försäkringsbolag"]
  | .svezia => s.denominazioneIn ["aktieboag", "försäkringsaktiebolag"]
  | .regnoUnito => s.costituitaSecondoOrdinamento
  | .cechia =>
      s.denominazioneIn ["akciovà společnost", "společnost s ručením omezeným",
        "veřejná obchodní společnost", "komanditní společnost", "družstvo"]
  | .estonia =>
      s.denominazioneIn ["täisühing", "usaldusühing", "osaühing", "aktsiaselts", "tulundusühistu"]
  | .cipro => s.societaNormativaSocietaria || s.entePubblico || s.societaAiFiniImpostaReddito
  | .lettonia => s.denominazioneIn ["akciju sabiedriba", "sabiedriba ar ierobežotu atbildibu"]
  | .lituania => s.costituitaSecondoOrdinamento
  | .ungheria =>
      s.denominazioneIn ["közkereseti társaság", "betéti társaság", "közös vállalat",
        "korlátolt felelösségü társaság", "részvenytársaság", "egyesülés",
        "közhasznú társaság", "szövetkezet"]
  | .malta =>
      s.denominazioneIn ["Kumpaniji ta' Responsabilità limitata",
        "Socjetajiet in akkomandita li l-kapitaltaghhom maqsum fazzjonijiet"]
  | .polonia => s.denominazioneIn ["spólka akcyjna", "spólka z ograniczoną odpowiedzialnością"]
  | .slovenia =>
      s.denominazioneIn ["delnška družba", "komanditna delniška družba", "komanditna družba",
        "družba z omejeno odgovornostjo", "družba z neomejeno odgovornostjo"]
  | .slovacchia =>
      s.denominazioneIn ["akciová spoločnos", "spolocnost's ručením obmedzeným",
        "komanditná spoločnos", "verejná obchodná spoločnos", "družstvo"]
  | .bulgaria =>
      s.denominazioneIn ["събирателно дружество", "командитно дружество",
        "дружество с ограничена отговорност", "акционерно дружество",
        "командитно дружество с акции", "кооперации", "кооперативни съюзи",
        "държавни предприятия"] &&
      s.costituitaSecondoOrdinamento && s.attivitaCommerciale
  | .romania =>
      s.denominazioneIn ["societăți pe acțiuni", "societăți în comandită pe acțiuni",
        "societăți cu răspundere limitată"]
  | .croazia =>
      s.denominazioneIn ["dionicko drustvo", "drustvo s ogranicenom odgovornoscu"] ||
      (s.costituitaSecondoOrdinamento && s.soggettaImpostaUtili)
  | .altro => false

/-- A tax: the State it is levied in and its name as printed. -/
structure Imposta where
  stato : Stato
  nome : String
  deriving DecidableEq, Repr

/-- @fonte tu_versamenti all.B 1
«impôt des sociétés/vennootschapsbelasting in Belgio»
@fonte tu_versamenti all.B 2
«selskabsskat in Danimarca»
@fonte tu_versamenti all.B 3
«Körperschaftsteuer in Germania»
@fonte tu_versamenti all.B 4
«φόρος εισοδήματος νομικών προσώπων in Grecia»
@fonte tu_versamenti all.B 5
«impuesto sobre sociedades in Spagna»
@fonte tu_versamenti all.B 6
«impôt sur les sociètés in Francia»
@fonte tu_versamenti all.B 7
«corporation tax in Irlanda»
@fonte tu_versamenti all.B 8
«imposta sul reddito delle società in Italia»
@fonte tu_versamenti all.B 9
«impôt sur le revenu des collectivités in Lussemburgo»
@fonte tu_versamenti all.B 10
«vennootschapsbelasting nei Paesi Bassi»
@fonte tu_versamenti all.B 11
«Körperschaftsteuer in Austria»
@fonte tu_versamenti all.B 12
«imposto sobre o rendimento da pessoas colectivas in Portogallo»
@fonte tu_versamenti all.B 13
«yhteisöjen tulovero/inkomstskatten för samfund in Finlandia»
@fonte tu_versamenti all.B 14
«statlig inkomstskatt in Svezia»
@fonte tu_versamenti all.B 15
«corporation tax nel Regno Unito»
@fonte tu_versamenti all.B 16
«Daň z príjmů právnických osob nella Repubblica ceca»
@fonte tu_versamenti all.B 17
«Tulumaks in Estonia»
@fonte tu_versamenti all.B 18
«φόρος εισοδήματος a Cipro»
@fonte tu_versamenti all.B 19
«Uznēmumu ienākuma nodoklis in Lettonia»
@fonte tu_versamenti all.B 20
«Pelno mokestis in Lituania»
@fonte tu_versamenti all.B 21
«Társasági adó in Ungheria»
@fonte tu_versamenti all.B 22
«Taxxa fuq l-income a Malta»
@fonte tu_versamenti all.B 23
«Podatek dochodowy od osób prawnych in Polonia»
@fonte tu_versamenti all.B 24
«Davek od dobička pravnih oseb in Slovenia»
@fonte tu_versamenti all.B 25
«Daň z prijmov právnických osôb in Slovacchia»
@fonte tu_versamenti all.B 26
«корпоративен данък in Bulgaria»
@fonte tu_versamenti all.B 27
«impozit pe profit, impozitul pe veniturile obtinute din Romania de
nerezidenti in Romania» (two taxes, two rows)
@fonte tu_versamenti all.B 28
«porez na dobit in Croazia»
Allegato B «(Art. 53, comma 4)»: (item number, tax). -/
def allegatoB : List (Nat × Imposta) := [
  (1, ⟨.belgio, "impôt des sociétés/vennootschapsbelasting"⟩),
  (2, ⟨.danimarca, "selskabsskat"⟩),
  (3, ⟨.germania, "Körperschaftsteuer"⟩),
  (4, ⟨.grecia, "φόρος εισοδήματος νομικών προσώπων"⟩),
  (5, ⟨.spagna, "impuesto sobre sociedades"⟩),
  (6, ⟨.francia, "impôt sur les sociètés"⟩),
  (7, ⟨.irlanda, "corporation tax"⟩),
  (8, ⟨.italia, "imposta sul reddito delle società"⟩),
  (9, ⟨.lussemburgo, "impôt sur le revenu des collectivités"⟩),
  (10, ⟨.paesiBassi, "vennootschapsbelasting"⟩),
  (11, ⟨.austria, "Körperschaftsteuer"⟩),
  (12, ⟨.portogallo, "imposto sobre o rendimento da pessoas colectivas"⟩),
  (13, ⟨.finlandia, "yhteisöjen tulovero/inkomstskatten för samfund"⟩),
  (14, ⟨.svezia, "statlig inkomstskatt"⟩),
  (15, ⟨.regnoUnito, "corporation tax"⟩),
  (16, ⟨.cechia, "Daň z príjmů právnických osob"⟩),
  (17, ⟨.estonia, "Tulumaks"⟩),
  (18, ⟨.cipro, "φόρος εισοδήματος"⟩),
  (19, ⟨.lettonia, "Uznēmumu ienākuma nodoklis"⟩),
  (20, ⟨.lituania, "Pelno mokestis"⟩),
  (21, ⟨.ungheria, "Társasági adó"⟩),
  (22, ⟨.malta, "Taxxa fuq l-income"⟩),
  (23, ⟨.polonia, "Podatek dochodowy od osób prawnych"⟩),
  (24, ⟨.slovenia, "Davek od dobička pravnih oseb"⟩),
  (25, ⟨.slovacchia, "Daň z prijmov právnických osôb"⟩),
  (26, ⟨.bulgaria, "корпоративен данък"⟩),
  (27, ⟨.romania, "impozit pe profit"⟩),
  (27, ⟨.romania, "impozitul pe veniturile obtinute din Romania de nerezidenti"⟩),
  (28, ⟨.croazia, "porez na dobit"⟩)]

def inAllegatoB (i : Imposta) : Bool := allegatoB.any (·.2 == i)

/-! ## Art. 53 computed from the annexes -/

/-- @fonte tu_versamenti 53 4
a) the beneficiary «rivest[ono] una delle forme previste dall'allegato A»
(`inAllegatoA`), is resident in a Member State and not treaty-resident
outside the EU, and is subject, «senza fruire di regimi di esonero, a una
delle imposte indicate nell'allegato B … ovvero a un'imposta identica o
sostanzialmente simile applicata in aggiunta o in sostituzione di dette
imposte» (`inAllegatoB`, or the similar-tax fact); b) the interest and
royalties are taxed under «una delle imposte elencate nell'allegato B» (no
similar-tax alternative here); c) beneficial ownership. Builds the
`Beneficiario53` of art. 53 from the annexes. -/
def beneficiario (s : SocietaAllegatoA) (residenteUE residenteExtraUEperConvenzione : Bool)
    (imposta : Imposta) (impostaIdenticaOSimile senzaEsonero : Bool)
    (impostaSuiPagamenti : Imposta) (beneficiarioEffettivo : Bool) : Beneficiario53 :=
  { formaAllegatoA := inAllegatoA s
    residenteUE, residenteExtraUEperConvenzione
    soggettoImpostaAllegatoB := (inAllegatoB imposta || impostaIdenticaOSimile) && senzaEsonero
    pagamentiTassatiAllegatoB := inAllegatoB impostaSuiPagamenti
    beneficiarioEffettivo }

/-- @fonte tu_versamenti 53 4
c) 2) a permanent establishment is beneficial owner if the claim, right or
information is effectively connected with it and the payments are income
«per i quali esse sono assoggettate nello Stato membro in cui sono situate a
una delle imposte elencate nell'allegato B o, in Belgio, all'«impôt des
non-residents/belasting der niet-verblijfhouders», in Spagna all'«impuesto
sobre la Renta de no Residentes» ovvero a un'imposta identica o
sostanzialmente simile …». The tax must be levied by the PE's State. -/
def soBeneficiariaEffettiva (statoSO : Stato) (collegataAllaSO : Bool) (imposta : Imposta)
    (impostaIdenticaOSimile : Bool) : Bool :=
  collegataAllaSO &&
    ((imposta.stato == statoSO &&
      (inAllegatoB imposta ||
       imposta == ⟨.belgio, "impôt des non-residents/belasting der niet-verblijfhouders"⟩ ||
       imposta == ⟨.spagna, "impuesto sobre la Renta de no Residentes"⟩)) ||
     impostaIdenticaOSimile)

/-- @fonte tu_versamenti 53 1
a) the payer is a company or entity that «rivest[e] una delle forme previste
dall'allegato A», is resident in Italy for tax purposes and is subject to
IRES without exemption; b) or an Italian permanent establishment, subject to
IRES without exemption, of a non-resident company meeting c. 4 a), the
payments being connected to the PE's business. -/
def pagatoreQualificato (pagatore : SocietaAllegatoA) (residenteItalia iresSenzaEsonero : Bool)
    (tramiteSOItaliana : Bool) (casaMadre : Beneficiario53) (pagamentiInerentiSO : Bool) : Bool :=
  if tramiteSOItaliana then
    casaMadre.formaAllegatoA && casaMadre.residenteUE && !casaMadre.residenteExtraUEperConvenzione &&
      casaMadre.soggettoImpostaAllegatoB && iresSenzaEsonero && pagamentiInerentiSO
  else
    inAllegatoA pagatore && residenteItalia && iresSenzaEsonero

/-! ## Content checks -/

/-- An Italian srl paying IRES qualifies as payer; a German GmbH resident in
Germany, paying the «Körperschaftsteuer» on its income and on the interest,
qualifies as beneficiary. -/
theorem srl_gmbh :
    pagatoreQualificato { stato := .italia, denominazione := "società a responsabilità limitata" }
      true true false (beneficiario { stato := .altro } false false ⟨.altro, ""⟩ false false ⟨.altro, ""⟩ false) false = true ∧
    requisitiBeneficiario
      (beneficiario { stato := .germania, denominazione := "Gesellschaft mit beschränkter Haftung" }
        true false ⟨.germania, "Körperschaftsteuer"⟩ false true ⟨.germania, "Körperschaftsteuer"⟩ true) = true := by
  decide

/-- Unlike TU redditi Allegato A tabella 1 l), Allegato A h) does not list the
Italian «società cooperative» by name: a cooperative qualifies as payer only
as an «ente … che esercita attività industriali e commerciali». -/
theorem cooperativa_italiana :
    inAllegatoA { stato := .italia, denominazione := "società cooperative" } = false ∧
    inAllegatoA { stato := .italia, denominazione := "società cooperative", ente := true,
                  attivitaIndustrialeECommerciale := true } = true := by decide

/-- A Bulgarian «акционерно дружество» is in Allegato A only if constituted
under Bulgarian law and carrying on commercial activity (ee)); a Czech
«veřejná obchodní společnost» is in r) (it is not in TU redditi tabella 1 d)). -/
theorem bulgara_ceca :
    inAllegatoA { stato := .bulgaria, denominazione := "акционерно дружество" } = false ∧
    inAllegatoA { stato := .bulgaria, denominazione := "акционерно дружество",
                  costituitaSecondoOrdinamento := true, attivitaCommerciale := true } = true ∧
    inAllegatoA { stato := .cechia, denominazione := "veřejná obchodní společnost" } = true := by decide

/-- Allegato B: 28 items, item 27 (Romania) naming two taxes; the Belgian
non-resident tax is not in Allegato B, but a Belgian PE taxed under it is a
beneficial owner by c. 4 c) 2). -/
theorem allegatoB_contenuto :
    allegatoB.length = 29 ∧ (allegatoB.map (·.1)).eraseDups = List.range' 1 28 ∧
    inAllegatoB ⟨.belgio, "impôt des non-residents/belasting der niet-verblijfhouders"⟩ = false ∧
    soBeneficiariaEffettiva .belgio true ⟨.belgio, "impôt des non-residents/belasting der niet-verblijfhouders"⟩ false = true ∧
    soBeneficiariaEffettiva .francia true ⟨.belgio, "impôt des non-residents/belasting der niet-verblijfhouders"⟩ false = false := by
  decide

end LeanLeggi.Codice.Versamenti.Allegati53
