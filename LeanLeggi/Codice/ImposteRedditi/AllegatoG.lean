import LeanLeggi.Codice.ImposteRedditi.Art101_104
/-!
# TU imposte sui redditi — Allegato G (art. 104 c. 14)
«Categorie di lavoratori meritevoli di maggiore tutela»: the new hires whose
cost is multiplied by the coefficients of art. 104 c. 14.

Item numbering: the seven paragraphs are unnumbered; `1`–`7` follow their
order in the text.
-/
namespace LeanLeggi.Codice.ImposteRedditi.Allegati
open LeanLeggi.Codice LeanLeggi.Codice.ImposteRedditi.ParteB

/-- The persons listed in paragraph 2 (each a category of its own). -/
inductive SoggettoParagrafo2
  /-- «persone con disabilita' ai sensi dell'articolo 1 della legge 12 marzo 1999, n. 68» -/
  | disabileL68
  /-- «le persone svantaggiate ai sensi dell'articolo 4 della legge 8 novembre 1991, n. 381» -/
  | svantaggiatoL381
  /-- «gli ex degenti di ospedali psichiatrici, anche giudiziari» -/
  | exDegentePsichiatrico
  /-- «i soggetti in trattamento psichiatrico» -/
  | trattamentoPsichiatrico
  /-- «i tossicodipendenti» -/
  | tossicodipendente
  /-- «gli alcolisti» -/
  | alcolista
  /-- «i minori in eta' lavorativa in situazioni di difficolta' familiare» -/
  | minoreDifficoltaFamiliare
  /-- «le persone detenute o internate negli istituti penitenziari» -/
  | detenutoOInternato
  /-- «i condannati e gli internati ammessi alle misure alternative alla
  detenzione e al lavoro all'esterno ai sensi dell'articolo 21 della legge 26
  luglio 1975, n. 354» -/
  | misureAlternativeOLavoroEsterno
  deriving DecidableEq, Repr

/-- Facts about a new hire relevant to Allegato G. Qualifications defined by
other acts (Reg. UE 651/2014, L. 68/1999, decrees) are inputs. -/
structure NuovoAssunto where
  /-- 1) «molto svantaggiato» under art. 2 n. 99) Reg. (UE) 651/2014 -/
  moltoSvantaggiatoReg651 : Bool := false
  /-- 2) one of the persons of paragraph 2, if any -/
  paragrafo2 : Option SoggettoParagrafo2 := none
  /-- 3) a woman -/
  donna : Bool := false
  figliMinoriDiciottoAnni : Nat := 0
  /-- months without regularly paid employment -/
  mesiSenzaImpiegoRetribuito : Nat := 0
  /-- resident in regions eligible for EU structural funds, or in the areas of
  art. 2 n. 4) f) Reg. 651/2014 identified yearly by the Labour Minister's
  decree -/
  residenteAreaAmmissibile : Bool := false
  /-- 4) woman victim of violence in a protection path certified by an
  anti-violence centre (art. 5-bis DL 93/2013) -/
  percorsoProtezioneCertificato : Bool := false
  /-- … from which «la deformazione o lo sfregio permanente del viso»
  resulted, ascertained by the medical boards -/
  sfregioPermanenteVisoAccertato : Bool := false
  /-- 5) young person admitted to the incentives of art. 27 c. 1 DL 48/2023 -/
  giovaneIncentiviArt27DL48 : Bool := false
  /-- 6) workplace in a region whose 2018 GDP per head was below 75 % of the
  EU27 average, or between 75 % and 90 % -/
  sedeRegionePilBasso : Bool := false
  /-- … and whose employment rate is below the national average -/
  sedeRegioneOccupazioneSottoMedia : Bool := false
  /-- 7) former beneficiary of the reddito di cittadinanza (DL 4/2019 artt.
  1–13) -/
  exBeneficiarioRdC : Bool := false
  /-- … who lost it under art. 1 cc. 313 and 318 L. 197/2022 -/
  decadutoL197c313c318 : Bool := false
  /-- … and does not meet the requirements of the Assegno di inclusione (art.
  1 ff. DL 48/2023) -/
  requisitiAssegnoInclusione : Bool := false
  deriving DecidableEq, Repr

/-- The seven categories of Allegato G. -/
inductive CategoriaG
  | c1_moltoSvantaggiati
  | c2_disabiliESvantaggiati (s : SoggettoParagrafo2)
  | c3_donne
  | c4_donneVittimeViolenza
  | c5_giovani
  | c6_sedeRegioniSvantaggiate
  | c7_exRdC
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi all.G 1
«lavoratori molto svantaggiati ai sensi dell'articolo 2, numero 99), del
regolamento (UE) n. 651/2014».
@fonte tu_imposte_redditi all.G 2
«persone con disabilita' ai sensi dell'articolo 1 della legge 12 marzo 1999,
n. 68, le persone svantaggiate ai sensi dell'articolo 4 della legge 8
novembre 1991, n. 381, gli ex degenti di ospedali psichiatrici, … i
condannati e gli internati ammessi alle misure alternative alla detenzione e
al lavoro all'esterno».
@fonte tu_imposte_redditi all.G 3
«donne di qualsiasi eta' con almeno due figli di eta' minore di diciotto anni
o prive di un impiego regolarmente retribuito da almeno sei mesi residenti in
regioni ammissibili ai finanziamenti nell'ambito dei fondi strutturali …»
(the residence condition is read as applying to both alternatives).
@fonte tu_imposte_redditi all.G 4
«donne vittime di violenza, inserite nei percorsi di protezione debitamente
certificati dai centri antiviolenza …, da cui sia derivata la deformazione o
lo sfregio permanente del viso accertato dalle competenti commissioni».
@fonte tu_imposte_redditi all.G 5
«giovani ammessi agli incentivi all'occupazione giovanile di cui
all'articolo 27, comma 1, del decreto-legge 4 maggio 2023, n. 48».
@fonte tu_imposte_redditi all.G 6
«lavoratori con sede di lavoro situata in regioni che nel 2018 presentavano
un prodotto interno lordo pro capite inferiore al 75 per cento della media
EU27 o comunque compreso tra il 75 per cento e il 90 per cento, e un tasso di
occupazione inferiore alla media nazionale».
@fonte tu_imposte_redditi all.G 7
«gia' beneficiari del reddito di cittadinanza … che siano decaduti dal
beneficio per effetto dell'articolo 1, commi 313 e 318, della legge 29
dicembre 2022, n. 197 e che non integrino i requisiti per l'accesso
all'Assegno di inclusione».
Whether a new hire falls in a given category. -/
def rientraCategoria (n : NuovoAssunto) : CategoriaG → Bool
  | .c1_moltoSvantaggiati => n.moltoSvantaggiatoReg651
  | .c2_disabiliESvantaggiati s => n.paragrafo2 == some s
  | .c3_donne =>
      n.donna && (n.figliMinoriDiciottoAnni ≥ 2 || n.mesiSenzaImpiegoRetribuito ≥ 6) &&
        n.residenteAreaAmmissibile
  | .c4_donneVittimeViolenza => n.donna && n.percorsoProtezioneCertificato && n.sfregioPermanenteVisoAccertato
  | .c5_giovani => n.giovaneIncentiviArt27DL48
  | .c6_sedeRegioniSvantaggiate => n.sedeRegionePilBasso && n.sedeRegioneOccupazioneSottoMedia
  | .c7_exRdC => n.exBeneficiarioRdC && n.decadutoL197c313c318 && !n.requisitiAssegnoInclusione

/-- The categories a hire falls in (in the order of the annex). -/
def categorieDi (n : NuovoAssunto) : List CategoriaG :=
  (([CategoriaG.c1_moltoSvantaggiati] ++ (n.paragrafo2.toList.map CategoriaG.c2_disabiliESvantaggiati) ++
    [CategoriaG.c3_donne, .c4_donneVittimeViolenza, .c5_giovani, .c6_sedeRegioniSvantaggiate, .c7_exRdC]) : List CategoriaG).filter
    (rientraCategoria n)

/-- «rientra in una delle categorie di lavoratori meritevoli di maggiore
tutela di cui all'Allegato G». -/
def categoriaAllegatoG (n : NuovoAssunto) : Bool := !(categorieDi n).isEmpty

/-- @fonte tu_imposte_redditi 104 14
«il costo … riferibile a ciascun nuovo assunto … e' moltiplicato per
coefficienti di maggiorazione laddove il nuovo assunto rientra in una delle
categorie di lavoratori meritevoli di maggiore tutela di cui all'Allegato G».
Art. 104 c. 14 with the Allegato G test applied to the hire; the
coefficient of the hire's (first) category comes from the decree of c. 15.
@parziale the coefficients per category are set by the decree of c. 15: input `coeff` -/
def costoPonderatoAllegatoG (costo : Euro) (n : NuovoAssunto) (coeff : CategoriaG → Quota) : Euro :=
  match categorieDi n with
  | [] => A104.costoPonderato costo false (1, 1)
  | c :: _ => A104.costoPonderato costo true (coeff c)

/-- A woman with two children under 18 resident in an eligible region is in
category 3; without the residence condition she is in no category. -/
theorem donna_due_figli :
    categoriaAllegatoG { donna := true, figliMinoriDiciottoAnni := 2, residenteAreaAmmissibile := true } = true ∧
    categoriaAllegatoG { donna := true, figliMinoriDiciottoAnni := 2 } = false := by decide

/-- A former RdC beneficiary who meets the Assegno di inclusione requirements
is not in category 7. -/
theorem exRdC_con_assegno :
    categoriaAllegatoG { exBeneficiarioRdC := true, decadutoL197c313c318 := true,
                         requisitiAssegnoInclusione := true } = false := by decide

/-- With a decree coefficient of 1,2 for disabled workers, a 30.000 euro hire
counts 36.000 euro. -/
theorem disabile_maggiorato :
    costoPonderatoAllegatoG 3000000 { paragrafo2 := some .disabileL68 }
      (fun _ => (12, 10)) = 3600000 := by decide

end LeanLeggi.Codice.ImposteRedditi.Allegati
