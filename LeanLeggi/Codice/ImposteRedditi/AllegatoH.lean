import LeanLeggi.Codice.ImposteRedditi.Art216_231
/-!
# TU imposte sui redditi — Allegato H (art. 221 c. 1)
«Comuni italiani il cui territorio si trova, totalmente o parzialmente, nella
zona di 20 km dal confine con la Svizzera elencati nell'Allegato B alla
procedura amichevole del 22 dicembre 2023 …, ma non precedentemente inclusi
negli elenchi dei cantoni dei Grigioni, del Ticino e del Vallese al fine
dell'applicazione del previgente Accordo … del 3 ottobre 1974.»

Item numbering: each municipality is an item `<Provincia>.<Comune>` (spaces
as `_`), in the order of the text.
-/
namespace LeanLeggi.Codice.ImposteRedditi.Allegati
open LeanLeggi.Codice

/-- Regions named in Allegati H and I (any other region is `altra`). -/
inductive Regione | lombardia | piemonte | trentinoAltoAdige | valleDAosta | altra
  deriving DecidableEq, Repr

/-- An Italian municipality: region, province (as named in the annex, e.g.
«Monza e della Brianza», «Aosta») and name, spelled as in the annex. -/
structure Comune where
  regione : Regione
  provincia : String
  nome : String
  deriving DecidableEq, Repr

/-- @fonte tu_imposte_redditi all.H Bergamo.Schilpario
@fonte tu_imposte_redditi all.H Bergamo.Valbondione
@fonte tu_imposte_redditi all.H Bergamo.Vilminore_di_Scalve
@fonte tu_imposte_redditi all.H Brescia.Ponte_di_Legno
@fonte tu_imposte_redditi all.H Lecco.Bulciago
@fonte tu_imposte_redditi all.H Lecco.Molteno
@fonte tu_imposte_redditi all.H Monza_e_della_Brianza.Barlassina
@fonte tu_imposte_redditi all.H Monza_e_della_Brianza.Briosco
@fonte tu_imposte_redditi all.H Monza_e_della_Brianza.Cogliate
@fonte tu_imposte_redditi all.H Monza_e_della_Brianza.Giussano
@fonte tu_imposte_redditi all.H Monza_e_della_Brianza.Lazzate
@fonte tu_imposte_redditi all.H Monza_e_della_Brianza.Lentate_sul_Seveso
@fonte tu_imposte_redditi all.H Monza_e_della_Brianza.Meda
@fonte tu_imposte_redditi all.H Monza_e_della_Brianza.Misinto
@fonte tu_imposte_redditi all.H Monza_e_della_Brianza.Veduggio_con_Colzano
@fonte tu_imposte_redditi all.H Sondrio.Andalo_Valtellino
@fonte tu_imposte_redditi all.H Sondrio.Bema
@fonte tu_imposte_redditi all.H Varese.Brebbia
@fonte tu_imposte_redditi all.H Varese.Gerenzano
@fonte tu_imposte_redditi all.H Varese.Saronno
@fonte tu_imposte_redditi all.H Varese.Vergiate
@fonte tu_imposte_redditi all.H Verbano-Cusio-Ossola.Stresa
@fonte tu_imposte_redditi all.H Vercelli.Alagna_Valsesia
@fonte tu_imposte_redditi all.H Vercelli.Alto_Sermenza
@fonte tu_imposte_redditi all.H Vercelli.Boccioleto
@fonte tu_imposte_redditi all.H Vercelli.Campertogno
@fonte tu_imposte_redditi all.H Vercelli.Carcoforo
@fonte tu_imposte_redditi all.H Vercelli.Cervatto
@fonte tu_imposte_redditi all.H Vercelli.Cravagliana
@fonte tu_imposte_redditi all.H Vercelli.Fobello
@fonte tu_imposte_redditi all.H Vercelli.Mollia
@fonte tu_imposte_redditi all.H Vercelli.Piode
@fonte tu_imposte_redditi all.H Vercelli.Rassa
@fonte tu_imposte_redditi all.H Vercelli.Rimella
@fonte tu_imposte_redditi all.H Vercelli.Rossa
@fonte tu_imposte_redditi all.H Bolzano.Martello
@fonte tu_imposte_redditi all.H Trento.Peio
@fonte tu_imposte_redditi all.H Trento.Rabbi
@fonte tu_imposte_redditi all.H Aosta.Antey-Saint-Andre'
@fonte tu_imposte_redditi all.H Aosta.Arvier
@fonte tu_imposte_redditi all.H Aosta.Avise
@fonte tu_imposte_redditi all.H Aosta.Aymavilles
@fonte tu_imposte_redditi all.H Aosta.Brissogne
@fonte tu_imposte_redditi all.H Aosta.Brusson
@fonte tu_imposte_redditi all.H Aosta.Chambave
@fonte tu_imposte_redditi all.H Aosta.Chamois
@fonte tu_imposte_redditi all.H Aosta.Charvensod
@fonte tu_imposte_redditi all.H Aosta.Châtillon
@fonte tu_imposte_redditi all.H Aosta.Emarese
@fonte tu_imposte_redditi all.H Aosta.Fenis
@fonte tu_imposte_redditi all.H Aosta.Gaby
@fonte tu_imposte_redditi all.H Aosta.Gressan
@fonte tu_imposte_redditi all.H Aosta.Introd
@fonte tu_imposte_redditi all.H Aosta.Jovençan
@fonte tu_imposte_redditi all.H Aosta.La_Magdeleine
@fonte tu_imposte_redditi all.H Aosta.La_Salle
@fonte tu_imposte_redditi all.H Aosta.La_Thuile
@fonte tu_imposte_redditi all.H Aosta.Morgex
@fonte tu_imposte_redditi all.H Aosta.Nus
@fonte tu_imposte_redditi all.H Aosta.Pollein
@fonte tu_imposte_redditi all.H Aosta.Pre-Saint-Didier
@fonte tu_imposte_redditi all.H Aosta.Quart
@fonte tu_imposte_redditi all.H Aosta.Saint-Christophe
@fonte tu_imposte_redditi all.H Aosta.Saint-Denis
@fonte tu_imposte_redditi all.H Aosta.Saint-Marcel
@fonte tu_imposte_redditi all.H Aosta.Saint-Nicolas
@fonte tu_imposte_redditi all.H Aosta.Saint-Pierre
@fonte tu_imposte_redditi all.H Aosta.Saint-Vincent
@fonte tu_imposte_redditi all.H Aosta.Sarre
@fonte tu_imposte_redditi all.H Aosta.Torgnon
@fonte tu_imposte_redditi all.H Aosta.Verrayes
@fonte tu_imposte_redditi all.H Aosta.Villeneuve
The list of Allegato H, by region and province: «REGIONE LOMBARDIA Provincia
di Bergamo: Schilpario, Valbondione, Vilminore di Scalve; … REGIONE VALLE
D'AOSTA Provincia d'Aosta: Antey-Saint-Andre', … Villeneuve.» -/
def allegatoH : List Comune :=
  [⟨.lombardia, "Bergamo", "Schilpario"⟩,
   ⟨.lombardia, "Bergamo", "Valbondione"⟩,
   ⟨.lombardia, "Bergamo", "Vilminore di Scalve"⟩,
   ⟨.lombardia, "Brescia", "Ponte di Legno"⟩,
   ⟨.lombardia, "Lecco", "Bulciago"⟩,
   ⟨.lombardia, "Lecco", "Molteno"⟩,
   ⟨.lombardia, "Monza e della Brianza", "Barlassina"⟩,
   ⟨.lombardia, "Monza e della Brianza", "Briosco"⟩,
   ⟨.lombardia, "Monza e della Brianza", "Cogliate"⟩,
   ⟨.lombardia, "Monza e della Brianza", "Giussano"⟩,
   ⟨.lombardia, "Monza e della Brianza", "Lazzate"⟩,
   ⟨.lombardia, "Monza e della Brianza", "Lentate sul Seveso"⟩,
   ⟨.lombardia, "Monza e della Brianza", "Meda"⟩,
   ⟨.lombardia, "Monza e della Brianza", "Misinto"⟩,
   ⟨.lombardia, "Monza e della Brianza", "Veduggio con Colzano"⟩,
   ⟨.lombardia, "Sondrio", "Andalo Valtellino"⟩,
   ⟨.lombardia, "Sondrio", "Bema"⟩,
   ⟨.lombardia, "Varese", "Brebbia"⟩,
   ⟨.lombardia, "Varese", "Gerenzano"⟩,
   ⟨.lombardia, "Varese", "Saronno"⟩,
   ⟨.lombardia, "Varese", "Vergiate"⟩,
   ⟨.piemonte, "Verbano-Cusio-Ossola", "Stresa"⟩,
   ⟨.piemonte, "Vercelli", "Alagna Valsesia"⟩,
   ⟨.piemonte, "Vercelli", "Alto Sermenza"⟩,
   ⟨.piemonte, "Vercelli", "Boccioleto"⟩,
   ⟨.piemonte, "Vercelli", "Campertogno"⟩,
   ⟨.piemonte, "Vercelli", "Carcoforo"⟩,
   ⟨.piemonte, "Vercelli", "Cervatto"⟩,
   ⟨.piemonte, "Vercelli", "Cravagliana"⟩,
   ⟨.piemonte, "Vercelli", "Fobello"⟩,
   ⟨.piemonte, "Vercelli", "Mollia"⟩,
   ⟨.piemonte, "Vercelli", "Piode"⟩,
   ⟨.piemonte, "Vercelli", "Rassa"⟩,
   ⟨.piemonte, "Vercelli", "Rimella"⟩,
   ⟨.piemonte, "Vercelli", "Rossa"⟩,
   ⟨.trentinoAltoAdige, "Bolzano", "Martello"⟩,
   ⟨.trentinoAltoAdige, "Trento", "Peio"⟩,
   ⟨.trentinoAltoAdige, "Trento", "Rabbi"⟩,
   ⟨.valleDAosta, "Aosta", "Antey-Saint-Andre'"⟩,
   ⟨.valleDAosta, "Aosta", "Arvier"⟩,
   ⟨.valleDAosta, "Aosta", "Avise"⟩,
   ⟨.valleDAosta, "Aosta", "Aymavilles"⟩,
   ⟨.valleDAosta, "Aosta", "Brissogne"⟩,
   ⟨.valleDAosta, "Aosta", "Brusson"⟩,
   ⟨.valleDAosta, "Aosta", "Chambave"⟩,
   ⟨.valleDAosta, "Aosta", "Chamois"⟩,
   ⟨.valleDAosta, "Aosta", "Charvensod"⟩,
   ⟨.valleDAosta, "Aosta", "Châtillon"⟩,
   ⟨.valleDAosta, "Aosta", "Emarese"⟩,
   ⟨.valleDAosta, "Aosta", "Fenis"⟩,
   ⟨.valleDAosta, "Aosta", "Gaby"⟩,
   ⟨.valleDAosta, "Aosta", "Gressan"⟩,
   ⟨.valleDAosta, "Aosta", "Introd"⟩,
   ⟨.valleDAosta, "Aosta", "Jovençan"⟩,
   ⟨.valleDAosta, "Aosta", "La Magdeleine"⟩,
   ⟨.valleDAosta, "Aosta", "La Salle"⟩,
   ⟨.valleDAosta, "Aosta", "La Thuile"⟩,
   ⟨.valleDAosta, "Aosta", "Morgex"⟩,
   ⟨.valleDAosta, "Aosta", "Nus"⟩,
   ⟨.valleDAosta, "Aosta", "Pollein"⟩,
   ⟨.valleDAosta, "Aosta", "Pre-Saint-Didier"⟩,
   ⟨.valleDAosta, "Aosta", "Quart"⟩,
   ⟨.valleDAosta, "Aosta", "Saint-Christophe"⟩,
   ⟨.valleDAosta, "Aosta", "Saint-Denis"⟩,
   ⟨.valleDAosta, "Aosta", "Saint-Marcel"⟩,
   ⟨.valleDAosta, "Aosta", "Saint-Nicolas"⟩,
   ⟨.valleDAosta, "Aosta", "Saint-Pierre"⟩,
   ⟨.valleDAosta, "Aosta", "Saint-Vincent"⟩,
   ⟨.valleDAosta, "Aosta", "Sarre"⟩,
   ⟨.valleDAosta, "Aosta", "Torgnon"⟩,
   ⟨.valleDAosta, "Aosta", "Verrayes"⟩,
   ⟨.valleDAosta, "Aosta", "Villeneuve"⟩]

/-- Membership in Allegato H (exact match of region, province and name). -/
def inAllegatoH (c : Comune) : Bool := allegatoH.contains c

theorem allegatoH_72_comuni : allegatoH.length = 72 := by decide

theorem saronno_in_H : inAllegatoH ⟨.lombardia, "Varese", "Saronno"⟩ = true := by decide

/-- Como is not in Allegato H (its municipalities were in the 1974 lists). -/
theorem como_non_in_H : inAllegatoH ⟨.lombardia, "Como", "Como"⟩ = false := by decide

end LeanLeggi.Codice.ImposteRedditi.Allegati
