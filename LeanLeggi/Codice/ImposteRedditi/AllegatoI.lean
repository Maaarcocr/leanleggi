import LeanLeggi.Codice.ImposteRedditi.AllegatoH
/-!
# TU imposte sui redditi — Allegato I (art. 221 c. 5)
«Comuni italiani delle province di Brescia e di Sondrio il cui territorio si
trova, totalmente o parzialmente, nella zona di 20 km dal confine con la
Svizzera elencati nell'Allegato B alla procedura amichevole del 22 dicembre
2023 …»

Item numbering: each municipality is an item `<Provincia>.<Comune>` (spaces
as `_`), in the order of the text. The art. 221 wiring for both Allegati H
and I is at the end of this file.
-/
namespace LeanLeggi.Codice.ImposteRedditi.Allegati
open LeanLeggi.Codice LeanLeggi.Codice.ImposteRedditi.ParteC

/-- @fonte tu_imposte_redditi all.I Brescia.Berzo_Demo
@fonte tu_imposte_redditi all.I Brescia.Corteno_Golgi
@fonte tu_imposte_redditi all.I Brescia.Edolo
@fonte tu_imposte_redditi all.I Brescia.Incudine
@fonte tu_imposte_redditi all.I Brescia.Malonno
@fonte tu_imposte_redditi all.I Brescia.Monno
@fonte tu_imposte_redditi all.I Brescia.Paisco_Loveno
@fonte tu_imposte_redditi all.I Brescia.Ponte_di_Legno
@fonte tu_imposte_redditi all.I Brescia.Sonico
@fonte tu_imposte_redditi all.I Brescia.Vezza_d'Oglio
@fonte tu_imposte_redditi all.I Brescia.Vione
@fonte tu_imposte_redditi all.I Sondrio.Albaredo_per_San_Marco
@fonte tu_imposte_redditi all.I Sondrio.Albosaggia
@fonte tu_imposte_redditi all.I Sondrio.Andalo_Valtellino
@fonte tu_imposte_redditi all.I Sondrio.Aprica
@fonte tu_imposte_redditi all.I Sondrio.Ardenno
@fonte tu_imposte_redditi all.I Sondrio.Bema
@fonte tu_imposte_redditi all.I Sondrio.Berbenno_di_Valtellina
@fonte tu_imposte_redditi all.I Sondrio.Bianzone
@fonte tu_imposte_redditi all.I Sondrio.Bormio
@fonte tu_imposte_redditi all.I Sondrio.Buglio_in_Monte
@fonte tu_imposte_redditi all.I Sondrio.Caiolo
@fonte tu_imposte_redditi all.I Sondrio.Campodolcino
@fonte tu_imposte_redditi all.I Sondrio.Caspoggio
@fonte tu_imposte_redditi all.I Sondrio.Castello_dell'Acqua
@fonte tu_imposte_redditi all.I Sondrio.Castione_Andevenno
@fonte tu_imposte_redditi all.I Sondrio.Cedrasco
@fonte tu_imposte_redditi all.I Sondrio.Cercino
@fonte tu_imposte_redditi all.I Sondrio.Chiavenna
@fonte tu_imposte_redditi all.I Sondrio.Chiesa_in_Valmalenco
@fonte tu_imposte_redditi all.I Sondrio.Chiuro
@fonte tu_imposte_redditi all.I Sondrio.Cino
@fonte tu_imposte_redditi all.I Sondrio.Civo
@fonte tu_imposte_redditi all.I Sondrio.Colorina
@fonte tu_imposte_redditi all.I Sondrio.Cosio_Valtellino
@fonte tu_imposte_redditi all.I Sondrio.Dazio
@fonte tu_imposte_redditi all.I Sondrio.Delebio
@fonte tu_imposte_redditi all.I Sondrio.Dubino
@fonte tu_imposte_redditi all.I Sondrio.Faedo_Valtellino
@fonte tu_imposte_redditi all.I Sondrio.Forcola
@fonte tu_imposte_redditi all.I Sondrio.Fusine
@fonte tu_imposte_redditi all.I Sondrio.Gordona
@fonte tu_imposte_redditi all.I Sondrio.Grosio
@fonte tu_imposte_redditi all.I Sondrio.Grosotto
@fonte tu_imposte_redditi all.I Sondrio.Lanzada
@fonte tu_imposte_redditi all.I Sondrio.Livigno
@fonte tu_imposte_redditi all.I Sondrio.Lovero
@fonte tu_imposte_redditi all.I Sondrio.Madesimo
@fonte tu_imposte_redditi all.I Sondrio.Mantello
@fonte tu_imposte_redditi all.I Sondrio.Mazzo_di_Valtellina
@fonte tu_imposte_redditi all.I Sondrio.Mello
@fonte tu_imposte_redditi all.I Sondrio.Mese
@fonte tu_imposte_redditi all.I Sondrio.Montagna_in_Valtellina
@fonte tu_imposte_redditi all.I Sondrio.Morbegno
@fonte tu_imposte_redditi all.I Sondrio.Novate_Mezzola
@fonte tu_imposte_redditi all.I Sondrio.Piantedo
@fonte tu_imposte_redditi all.I Sondrio.Piateda
@fonte tu_imposte_redditi all.I Sondrio.Piuro
@fonte tu_imposte_redditi all.I Sondrio.Poggiridenti
@fonte tu_imposte_redditi all.I Sondrio.Ponte_in_Valtellina
@fonte tu_imposte_redditi all.I Sondrio.Postalesio
@fonte tu_imposte_redditi all.I Sondrio.Prata_Camportaccio
@fonte tu_imposte_redditi all.I Sondrio.Rogolo
@fonte tu_imposte_redditi all.I Sondrio.Samolaco
@fonte tu_imposte_redditi all.I Sondrio.San_Giacomo_Filippo
@fonte tu_imposte_redditi all.I Sondrio.Sernio
@fonte tu_imposte_redditi all.I Sondrio.Sondalo
@fonte tu_imposte_redditi all.I Sondrio.Sondrio
@fonte tu_imposte_redditi all.I Sondrio.Spriana
@fonte tu_imposte_redditi all.I Sondrio.Talamona
@fonte tu_imposte_redditi all.I Sondrio.Tartano
@fonte tu_imposte_redditi all.I Sondrio.Teglio
@fonte tu_imposte_redditi all.I Sondrio.Tirano
@fonte tu_imposte_redditi all.I Sondrio.Torre_di_Santa_Maria
@fonte tu_imposte_redditi all.I Sondrio.Tovo_di_Sant'Agata
@fonte tu_imposte_redditi all.I Sondrio.Traona
@fonte tu_imposte_redditi all.I Sondrio.Tresivio
@fonte tu_imposte_redditi all.I Sondrio.Val_Masino
@fonte tu_imposte_redditi all.I Sondrio.Valdidentro
@fonte tu_imposte_redditi all.I Sondrio.Valdisotto
@fonte tu_imposte_redditi all.I Sondrio.Valfurva
@fonte tu_imposte_redditi all.I Sondrio.Verceia
@fonte tu_imposte_redditi all.I Sondrio.Vervio
@fonte tu_imposte_redditi all.I Sondrio.Villa_di_Chiavenna
@fonte tu_imposte_redditi all.I Sondrio.Villa_di_Tirano
The list of Allegato I: «Provincia di Brescia: Berzo Demo … Vione Provincia
di Sondrio: Albaredo per San Marco … Villa di Tirano». -/
def allegatoI : List Comune :=
  [⟨.lombardia, "Brescia", "Berzo Demo"⟩,
   ⟨.lombardia, "Brescia", "Corteno Golgi"⟩,
   ⟨.lombardia, "Brescia", "Edolo"⟩,
   ⟨.lombardia, "Brescia", "Incudine"⟩,
   ⟨.lombardia, "Brescia", "Malonno"⟩,
   ⟨.lombardia, "Brescia", "Monno"⟩,
   ⟨.lombardia, "Brescia", "Paisco Loveno"⟩,
   ⟨.lombardia, "Brescia", "Ponte di Legno"⟩,
   ⟨.lombardia, "Brescia", "Sonico"⟩,
   ⟨.lombardia, "Brescia", "Vezza d'Oglio"⟩,
   ⟨.lombardia, "Brescia", "Vione"⟩,
   ⟨.lombardia, "Sondrio", "Albaredo per San Marco"⟩,
   ⟨.lombardia, "Sondrio", "Albosaggia"⟩,
   ⟨.lombardia, "Sondrio", "Andalo Valtellino"⟩,
   ⟨.lombardia, "Sondrio", "Aprica"⟩,
   ⟨.lombardia, "Sondrio", "Ardenno"⟩,
   ⟨.lombardia, "Sondrio", "Bema"⟩,
   ⟨.lombardia, "Sondrio", "Berbenno di Valtellina"⟩,
   ⟨.lombardia, "Sondrio", "Bianzone"⟩,
   ⟨.lombardia, "Sondrio", "Bormio"⟩,
   ⟨.lombardia, "Sondrio", "Buglio in Monte"⟩,
   ⟨.lombardia, "Sondrio", "Caiolo"⟩,
   ⟨.lombardia, "Sondrio", "Campodolcino"⟩,
   ⟨.lombardia, "Sondrio", "Caspoggio"⟩,
   ⟨.lombardia, "Sondrio", "Castello dell'Acqua"⟩,
   ⟨.lombardia, "Sondrio", "Castione Andevenno"⟩,
   ⟨.lombardia, "Sondrio", "Cedrasco"⟩,
   ⟨.lombardia, "Sondrio", "Cercino"⟩,
   ⟨.lombardia, "Sondrio", "Chiavenna"⟩,
   ⟨.lombardia, "Sondrio", "Chiesa in Valmalenco"⟩,
   ⟨.lombardia, "Sondrio", "Chiuro"⟩,
   ⟨.lombardia, "Sondrio", "Cino"⟩,
   ⟨.lombardia, "Sondrio", "Civo"⟩,
   ⟨.lombardia, "Sondrio", "Colorina"⟩,
   ⟨.lombardia, "Sondrio", "Cosio Valtellino"⟩,
   ⟨.lombardia, "Sondrio", "Dazio"⟩,
   ⟨.lombardia, "Sondrio", "Delebio"⟩,
   ⟨.lombardia, "Sondrio", "Dubino"⟩,
   ⟨.lombardia, "Sondrio", "Faedo Valtellino"⟩,
   ⟨.lombardia, "Sondrio", "Forcola"⟩,
   ⟨.lombardia, "Sondrio", "Fusine"⟩,
   ⟨.lombardia, "Sondrio", "Gordona"⟩,
   ⟨.lombardia, "Sondrio", "Grosio"⟩,
   ⟨.lombardia, "Sondrio", "Grosotto"⟩,
   ⟨.lombardia, "Sondrio", "Lanzada"⟩,
   ⟨.lombardia, "Sondrio", "Livigno"⟩,
   ⟨.lombardia, "Sondrio", "Lovero"⟩,
   ⟨.lombardia, "Sondrio", "Madesimo"⟩,
   ⟨.lombardia, "Sondrio", "Mantello"⟩,
   ⟨.lombardia, "Sondrio", "Mazzo di Valtellina"⟩,
   ⟨.lombardia, "Sondrio", "Mello"⟩,
   ⟨.lombardia, "Sondrio", "Mese"⟩,
   ⟨.lombardia, "Sondrio", "Montagna in Valtellina"⟩,
   ⟨.lombardia, "Sondrio", "Morbegno"⟩,
   ⟨.lombardia, "Sondrio", "Novate Mezzola"⟩,
   ⟨.lombardia, "Sondrio", "Piantedo"⟩,
   ⟨.lombardia, "Sondrio", "Piateda"⟩,
   ⟨.lombardia, "Sondrio", "Piuro"⟩,
   ⟨.lombardia, "Sondrio", "Poggiridenti"⟩,
   ⟨.lombardia, "Sondrio", "Ponte in Valtellina"⟩,
   ⟨.lombardia, "Sondrio", "Postalesio"⟩,
   ⟨.lombardia, "Sondrio", "Prata Camportaccio"⟩,
   ⟨.lombardia, "Sondrio", "Rogolo"⟩,
   ⟨.lombardia, "Sondrio", "Samolaco"⟩,
   ⟨.lombardia, "Sondrio", "San Giacomo Filippo"⟩,
   ⟨.lombardia, "Sondrio", "Sernio"⟩,
   ⟨.lombardia, "Sondrio", "Sondalo"⟩,
   ⟨.lombardia, "Sondrio", "Sondrio"⟩,
   ⟨.lombardia, "Sondrio", "Spriana"⟩,
   ⟨.lombardia, "Sondrio", "Talamona"⟩,
   ⟨.lombardia, "Sondrio", "Tartano"⟩,
   ⟨.lombardia, "Sondrio", "Teglio"⟩,
   ⟨.lombardia, "Sondrio", "Tirano"⟩,
   ⟨.lombardia, "Sondrio", "Torre di Santa Maria"⟩,
   ⟨.lombardia, "Sondrio", "Tovo di Sant'Agata"⟩,
   ⟨.lombardia, "Sondrio", "Traona"⟩,
   ⟨.lombardia, "Sondrio", "Tresivio"⟩,
   ⟨.lombardia, "Sondrio", "Val Masino"⟩,
   ⟨.lombardia, "Sondrio", "Valdidentro"⟩,
   ⟨.lombardia, "Sondrio", "Valdisotto"⟩,
   ⟨.lombardia, "Sondrio", "Valfurva"⟩,
   ⟨.lombardia, "Sondrio", "Verceia"⟩,
   ⟨.lombardia, "Sondrio", "Vervio"⟩,
   ⟨.lombardia, "Sondrio", "Villa di Chiavenna"⟩,
   ⟨.lombardia, "Sondrio", "Villa di Tirano"⟩]

/-- Membership in Allegato I. -/
def inAllegatoI (c : Comune) : Bool := allegatoI.contains c

theorem allegatoI_85_comuni : allegatoI.length = 85 := by decide

/-- Every municipality of Allegato I is in the province of Brescia or of
Sondrio, as its heading says. -/
theorem allegatoI_solo_brescia_sondrio :
    allegatoI.all (fun c => c.provincia == "Brescia" || c.provincia == "Sondrio") = true := by decide

/-- Facts of a worker for art. 221: the municipality of residence instead of
the two Allegato flags of `A221.Frontaliere`. -/
structure FrontaliereComune where
  residenza : Comune
  frontaliereAccordo : Bool
  lavoratoGrigioni : Bool
  lavoratoTicino : Bool
  lavoratoVallese : Bool
  tassatoArt3 : Bool
  deriving DecidableEq, Repr

/-- The art. 221 facts, with the Allegato H and I tests computed from the
municipality of residence. -/
def FrontaliereComune.fatti (f : FrontaliereComune) : A221.Frontaliere :=
  { comuneAllegatoH := inAllegatoH f.residenza, comuneAllegatoI := inAllegatoI f.residenza,
    frontaliereAccordo := f.frontaliereAccordo, lavoratoGrigioni := f.lavoratoGrigioni,
    lavoratoTicino := f.lavoratoTicino, lavoratoVallese := f.lavoratoVallese,
    tassatoArt3 := f.tassatoArt3 }

/-- @fonte tu_imposte_redditi 221 1
«I lavoratori dipendenti residenti nei comuni di cui all'Allegato H possono
optare …» if a), b), c) hold.
@fonte tu_imposte_redditi 221 5
«… anche dai lavoratori dipendenti residenti nei comuni delle province di
Brescia e di Sondrio inclusi nell'elenco di cui all'Allegato I» meeting a),
c) and having worked in Ticino or Vallese.
Art. 221 cc. 1 and 5 with membership in Allegati H and I decided on the
municipality of residence. -/
def puoOptareComune (f : FrontaliereComune) : Bool := A221.puoOptare f.fatti

/-- A Sondrio resident (Allegato I only) who worked in Ticino may opt. -/
theorem sondrio_ticino :
    puoOptareComune ⟨⟨.lombardia, "Sondrio", "Sondrio"⟩, true, false, true, false, true⟩ = true := by decide

/-- A Saronno resident (Allegato H) who worked in the Grigioni may opt; a
Tirano resident (Allegato I only) with the same facts may not. -/
theorem saronno_tirano_grigioni :
    puoOptareComune ⟨⟨.lombardia, "Varese", "Saronno"⟩, true, true, false, false, true⟩ = true ∧
    puoOptareComune ⟨⟨.lombardia, "Sondrio", "Tirano"⟩, true, true, false, false, true⟩ = false := by decide

end LeanLeggi.Codice.ImposteRedditi.Allegati
