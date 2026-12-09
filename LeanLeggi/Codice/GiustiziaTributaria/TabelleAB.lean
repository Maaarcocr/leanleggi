import LeanLeggi.Codice.GiustiziaTributaria.Art001_012
/-!
# TU giustizia tributaria (D.Lgs. 175/2024), tabelle A e B

Annexes to art. 1 c. 4: «Le corti di giustizia tributaria di primo e secondo
grado, il numero delle relative sezioni e i corrispondenti organici sono
indicati nelle tabelle A e B allegate al presente testo unico.»

* Tabella A — «Organi di giurisdizione in materia tributaria» (ex D.M. 11
  aprile 2008): number of sections of each court;
* Tabella B — «Organico dei componenti delle corti di giustizia tributaria»:
  number of members of each court.

Each first-degree court is listed under the second-degree court of its region
(for Trento and Bolzano, of its autonomous province, art. 1 c. 3). Tabella A
calls the second-degree courts of the autonomous provinces «Trento (2°grado)»
and «Bolzano (2° grado)», tabella B calls both «Trentino Alto Adige»; the
inventory tags them `II.Trento`, `II.Bolzano`.

Wired to: art. 1 c. 4 (`numeroSezioni`, see `numeroSezioniPrimo`,
`numeroSezioniSecondo` below).
-/
namespace LeanLeggi.Codice.GiustiziaTributaria.Allegati
open LeanLeggi.Codice LeanLeggi.Codice.GiustiziaTributaria

inductive CorteSecondo
  | piemonte
  | valleDAosta
  | lombardia
  | veneto
  | friuliVeneziaGiulia
  | trento2
  | bolzano2
  | liguria
  | emiliaRomagna
  | toscana
  | umbria
  | marche
  | lazio
  | abruzzo
  | molise
  | campania
  | puglia
  | basilicata
  | calabria
  | sicilia
  | sardegna
  deriving DecidableEq, Repr

inductive CortePrimo
  | alessandria
  | asti
  | biella
  | cuneo
  | novara
  | torino
  | verbania
  | vercelli
  | aosta
  | bergamo
  | brescia
  | como
  | cremona
  | lecco
  | lodi
  | mantova
  | milano
  | pavia
  | sondrio
  | varese
  | belluno
  | padova
  | rovigo
  | treviso
  | venezia
  | verona
  | vicenza
  | gorizia
  | pordenone
  | trieste
  | udine
  | trento
  | bolzano
  | genova
  | imperia
  | laSpezia
  | savona
  | bologna
  | ferrara
  | forli
  | modena
  | parma
  | piacenza
  | ravenna
  | reggioEmilia
  | rimini
  | arezzo
  | firenze
  | grosseto
  | livorno
  | lucca
  | massaCarrara
  | pisa
  | pistoia
  | prato
  | siena
  | perugia
  | terni
  | ancona
  | ascoliPiceno
  | macerata
  | pesaro
  | frosinone
  | latina
  | rieti
  | roma
  | viterbo
  | chieti
  | lAquila
  | pescara
  | teramo
  | campobasso
  | isernia
  | avellino
  | benevento
  | caserta
  | napoli
  | salerno
  | bari
  | brindisi
  | foggia
  | lecce
  | taranto
  | matera
  | potenza
  | catanzaro
  | cosenza
  | crotone
  | reggioCalabria
  | viboValentia
  | agrigento
  | caltanissetta
  | catania
  | enna
  | messina
  | palermo
  | ragusa
  | siracusa
  | trapani
  | cagliari
  | nuoro
  | oristano
  | sassari
  deriving DecidableEq, Repr

/-- Every second-degree court of tabella A, in the order of the table. -/
def corteSecondoTutte : List CorteSecondo :=
  [.piemonte, .valleDAosta, .lombardia, .veneto, .friuliVeneziaGiulia, .trento2, .bolzano2, .liguria, .emiliaRomagna, .toscana, .umbria, .marche, .lazio, .abruzzo, .molise, .campania, .puglia, .basilicata, .calabria, .sicilia, .sardegna]

/-- Every first-degree court of tabella A, in the order of the table. -/
def cortePrimoTutte : List CortePrimo :=
  [.alessandria, .asti, .biella, .cuneo, .novara, .torino, .verbania, .vercelli,
   .aosta, .bergamo, .brescia, .como, .cremona, .lecco, .lodi, .mantova,
   .milano, .pavia, .sondrio, .varese, .belluno, .padova, .rovigo, .treviso,
   .venezia, .verona, .vicenza, .gorizia, .pordenone, .trieste, .udine, .trento,
   .bolzano, .genova, .imperia, .laSpezia, .savona, .bologna, .ferrara, .forli,
   .modena, .parma, .piacenza, .ravenna, .reggioEmilia, .rimini, .arezzo, .firenze,
   .grosseto, .livorno, .lucca, .massaCarrara, .pisa, .pistoia, .prato, .siena,
   .perugia, .terni, .ancona, .ascoliPiceno, .macerata, .pesaro, .frosinone, .latina,
   .rieti, .roma, .viterbo, .chieti, .lAquila, .pescara, .teramo, .campobasso,
   .isernia, .avellino, .benevento, .caserta, .napoli, .salerno, .bari, .brindisi,
   .foggia, .lecce, .taranto, .matera, .potenza, .catanzaro, .cosenza, .crotone,
   .reggioCalabria, .viboValentia, .agrigento, .caltanissetta, .catania, .enna, .messina, .palermo,
   .ragusa, .siracusa, .trapani, .cagliari, .nuoro, .oristano, .sassari]

/-- Name of a second-degree court as printed in tabella A (Trento and Bolzano
are the two second-degree courts of the autonomous provinces). -/
def CorteSecondo.nome : CorteSecondo → String
  | .piemonte => "Piemonte"
  | .valleDAosta => "Valle d'Aosta"
  | .lombardia => "Lombardia"
  | .veneto => "Veneto"
  | .friuliVeneziaGiulia => "Friuli-Venezia Giulia"
  | .trento2 => "Trento (2°grado )"
  | .bolzano2 => "Bolzano (2° grado)"
  | .liguria => "Liguria"
  | .emiliaRomagna => "Emilia-Romagna"
  | .toscana => "Toscana"
  | .umbria => "Umbria"
  | .marche => "Marche"
  | .lazio => "Lazio"
  | .abruzzo => "Abruzzo"
  | .molise => "Molise"
  | .campania => "Campania"
  | .puglia => "Puglia"
  | .basilicata => "Basilicata"
  | .calabria => "Calabria"
  | .sicilia => "Sicilia"
  | .sardegna => "Sardegna"

/-- Name of a first-degree court as printed in tabella A. -/
def CortePrimo.nome : CortePrimo → String
  | .alessandria => "Alessandria"
  | .asti => "Asti"
  | .biella => "Biella"
  | .cuneo => "Cuneo"
  | .novara => "Novara"
  | .torino => "Torino"
  | .verbania => "Verbania"
  | .vercelli => "Vercelli"
  | .aosta => "Aosta"
  | .bergamo => "Bergamo"
  | .brescia => "Brescia"
  | .como => "Como"
  | .cremona => "Cremona"
  | .lecco => "Lecco"
  | .lodi => "Lodi"
  | .mantova => "Mantova"
  | .milano => "Milano"
  | .pavia => "Pavia"
  | .sondrio => "Sondrio"
  | .varese => "Varese"
  | .belluno => "Belluno"
  | .padova => "Padova"
  | .rovigo => "Rovigo"
  | .treviso => "Treviso"
  | .venezia => "Venezia"
  | .verona => "Verona"
  | .vicenza => "Vicenza"
  | .gorizia => "Gorizia"
  | .pordenone => "Pordenone"
  | .trieste => "Trieste"
  | .udine => "Udine"
  | .trento => "Trento"
  | .bolzano => "Bolzano"
  | .genova => "Genova"
  | .imperia => "Imperia"
  | .laSpezia => "La Spezia"
  | .savona => "Savona"
  | .bologna => "Bologna"
  | .ferrara => "Ferrara"
  | .forli => "Forli'"
  | .modena => "Modena"
  | .parma => "Parma"
  | .piacenza => "Piacenza"
  | .ravenna => "Ravenna"
  | .reggioEmilia => "Reggio Emilia"
  | .rimini => "Rimini"
  | .arezzo => "Arezzo"
  | .firenze => "Firenze"
  | .grosseto => "Grosseto"
  | .livorno => "Livorno"
  | .lucca => "Lucca"
  | .massaCarrara => "Massa Carrara"
  | .pisa => "Pisa"
  | .pistoia => "Pistoia"
  | .prato => "Prato"
  | .siena => "Siena"
  | .perugia => "Perugia"
  | .terni => "Terni"
  | .ancona => "Ancona"
  | .ascoliPiceno => "Ascoli Piceno"
  | .macerata => "Macerata"
  | .pesaro => "Pesaro"
  | .frosinone => "Frosinone"
  | .latina => "Latina"
  | .rieti => "Rieti"
  | .roma => "Roma"
  | .viterbo => "Viterbo"
  | .chieti => "Chieti"
  | .lAquila => "L'Aquila"
  | .pescara => "Pescara"
  | .teramo => "Teramo"
  | .campobasso => "Campobasso"
  | .isernia => "Isernia"
  | .avellino => "Avellino"
  | .benevento => "Benevento"
  | .caserta => "Caserta"
  | .napoli => "Napoli"
  | .salerno => "Salerno"
  | .bari => "Bari"
  | .brindisi => "Brindisi"
  | .foggia => "Foggia"
  | .lecce => "Lecce"
  | .taranto => "Taranto"
  | .matera => "Matera"
  | .potenza => "Potenza"
  | .catanzaro => "Catanzaro"
  | .cosenza => "Cosenza"
  | .crotone => "Crotone"
  | .reggioCalabria => "Reggio Calabria"
  | .viboValentia => "Vibo Valentia"
  | .agrigento => "Agrigento"
  | .caltanissetta => "Caltanissetta"
  | .catania => "Catania"
  | .enna => "Enna"
  | .messina => "Messina"
  | .palermo => "Palermo"
  | .ragusa => "Ragusa"
  | .siracusa => "Siracusa"
  | .trapani => "Trapani"
  | .cagliari => "Cagliari"
  | .nuoro => "Nuoro"
  | .oristano => "Oristano"
  | .sassari => "Sassari"

/-- Second-degree court (region, or autonomous province) under which a
first-degree court is listed in tabelle A and B. -/
def CortePrimo.secondoGrado : CortePrimo → CorteSecondo
  | .alessandria => .piemonte
  | .asti => .piemonte
  | .biella => .piemonte
  | .cuneo => .piemonte
  | .novara => .piemonte
  | .torino => .piemonte
  | .verbania => .piemonte
  | .vercelli => .piemonte
  | .aosta => .valleDAosta
  | .bergamo => .lombardia
  | .brescia => .lombardia
  | .como => .lombardia
  | .cremona => .lombardia
  | .lecco => .lombardia
  | .lodi => .lombardia
  | .mantova => .lombardia
  | .milano => .lombardia
  | .pavia => .lombardia
  | .sondrio => .lombardia
  | .varese => .lombardia
  | .belluno => .veneto
  | .padova => .veneto
  | .rovigo => .veneto
  | .treviso => .veneto
  | .venezia => .veneto
  | .verona => .veneto
  | .vicenza => .veneto
  | .gorizia => .friuliVeneziaGiulia
  | .pordenone => .friuliVeneziaGiulia
  | .trieste => .friuliVeneziaGiulia
  | .udine => .friuliVeneziaGiulia
  | .trento => .trento2
  | .bolzano => .bolzano2
  | .genova => .liguria
  | .imperia => .liguria
  | .laSpezia => .liguria
  | .savona => .liguria
  | .bologna => .emiliaRomagna
  | .ferrara => .emiliaRomagna
  | .forli => .emiliaRomagna
  | .modena => .emiliaRomagna
  | .parma => .emiliaRomagna
  | .piacenza => .emiliaRomagna
  | .ravenna => .emiliaRomagna
  | .reggioEmilia => .emiliaRomagna
  | .rimini => .emiliaRomagna
  | .arezzo => .toscana
  | .firenze => .toscana
  | .grosseto => .toscana
  | .livorno => .toscana
  | .lucca => .toscana
  | .massaCarrara => .toscana
  | .pisa => .toscana
  | .pistoia => .toscana
  | .prato => .toscana
  | .siena => .toscana
  | .perugia => .umbria
  | .terni => .umbria
  | .ancona => .marche
  | .ascoliPiceno => .marche
  | .macerata => .marche
  | .pesaro => .marche
  | .frosinone => .lazio
  | .latina => .lazio
  | .rieti => .lazio
  | .roma => .lazio
  | .viterbo => .lazio
  | .chieti => .abruzzo
  | .lAquila => .abruzzo
  | .pescara => .abruzzo
  | .teramo => .abruzzo
  | .campobasso => .molise
  | .isernia => .molise
  | .avellino => .campania
  | .benevento => .campania
  | .caserta => .campania
  | .napoli => .campania
  | .salerno => .campania
  | .bari => .puglia
  | .brindisi => .puglia
  | .foggia => .puglia
  | .lecce => .puglia
  | .taranto => .puglia
  | .matera => .basilicata
  | .potenza => .basilicata
  | .catanzaro => .calabria
  | .cosenza => .calabria
  | .crotone => .calabria
  | .reggioCalabria => .calabria
  | .viboValentia => .calabria
  | .agrigento => .sicilia
  | .caltanissetta => .sicilia
  | .catania => .sicilia
  | .enna => .sicilia
  | .messina => .sicilia
  | .palermo => .sicilia
  | .ragusa => .sicilia
  | .siracusa => .sicilia
  | .trapani => .sicilia
  | .cagliari => .sardegna
  | .nuoro => .sardegna
  | .oristano => .sardegna
  | .sassari => .sardegna

/-! ## Tabella A — sezioni -/

/-- Tabella A, «Organi di giurisdizione in materia tributaria»: number of
«Sezioni» of each court.
@fonte tu_giustizia_trib tab.A II.Piemonte
@fonte tu_giustizia_trib tab.A II.Valle_d'Aosta
@fonte tu_giustizia_trib tab.A II.Lombardia
@fonte tu_giustizia_trib tab.A II.Veneto
@fonte tu_giustizia_trib tab.A II.Friuli-Venezia_Giulia
@fonte tu_giustizia_trib tab.A II.Trento
@fonte tu_giustizia_trib tab.A II.Bolzano
@fonte tu_giustizia_trib tab.A II.Liguria
@fonte tu_giustizia_trib tab.A II.Emilia-Romagna
@fonte tu_giustizia_trib tab.A II.Toscana
@fonte tu_giustizia_trib tab.A II.Umbria
@fonte tu_giustizia_trib tab.A II.Marche
@fonte tu_giustizia_trib tab.A II.Lazio
@fonte tu_giustizia_trib tab.A II.Abruzzo
@fonte tu_giustizia_trib tab.A II.Molise
@fonte tu_giustizia_trib tab.A II.Campania
@fonte tu_giustizia_trib tab.A II.Puglia
@fonte tu_giustizia_trib tab.A II.Basilicata
@fonte tu_giustizia_trib tab.A II.Calabria
@fonte tu_giustizia_trib tab.A II.Sicilia
@fonte tu_giustizia_trib tab.A II.Sardegna
-/
def sezioniSecondo : CorteSecondo → Nat
  | .piemonte => 7
  | .valleDAosta => 2
  | .lombardia => 25
  | .veneto => 8
  | .friuliVeneziaGiulia => 3
  | .trento2 => 2
  | .bolzano2 => 2
  | .liguria => 7
  | .emiliaRomagna => 14
  | .toscana => 14
  | .umbria => 3
  | .marche => 7
  | .lazio => 27
  | .abruzzo => 7
  | .molise => 3
  | .campania => 39
  | .puglia => 13
  | .basilicata => 3
  | .calabria => 8
  | .sicilia => 21
  | .sardegna => 4

/-- Tabella A, «Organi di giurisdizione in materia tributaria»: number of
«Sezioni» of each court.
@fonte tu_giustizia_trib tab.A I.Alessandria
@fonte tu_giustizia_trib tab.A I.Asti
@fonte tu_giustizia_trib tab.A I.Biella
@fonte tu_giustizia_trib tab.A I.Cuneo
@fonte tu_giustizia_trib tab.A I.Novara
@fonte tu_giustizia_trib tab.A I.Torino
@fonte tu_giustizia_trib tab.A I.Verbania
@fonte tu_giustizia_trib tab.A I.Vercelli
@fonte tu_giustizia_trib tab.A I.Aosta
@fonte tu_giustizia_trib tab.A I.Bergamo
@fonte tu_giustizia_trib tab.A I.Brescia
@fonte tu_giustizia_trib tab.A I.Como
@fonte tu_giustizia_trib tab.A I.Cremona
@fonte tu_giustizia_trib tab.A I.Lecco
@fonte tu_giustizia_trib tab.A I.Lodi
@fonte tu_giustizia_trib tab.A I.Mantova
@fonte tu_giustizia_trib tab.A I.Milano
@fonte tu_giustizia_trib tab.A I.Pavia
@fonte tu_giustizia_trib tab.A I.Sondrio
@fonte tu_giustizia_trib tab.A I.Varese
@fonte tu_giustizia_trib tab.A I.Belluno
@fonte tu_giustizia_trib tab.A I.Padova
@fonte tu_giustizia_trib tab.A I.Rovigo
@fonte tu_giustizia_trib tab.A I.Treviso
@fonte tu_giustizia_trib tab.A I.Venezia
@fonte tu_giustizia_trib tab.A I.Verona
@fonte tu_giustizia_trib tab.A I.Vicenza
@fonte tu_giustizia_trib tab.A I.Gorizia
@fonte tu_giustizia_trib tab.A I.Pordenone
@fonte tu_giustizia_trib tab.A I.Trieste
@fonte tu_giustizia_trib tab.A I.Udine
@fonte tu_giustizia_trib tab.A I.Trento
@fonte tu_giustizia_trib tab.A I.Bolzano
@fonte tu_giustizia_trib tab.A I.Genova
@fonte tu_giustizia_trib tab.A I.Imperia
@fonte tu_giustizia_trib tab.A I.La_Spezia
@fonte tu_giustizia_trib tab.A I.Savona
@fonte tu_giustizia_trib tab.A I.Bologna
@fonte tu_giustizia_trib tab.A I.Ferrara
@fonte tu_giustizia_trib tab.A I.Forli'
@fonte tu_giustizia_trib tab.A I.Modena
@fonte tu_giustizia_trib tab.A I.Parma
@fonte tu_giustizia_trib tab.A I.Piacenza
@fonte tu_giustizia_trib tab.A I.Ravenna
@fonte tu_giustizia_trib tab.A I.Reggio_Emilia
@fonte tu_giustizia_trib tab.A I.Rimini
@fonte tu_giustizia_trib tab.A I.Arezzo
@fonte tu_giustizia_trib tab.A I.Firenze
@fonte tu_giustizia_trib tab.A I.Grosseto
@fonte tu_giustizia_trib tab.A I.Livorno
@fonte tu_giustizia_trib tab.A I.Lucca
@fonte tu_giustizia_trib tab.A I.Massa_Carrara
@fonte tu_giustizia_trib tab.A I.Pisa
@fonte tu_giustizia_trib tab.A I.Pistoia
@fonte tu_giustizia_trib tab.A I.Prato
@fonte tu_giustizia_trib tab.A I.Siena
@fonte tu_giustizia_trib tab.A I.Perugia
@fonte tu_giustizia_trib tab.A I.Terni
@fonte tu_giustizia_trib tab.A I.Ancona
@fonte tu_giustizia_trib tab.A I.Ascoli_Piceno
@fonte tu_giustizia_trib tab.A I.Macerata
@fonte tu_giustizia_trib tab.A I.Pesaro
@fonte tu_giustizia_trib tab.A I.Frosinone
@fonte tu_giustizia_trib tab.A I.Latina
@fonte tu_giustizia_trib tab.A I.Rieti
@fonte tu_giustizia_trib tab.A I.Roma
@fonte tu_giustizia_trib tab.A I.Viterbo
@fonte tu_giustizia_trib tab.A I.Chieti
@fonte tu_giustizia_trib tab.A I.L'Aquila
@fonte tu_giustizia_trib tab.A I.Pescara
@fonte tu_giustizia_trib tab.A I.Teramo
@fonte tu_giustizia_trib tab.A I.Campobasso
@fonte tu_giustizia_trib tab.A I.Isernia
@fonte tu_giustizia_trib tab.A I.Avellino
@fonte tu_giustizia_trib tab.A I.Benevento
@fonte tu_giustizia_trib tab.A I.Caserta
@fonte tu_giustizia_trib tab.A I.Napoli
@fonte tu_giustizia_trib tab.A I.Salerno
@fonte tu_giustizia_trib tab.A I.Bari
@fonte tu_giustizia_trib tab.A I.Brindisi
@fonte tu_giustizia_trib tab.A I.Foggia
@fonte tu_giustizia_trib tab.A I.Lecce
@fonte tu_giustizia_trib tab.A I.Taranto
@fonte tu_giustizia_trib tab.A I.Matera
@fonte tu_giustizia_trib tab.A I.Potenza
@fonte tu_giustizia_trib tab.A I.Catanzaro
@fonte tu_giustizia_trib tab.A I.Cosenza
@fonte tu_giustizia_trib tab.A I.Crotone
@fonte tu_giustizia_trib tab.A I.Reggio_Calabria
@fonte tu_giustizia_trib tab.A I.Vibo_Valentia
@fonte tu_giustizia_trib tab.A I.Agrigento
@fonte tu_giustizia_trib tab.A I.Caltanissetta
@fonte tu_giustizia_trib tab.A I.Catania
@fonte tu_giustizia_trib tab.A I.Enna
@fonte tu_giustizia_trib tab.A I.Messina
@fonte tu_giustizia_trib tab.A I.Palermo
@fonte tu_giustizia_trib tab.A I.Ragusa
@fonte tu_giustizia_trib tab.A I.Siracusa
@fonte tu_giustizia_trib tab.A I.Trapani
@fonte tu_giustizia_trib tab.A I.Cagliari
@fonte tu_giustizia_trib tab.A I.Nuoro
@fonte tu_giustizia_trib tab.A I.Oristano
@fonte tu_giustizia_trib tab.A I.Sassari
-/
def sezioniPrimo : CortePrimo → Nat
  | .alessandria => 2
  | .asti => 2
  | .biella => 2
  | .cuneo => 2
  | .novara => 2
  | .torino => 8
  | .verbania => 2
  | .vercelli => 2
  | .aosta => 2
  | .bergamo => 3
  | .brescia => 4
  | .como => 3
  | .cremona => 2
  | .lecco => 2
  | .lodi => 2
  | .mantova => 2
  | .milano => 28
  | .pavia => 3
  | .sondrio => 2
  | .varese => 4
  | .belluno => 2
  | .padova => 4
  | .rovigo => 2
  | .treviso => 3
  | .venezia => 4
  | .verona => 3
  | .vicenza => 4
  | .gorizia => 2
  | .pordenone => 2
  | .trieste => 2
  | .udine => 3
  | .trento => 2
  | .bolzano => 2
  | .genova => 6
  | .imperia => 2
  | .laSpezia => 2
  | .savona => 2
  | .bologna => 5
  | .ferrara => 2
  | .forli => 2
  | .modena => 3
  | .parma => 3
  | .piacenza => 2
  | .ravenna => 2
  | .reggioEmilia => 2
  | .rimini => 2
  | .arezzo => 2
  | .firenze => 5
  | .grosseto => 2
  | .livorno => 2
  | .lucca => 3
  | .massaCarrara => 2
  | .pisa => 3
  | .pistoia => 2
  | .prato => 2
  | .siena => 2
  | .perugia => 3
  | .terni => 2
  | .ancona => 3
  | .ascoliPiceno => 3
  | .macerata => 2
  | .pesaro => 2
  | .frosinone => 5
  | .latina => 6
  | .rieti => 2
  | .roma => 54
  | .viterbo => 3
  | .chieti => 2
  | .lAquila => 4
  | .pescara => 2
  | .teramo => 2
  | .campobasso => 3
  | .isernia => 2
  | .avellino => 5
  | .benevento => 4
  | .caserta => 15
  | .napoli => 68
  | .salerno => 15
  | .bari => 12
  | .brindisi => 3
  | .foggia => 6
  | .lecce => 5
  | .taranto => 4
  | .matera => 2
  | .potenza => 3
  | .catanzaro => 7
  | .cosenza => 14
  | .crotone => 2
  | .reggioCalabria => 14
  | .viboValentia => 3
  | .agrigento => 6
  | .caltanissetta => 3
  | .catania => 28
  | .enna => 4
  | .messina => 17
  | .palermo => 12
  | .ragusa => 7
  | .siracusa => 10
  | .trapani => 4
  | .cagliari => 5
  | .nuoro => 2
  | .oristano => 2
  | .sassari => 3

/-- @fonte tu_giustizia_trib tab.A totali.regionali
«Totale regionale corti di primo grado», as printed in the table. -/
def sezioniTotaleRegionale : CorteSecondo → Nat
  | .piemonte => 22
  | .valleDAosta => 2
  | .lombardia => 55
  | .veneto => 22
  | .friuliVeneziaGiulia => 9
  | .trento2 => 2
  | .bolzano2 => 2
  | .liguria => 12
  | .emiliaRomagna => 23
  | .toscana => 25
  | .umbria => 5
  | .marche => 10
  | .lazio => 70
  | .abruzzo => 10
  | .molise => 5
  | .campania => 107
  | .puglia => 30
  | .basilicata => 5
  | .calabria => 40
  | .sicilia => 91
  | .sardegna => 12

/-- @fonte tu_giustizia_trib tab.A totali
«Totali 219 559 559»: sections of the second-degree courts, of the
first-degree courts, and sum of the regional totals. -/
def sezioniTotali : Nat × Nat × Nat := (219, 559, 559)

/-! ## Tabella B — organici -/

/-- Tabella B, «Organico dei componenti delle corti di giustizia tributaria»:
«Componenti» of each court.
@fonte tu_giustizia_trib tab.B II.Piemonte
@fonte tu_giustizia_trib tab.B II.Valle_d'Aosta
@fonte tu_giustizia_trib tab.B II.Lombardia
@fonte tu_giustizia_trib tab.B II.Veneto
@fonte tu_giustizia_trib tab.B II.Friuli-Venezia_Giulia
@fonte tu_giustizia_trib tab.B II.Trento
@fonte tu_giustizia_trib tab.B II.Bolzano
@fonte tu_giustizia_trib tab.B II.Liguria
@fonte tu_giustizia_trib tab.B II.Emilia-Romagna
@fonte tu_giustizia_trib tab.B II.Toscana
@fonte tu_giustizia_trib tab.B II.Umbria
@fonte tu_giustizia_trib tab.B II.Marche
@fonte tu_giustizia_trib tab.B II.Lazio
@fonte tu_giustizia_trib tab.B II.Abruzzo
@fonte tu_giustizia_trib tab.B II.Molise
@fonte tu_giustizia_trib tab.B II.Campania
@fonte tu_giustizia_trib tab.B II.Puglia
@fonte tu_giustizia_trib tab.B II.Basilicata
@fonte tu_giustizia_trib tab.B II.Calabria
@fonte tu_giustizia_trib tab.B II.Sicilia
@fonte tu_giustizia_trib tab.B II.Sardegna
-/
def organicoSecondo : CorteSecondo → Nat
  | .piemonte => 42
  | .valleDAosta => 12
  | .lombardia => 150
  | .veneto => 48
  | .friuliVeneziaGiulia => 18
  | .trento2 => 12
  | .bolzano2 => 12
  | .liguria => 42
  | .emiliaRomagna => 84
  | .toscana => 84
  | .umbria => 18
  | .marche => 42
  | .lazio => 162
  | .abruzzo => 42
  | .molise => 18
  | .campania => 234
  | .puglia => 78
  | .basilicata => 18
  | .calabria => 48
  | .sicilia => 126
  | .sardegna => 24

/-- Tabella B, «Organico dei componenti delle corti di giustizia tributaria»:
«Componenti» of each court.
@fonte tu_giustizia_trib tab.B I.Alessandria
@fonte tu_giustizia_trib tab.B I.Asti
@fonte tu_giustizia_trib tab.B I.Biella
@fonte tu_giustizia_trib tab.B I.Cuneo
@fonte tu_giustizia_trib tab.B I.Novara
@fonte tu_giustizia_trib tab.B I.Torino
@fonte tu_giustizia_trib tab.B I.Verbania
@fonte tu_giustizia_trib tab.B I.Vercelli
@fonte tu_giustizia_trib tab.B I.Aosta
@fonte tu_giustizia_trib tab.B I.Bergamo
@fonte tu_giustizia_trib tab.B I.Brescia
@fonte tu_giustizia_trib tab.B I.Como
@fonte tu_giustizia_trib tab.B I.Cremona
@fonte tu_giustizia_trib tab.B I.Lecco
@fonte tu_giustizia_trib tab.B I.Lodi
@fonte tu_giustizia_trib tab.B I.Mantova
@fonte tu_giustizia_trib tab.B I.Milano
@fonte tu_giustizia_trib tab.B I.Pavia
@fonte tu_giustizia_trib tab.B I.Sondrio
@fonte tu_giustizia_trib tab.B I.Varese
@fonte tu_giustizia_trib tab.B I.Belluno
@fonte tu_giustizia_trib tab.B I.Padova
@fonte tu_giustizia_trib tab.B I.Rovigo
@fonte tu_giustizia_trib tab.B I.Treviso
@fonte tu_giustizia_trib tab.B I.Venezia
@fonte tu_giustizia_trib tab.B I.Verona
@fonte tu_giustizia_trib tab.B I.Vicenza
@fonte tu_giustizia_trib tab.B I.Gorizia
@fonte tu_giustizia_trib tab.B I.Pordenone
@fonte tu_giustizia_trib tab.B I.Trieste
@fonte tu_giustizia_trib tab.B I.Udine
@fonte tu_giustizia_trib tab.B I.Trento
@fonte tu_giustizia_trib tab.B I.Bolzano
@fonte tu_giustizia_trib tab.B I.Genova
@fonte tu_giustizia_trib tab.B I.Imperia
@fonte tu_giustizia_trib tab.B I.La_Spezia
@fonte tu_giustizia_trib tab.B I.Savona
@fonte tu_giustizia_trib tab.B I.Bologna
@fonte tu_giustizia_trib tab.B I.Ferrara
@fonte tu_giustizia_trib tab.B I.Forli'
@fonte tu_giustizia_trib tab.B I.Modena
@fonte tu_giustizia_trib tab.B I.Parma
@fonte tu_giustizia_trib tab.B I.Piacenza
@fonte tu_giustizia_trib tab.B I.Ravenna
@fonte tu_giustizia_trib tab.B I.Reggio_Emilia
@fonte tu_giustizia_trib tab.B I.Rimini
@fonte tu_giustizia_trib tab.B I.Arezzo
@fonte tu_giustizia_trib tab.B I.Firenze
@fonte tu_giustizia_trib tab.B I.Grosseto
@fonte tu_giustizia_trib tab.B I.Livorno
@fonte tu_giustizia_trib tab.B I.Lucca
@fonte tu_giustizia_trib tab.B I.Massa_Carrara
@fonte tu_giustizia_trib tab.B I.Pisa
@fonte tu_giustizia_trib tab.B I.Pistoia
@fonte tu_giustizia_trib tab.B I.Prato
@fonte tu_giustizia_trib tab.B I.Siena
@fonte tu_giustizia_trib tab.B I.Perugia
@fonte tu_giustizia_trib tab.B I.Terni
@fonte tu_giustizia_trib tab.B I.Ancona
@fonte tu_giustizia_trib tab.B I.Ascoli_Piceno
@fonte tu_giustizia_trib tab.B I.Macerata
@fonte tu_giustizia_trib tab.B I.Pesaro
@fonte tu_giustizia_trib tab.B I.Frosinone
@fonte tu_giustizia_trib tab.B I.Latina
@fonte tu_giustizia_trib tab.B I.Rieti
@fonte tu_giustizia_trib tab.B I.Roma
@fonte tu_giustizia_trib tab.B I.Viterbo
@fonte tu_giustizia_trib tab.B I.Chieti
@fonte tu_giustizia_trib tab.B I.L'Aquila
@fonte tu_giustizia_trib tab.B I.Pescara
@fonte tu_giustizia_trib tab.B I.Teramo
@fonte tu_giustizia_trib tab.B I.Campobasso
@fonte tu_giustizia_trib tab.B I.Isernia
@fonte tu_giustizia_trib tab.B I.Avellino
@fonte tu_giustizia_trib tab.B I.Benevento
@fonte tu_giustizia_trib tab.B I.Caserta
@fonte tu_giustizia_trib tab.B I.Napoli
@fonte tu_giustizia_trib tab.B I.Salerno
@fonte tu_giustizia_trib tab.B I.Bari
@fonte tu_giustizia_trib tab.B I.Brindisi
@fonte tu_giustizia_trib tab.B I.Foggia
@fonte tu_giustizia_trib tab.B I.Lecce
@fonte tu_giustizia_trib tab.B I.Taranto
@fonte tu_giustizia_trib tab.B I.Matera
@fonte tu_giustizia_trib tab.B I.Potenza
@fonte tu_giustizia_trib tab.B I.Catanzaro
@fonte tu_giustizia_trib tab.B I.Cosenza
@fonte tu_giustizia_trib tab.B I.Crotone
@fonte tu_giustizia_trib tab.B I.Reggio_Calabria
@fonte tu_giustizia_trib tab.B I.Vibo_Valentia
@fonte tu_giustizia_trib tab.B I.Agrigento
@fonte tu_giustizia_trib tab.B I.Caltanissetta
@fonte tu_giustizia_trib tab.B I.Catania
@fonte tu_giustizia_trib tab.B I.Enna
@fonte tu_giustizia_trib tab.B I.Messina
@fonte tu_giustizia_trib tab.B I.Palermo
@fonte tu_giustizia_trib tab.B I.Ragusa
@fonte tu_giustizia_trib tab.B I.Siracusa
@fonte tu_giustizia_trib tab.B I.Trapani
@fonte tu_giustizia_trib tab.B I.Cagliari
@fonte tu_giustizia_trib tab.B I.Nuoro
@fonte tu_giustizia_trib tab.B I.Oristano
@fonte tu_giustizia_trib tab.B I.Sassari
-/
def organicoPrimo : CortePrimo → Nat
  | .alessandria => 12
  | .asti => 12
  | .biella => 12
  | .cuneo => 12
  | .novara => 12
  | .torino => 48
  | .verbania => 12
  | .vercelli => 12
  | .aosta => 12
  | .bergamo => 18
  | .brescia => 24
  | .como => 18
  | .cremona => 12
  | .lecco => 12
  | .lodi => 12
  | .mantova => 12
  | .milano => 168
  | .pavia => 18
  | .sondrio => 12
  | .varese => 24
  | .belluno => 12
  | .padova => 24
  | .rovigo => 12
  | .treviso => 18
  | .venezia => 24
  | .verona => 18
  | .vicenza => 24
  | .gorizia => 12
  | .pordenone => 12
  | .trieste => 12
  | .udine => 18
  | .trento => 12
  | .bolzano => 12
  | .genova => 36
  | .imperia => 12
  | .laSpezia => 12
  | .savona => 12
  | .bologna => 30
  | .ferrara => 12
  | .forli => 12
  | .modena => 18
  | .parma => 18
  | .piacenza => 12
  | .ravenna => 12
  | .reggioEmilia => 12
  | .rimini => 12
  | .arezzo => 12
  | .firenze => 30
  | .grosseto => 12
  | .livorno => 12
  | .lucca => 18
  | .massaCarrara => 12
  | .pisa => 18
  | .pistoia => 12
  | .prato => 12
  | .siena => 12
  | .perugia => 18
  | .terni => 12
  | .ancona => 18
  | .ascoliPiceno => 18
  | .macerata => 12
  | .pesaro => 12
  | .frosinone => 30
  | .latina => 36
  | .rieti => 12
  | .roma => 324
  | .viterbo => 18
  | .chieti => 12
  | .lAquila => 24
  | .pescara => 12
  | .teramo => 12
  | .campobasso => 18
  | .isernia => 12
  | .avellino => 30
  | .benevento => 24
  | .caserta => 90
  | .napoli => 408
  | .salerno => 90
  | .bari => 72
  | .brindisi => 18
  | .foggia => 36
  | .lecce => 30
  | .taranto => 24
  | .matera => 12
  | .potenza => 18
  | .catanzaro => 42
  | .cosenza => 84
  | .crotone => 12
  | .reggioCalabria => 84
  | .viboValentia => 18
  | .agrigento => 36
  | .caltanissetta => 18
  | .catania => 168
  | .enna => 24
  | .messina => 102
  | .palermo => 72
  | .ragusa => 42
  | .siracusa => 60
  | .trapani => 24
  | .cagliari => 30
  | .nuoro => 12
  | .oristano => 12
  | .sassari => 18

/-- @fonte tu_giustizia_trib tab.B totali.regionali
«Totale regionale corti di primo grado», as printed in the table. -/
def organicoTotaleRegionale : CorteSecondo → Nat
  | .piemonte => 132
  | .valleDAosta => 12
  | .lombardia => 330
  | .veneto => 132
  | .friuliVeneziaGiulia => 54
  | .trento2 => 12
  | .bolzano2 => 12
  | .liguria => 72
  | .emiliaRomagna => 138
  | .toscana => 150
  | .umbria => 30
  | .marche => 60
  | .lazio => 420
  | .abruzzo => 60
  | .molise => 30
  | .campania => 642
  | .puglia => 180
  | .basilicata => 30
  | .calabria => 240
  | .sicilia => 546
  | .sardegna => 72

/-- @fonte tu_giustizia_trib tab.B totali
«Totali 1.314 3.354 3.354»: members of the second-degree courts, of the
first-degree courts, and sum of the regional totals. -/
def organicoTotali : Nat × Nat × Nat := (1314, 3354, 3354)

/-! ## Checks: the printed totals are the sums of the entries -/

def sommaNat (xs : List Nat) : Nat := xs.foldl (· + ·) 0

/-- Sum over the first-degree courts listed under `r`. -/
def sommaRegionale (f : CortePrimo → Nat) (r : CorteSecondo) : Nat :=
  sommaNat ((cortePrimoTutte.filter (·.secondoGrado == r)).map f)

theorem sezioni_totali :
    (sommaNat (corteSecondoTutte.map sezioniSecondo),
     sommaNat (cortePrimoTutte.map sezioniPrimo),
     sommaNat (corteSecondoTutte.map sezioniTotaleRegionale)) = sezioniTotali := by decide

theorem organico_totali :
    (sommaNat (corteSecondoTutte.map organicoSecondo),
     sommaNat (cortePrimoTutte.map organicoPrimo),
     sommaNat (corteSecondoTutte.map organicoTotaleRegionale)) = organicoTotali := by decide

/-- Every printed regional total of tabella A is the sum of its courts. -/
theorem sezioni_totali_regionali :
    corteSecondoTutte.all (fun r => sommaRegionale sezioniPrimo r == sezioniTotaleRegionale r) = true := by
  decide

/-- Every printed regional total of tabella B is the sum of its courts. -/
theorem organico_totali_regionali :
    corteSecondoTutte.all (fun r => sommaRegionale organicoPrimo r == organicoTotaleRegionale r) = true := by
  decide

/-- Tabella B is six members per section of tabella A, for every court. -/
theorem organico_sei_per_sezione :
    corteSecondoTutte.all (fun c => organicoSecondo c == 6 * sezioniSecondo c) = true ∧
    cortePrimoTutte.all (fun c => organicoPrimo c == 6 * sezioniPrimo c) = true := by decide

/-- 103 first-degree and 21 second-degree courts. -/
theorem numero_corti : cortePrimoTutte.length = 103 ∧ corteSecondoTutte.length = 21 := by decide

theorem sezioni_roma : sezioniPrimo .roma = 54 ∧ organicoPrimo .roma = 324 := by decide
theorem sezioni_campania : sezioniSecondo .campania = 39 ∧ organicoSecondo .campania = 234 := by decide

/-- Consistency with art. 3 c. 5 («A ciascuna sezione e' assegnato un
presidente, un vice-presidente e non meno di due magistrati o giudici
tributari»): six members per section leave room for the four required. -/
theorem organico_compatibile_art3 :
    cortePrimoTutte.all (fun c => organicoPrimo c ≥ (1 + 1 + 2) * sezioniPrimo c) = true := by decide

/-! ## Wiring: art. 1 c. 4 -/

/-- First-degree court with the given name in tabella A, if any. -/
def cortePrimoPerNome (s : String) : Option CortePrimo := cortePrimoTutte.find? (·.nome == s)

/-- Second-degree court with the given name in tabella A, if any. -/
def corteSecondoPerNome (s : String) : Option CorteSecondo := corteSecondoTutte.find? (·.nome == s)

/-- @fonte tu_giustizia_trib 1 4
Art. 1 c. 4 with tabella A supplied: number of sections of the first-degree
court named `corte` (0 if not in the table), unless changed by the decree of
c. 5. -/
def numeroSezioniPrimo (adeguamentoDM : String → Option Nat) (corte : String) : Nat :=
  numeroSezioni (fun s => ((cortePrimoPerNome s).map sezioniPrimo).getD 0) adeguamentoDM corte

/-- @fonte tu_giustizia_trib 1 4
Art. 1 c. 4 with tabella A supplied, for the second-degree courts. -/
def numeroSezioniSecondo (adeguamentoDM : String → Option Nat) (corte : String) : Nat :=
  numeroSezioni (fun s => ((corteSecondoPerNome s).map sezioniSecondo).getD 0) adeguamentoDM corte

/-- Art. 1 c. 4 with tabella B supplied: members of a first-degree court. -/
def organicoCortePrimo (corte : String) : Nat := ((cortePrimoPerNome corte).map organicoPrimo).getD 0

/-- Art. 1 c. 4 with tabella B supplied: members of a second-degree court. -/
def organicoCorteSecondo (corte : String) : Nat := ((corteSecondoPerNome corte).map organicoSecondo).getD 0

theorem sezioni_milano : numeroSezioniPrimo (fun _ => none) "Milano" = 28 := by decide
theorem sezioni_milano_dm : numeroSezioniPrimo (fun s => if s == "Milano" then some 30 else none) "Milano" = 30 := by decide
theorem organico_napoli : organicoCortePrimo "Napoli" = 408 := by decide
theorem organico_bolzano2 : organicoCorteSecondo "Bolzano (2° grado)" = 12 := by decide

end LeanLeggi.Codice.GiustiziaTributaria.Allegati
