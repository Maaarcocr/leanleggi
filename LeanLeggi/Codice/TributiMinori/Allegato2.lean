import LeanLeggi.Codice.TributiMinori.Art024_037
/-!
# TU tributi erariali minori, allegato 2: tariffa dell'imposta sugli intrattenimenti

(ex tariffa allegata al D.P.R. 640/1972, come sostituita dall'art. 22 c. 2
D.Lgs. 60/1999.) Four «punti» with their rates and three notes.

Rates are in basis points (`PuntiBase`, 16 per cento = 1600).

Wired to: art. 24 c. 1 (`intrattenimentoSoggetto`, see `soggettoAllegato2`)
and art. 27 c. 1 (`aliquotaIntrattenimento`, see `aliquotaArt27`).
-/
namespace LeanLeggi.Codice.TributiMinori.Allegati
open LeanLeggi.Codice LeanLeggi.Codice.TributiMinori

/-- The four «punti» of the tariff. -/
inductive PuntoAllegato2 | p1 | p2 | p3 | p4
  deriving DecidableEq, Repr

/-- Devices and activities named in punto 2. -/
inductive AttivitaPunto2
  | bigliardo | elettrogrammofono | bigliardino
  /-- «qualsiasi tipo di apparecchio e congegno a gettone, a moneta o a
  scheda, da divertimento o trattenimento, anche se automatico o
  semiautomatico» -/
  | apparecchioAGettone
  /-- «utilizzazione ludica di strumenti multimediali» -/
  | strumentiMultimediali
  | bowling
  | noleggioGoKart
  deriving DecidableEq, Repr

/-- An activity, described by the features the tariff uses. -/
inductive Intrattenimento
  /-- «Esecuzioni musicali di qualsiasi genere»; `concerto` = «concerti
  musicali vocali e strumentali» (excluded) -/
  | esecuzioneMusicale (concerto : Bool) (minutiMusicaDalVivo minutiApertura : Nat)
  /-- «trattenimenti danzanti anche in discoteche e sale da ballo» -/
  | trattenimentoDanzante (minutiMusicaDalVivo minutiApertura : Nat)
  /-- punto 2; `luogoPubblicoOCircolo` = «installati sia nei luoghi pubblici o
  aperti al pubblico, sia in circoli o associazioni di qualunque specie»;
  `art28ter1` = device of art. 28-ter c. 1 (note 3) -/
  | punto2 (a : AttivitaPunto2) (luogoPubblicoOCircolo : Bool) (art28ter1 : Bool)
  /-- «Ingresso nelle sale da gioco o nei luoghi specificatamente riservati
  all'esercizio delle scommesse» -/
  | ingressoSaleGiocoScommesse
  /-- «Esercizio del gioco nelle case da gioco e negli altri luoghi a cio'
  destinati» -/
  | giocoCaseDaGioco
  /-- any other activity; `analogo` = the punto with which it has, by its
  nature, the greatest analogy, if any (note 1: an input) -/
  | altro (analogo : Option PuntoAllegato2)
  deriving DecidableEq, Repr

/-- «quando l'esecuzione di musica dal vivo sia di durata inferiore al
cinquanta per cento dell'orario complessivo di apertura al pubblico
dell'esercizio». Read as qualifying both the musical performances and the
dance entertainments of punto 1. -/
def musicaDalVivoMinoritaria (minutiMusicaDalVivo minutiApertura : Nat) : Bool :=
  2 * minutiMusicaDalVivo < minutiApertura

/-- @fonte tu_tributi_minori all.2 1
«Esecuzioni musicali di qualsiasi genere, ad esclusione dei concerti
musicali vocali e strumentali, e trattenimenti danzanti anche in discoteche
e sale da ballo quando l'esecuzione di musica dal vivo sia di durata
inferiore al cinquanta per cento dell'orario complessivo di apertura al
pubblico dell'esercizio.» — «16 per cento». -/
def aliquotaPunto1 : PuntiBase := 1600

/-- @fonte tu_tributi_minori all.2 2
«Utilizzazione dei bigliardi, degli elettrogrammofoni, dei bigliardini e di
qualsiasi tipo di apparecchio e congegno a gettone, a moneta o a scheda, da
divertimento o trattenimento …, installati sia nei luoghi pubblici o aperti
al pubblico, sia in circoli o associazioni di qualunque specie; utilizzazione
ludica di strumenti multimediali: gioco del bowling; noleggio go-kart.» —
«8 per cento». -/
def aliquotaPunto2 : PuntiBase := 800

/-- @fonte tu_tributi_minori all.2 3
«Ingresso nelle sale da gioco o nei luoghi specificatamente riservati
all'esercizio delle scommesse.» — «60 per cento». -/
def aliquotaPunto3 : PuntiBase := 6000

/-- @fonte tu_tributi_minori all.2 4
«Esercizio del gioco nelle case da gioco e negli altri luoghi a cio'
destinati.» — «10 per cento». -/
def aliquotaPunto4 : PuntiBase := 1000

/-- @fonte tu_tributi_minori all.2 nota3
«Per l'utilizzazione degli apparecchi da divertimento e intrattenimento di
cui all'articolo 28-ter, comma 1, del presente testo unico l'aliquota e'
fissata al 6 per cento.» -/
def aliquotaNota3 : PuntiBase := 600

/-- Rate of a punto. -/
def aliquotaPunto : PuntoAllegato2 → PuntiBase
  | .p1 => aliquotaPunto1
  | .p2 => aliquotaPunto2
  | .p3 => aliquotaPunto3
  | .p4 => aliquotaPunto4

/-- Punto of the tariff an activity falls in, if any. -/
def puntoDi : Intrattenimento → Option PuntoAllegato2
  | .esecuzioneMusicale concerto live apertura =>
      if !concerto && musicaDalVivoMinoritaria live apertura then some .p1 else none
  | .trattenimentoDanzante live apertura =>
      if musicaDalVivoMinoritaria live apertura then some .p1 else none
  | .punto2 a luogo _ =>
      match a with
      | .bigliardo | .elettrogrammofono | .bigliardino | .apparecchioAGettone =>
          if luogo then some .p2 else none
      | .strumentiMultimediali | .bowling | .noleggioGoKart => some .p2
  | .ingressoSaleGiocoScommesse => some .p3
  | .giocoCaseDaGioco => some .p4
  | .altro analogo => analogo

/-- @fonte tu_tributi_minori all.2 nota1
«Gli intrattenimenti diversi da quelli espressamente indicati nella tariffa,
ma ad essi analoghi, sono soggetti all'imposta stabilita dalla tariffa stessa
per quelli con i quali, per la loro natura, essi hanno maggiore analogia.»
The rate of the tariff for an activity: by its punto (an unlisted activity
takes the punto of greatest analogy), with note 3 for art. 28-ter c. 1
devices. `none` = not in the tariff. -/
def aliquotaAllegato2 (i : Intrattenimento) : Option PuntiBase :=
  match i with
  | .punto2 _ _ true => if (puntoDi i).isSome then some aliquotaNota3 else none
  | _ => (puntoDi i).map aliquotaPunto

/-- A component of a mixed event: its duration and its rate (`none` = not
taxable). -/
structure Componente where
  durata : Nat
  aliquota : Option PuntiBase
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori all.2 nota2
«Per gli intrattenimenti e le altre attivita' soggetti ad imposta organizzati
congiuntamente ad altri non soggetti oppure costituiti da piu' attivita'
soggette a tassazione con differenti aliquote, l'imponibile sara' determinato
con ripartizione forfettaria degli incassi in proporzione alla durata di
ciascuna componente.» Tax on `incassi` split by duration. -/
def impostaRipartita (incassi : Euro) (cs : List Componente) : Euro :=
  let tot : Int := ((cs.map (·.durata)).foldl (· + ·) 0 : Nat)
  if tot == 0 then 0 else
  somma (cs.map fun c => match c.aliquota with
    | some a => applicaPB (incassi * (c.durata : Int) / tot) a
    | none => 0)

/-! ## Wiring -/

/-- @fonte tu_tributi_minori 24 1
Art. 24 c. 1 with the tariff supplied: an activity is taxable when it is in
allegato 2 (directly or by analogy, note 1) and takes place in Italy. -/
def soggettoAllegato2 (i : Intrattenimento) (svoltoInItalia : Bool) : Bool :=
  intrattenimentoSoggetto (aliquotaAllegato2 i).isSome svoltoInItalia

/-- @fonte tu_tributi_minori 27 1
Art. 27 c. 1 with the tariff supplied: the rate in force at the start of the
activity. Allegato 2 is the only tariff in the source, taken as in force from
the start of the time axis. -/
def aliquotaArt27 (i : Intrattenimento) (inizio : Nat) : Option PuntiBase :=
  aliquotaIntrattenimento ((aliquotaAllegato2 i).toList.map ((0 : Nat), ·)) inizio

/-! ## Checks -/

/-- A disco with 2 hours of live music over 6 hours of opening: 16 %. -/
theorem discoteca_16 : aliquotaAllegato2 (.trattenimentoDanzante 120 360) = some 1600 := by decide
/-- With live music for half the opening hours or more, not taxable. -/
theorem discoteca_live : aliquotaAllegato2 (.trattenimentoDanzante 180 360) = none := by decide
/-- A concert is excluded. -/
theorem concerto_escluso : aliquotaAllegato2 (.esecuzioneMusicale true 0 120) = none := by decide
theorem bowling_8 : aliquotaAllegato2 (.punto2 .bowling false false) = some 800 := by decide
theorem apparecchio_28ter : aliquotaAllegato2 (.punto2 .apparecchioAGettone true true) = some 600 := by decide
theorem sala_scommesse_60 : aliquotaArt27 .ingressoSaleGiocoScommesse 5 = some 6000 := by decide
theorem casino_10 : aliquotaAllegato2 .giocoCaseDaGioco = some 1000 := by decide
/-- Note 1: a karaoke evening analogous to punto 1. -/
theorem analogia : aliquotaAllegato2 (.altro (some .p1)) = some 1600 := by decide
/-- Note 2: 1.000 € of takings, 2 hours dancing (16 %) and 2 hours of a
non-taxable activity: 80 €. -/
theorem ripartizione : impostaRipartita 100000 [⟨120, some 1600⟩, ⟨120, none⟩] = 8000 := by decide
theorem soggetto_estero : soggettoAllegato2 .giocoCaseDaGioco false = false := by decide

end LeanLeggi.Codice.TributiMinori.Allegati
