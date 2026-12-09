import LeanLeggi.Codice.Iva.TabellaA_Parte2
/-!
# TU IVA (D.Lgs. 10/2026), Tabelle B, C e D

* Tabella B — goods always at the ordinary rate (art. 35 c. 1 e)) and with
  limited deduction (art. 58 c. 1 b)).
* Tabella C — shows and other activities with the special rules of art. 142
  (and art. 10 c. 5).
* Tabella D — works of art, collectors' items and antiques (margin scheme of
  artt. 143 and 148; reduced rate of tabella A, parte III, n. 8)).
-/
namespace LeanLeggi.Codice.Iva.Allegati
open LeanLeggi.Codice

/-! ## Tabella B — Prodotti soggetti a specifiche discipline -/

/-- Fur species listed in tabella B, b). -/
inductive PellicciaB
  | zibellino | ermellino | cincilla | ocelot | leopardo | giaguaro | ghepardo | tigre | pantera
  | zebra | lince | visone | pekan | breitschwanz | martora | lontraSealskin | lontraDiFiume
  | volpeArgentata | volpeBianca | ghiottone | scimmia | scoiattolo | orsoBianco | donnola
  | altra
  deriving DecidableEq, Repr

/-- Origin of a hand-made carpet (tabella B, e)). -/
inductive OrigineTappeto | oriente | estremoOriente | nordAfrica | altra
  deriving DecidableEq, Repr

/-- Goods of tabella B. -/
inductive BeneTabellaB
  /-- @fonte tu_iva tab.B a
  «lavori in platino, esclusi quelli per uso industriale, sanitario e di
  laboratorio; prodotti con parti o guarnizioni di platino, costituenti elemento
  prevalente del prezzo» -/
  | a_platino (prodottoConParti usoIndustrialeSanitarioLaboratorio platinoElementoPrevalentePrezzo : Bool)
  /-- @fonte tu_iva tab.B b
  «pelli da pellicceria, conciate o preparate, anche confezionate in tavole,
  sacchi, mappette, croci o altri simili manufatti, di zibellino, ermellino,
  chincilla', ocelot, leopardo, ... donnola e relative confezioni» -/
  | b_pelliccia (specie : PellicciaB) (conciataOPreparata : Bool)
  /-- @fonte tu_iva tab.B c
  «vini spumanti a denominazione di origine la cui regolamentazione obbliga alla
  preparazione mediante fermentazione naturale in bottiglia» -/
  | c_spumante (denominazioneOrigine fermentazioneBottigliaObbligatoria : Bool)
  /-- @fonte tu_iva tab.B d
  «motocicli per uso privato con motore di cilindrata superiore a 350 centimetri
  cubici» -/
  | d_motociclo (usoPrivato : Bool) (cilindrataCc : Nat)
  /-- @fonte tu_iva tab.B e
  «tappeti e guide fabbricati a mano originari dall'Oriente, dall'Estremo Oriente
  e dal Nord Africa» -/
  | e_tappeto (fattoAMano : Bool) (origine : OrigineTappeto)
  deriving DecidableEq, Repr

/-- Whether a good falls in tabella B (with each letter's conditions). -/
def inTabellaB : BeneTabellaB → Bool
  | .a_platino parti uso prev => if parti then prev else !uso
  | .b_pelliccia s c => s != .altra && c
  | .c_spumante d f => d && f
  | .d_motociclo u cc => u && cc > 350
  | .e_tappeto m o => m && o != .altra

theorem tabB_moto : inTabellaB (.d_motociclo true 351) = true ∧ inTabellaB (.d_motociclo true 350) = false := by decide
theorem tabB_platino_sanitario : inTabellaB (.a_platino false true false) = false := by decide

/-! ## Tabella C — Spettacoli ed altre attivita' -/

/-- Activities of tabella C. -/
inductive AttivitaTabellaC
  /-- @fonte tu_iva tab.C 1
  «Spettacoli cinematografici e misti di cinema e avanspettacolo, comunque ed
  ovunque dati al pubblico anche se in circoli e sale private» -/
  | n1_cinema
  /-- @fonte tu_iva tab.C 2
  «spettacoli sportivi, di ogni genere, ovunque si svolgono» -/
  | n2_sport
  /-- @fonte tu_iva tab.C 3
  «esecuzioni musicali di qualsiasi genere esclusi i concerti vocali e
  strumentali, anche se effettuate in discoteche e sale da ballo qualora
  l'esecuzione di musica dal vivo sia di durata pari o superiore al 50 per cento
  dell'orario complessivo di apertura al pubblico dell'esercizio, escluse quelle
  effettuate a mezzo elettrogrammofoni a gettone o a moneta ...»
  Hours are those of live music and of opening to the public. -/
  | n3_esecuzioneMusicale (concertoVocaleStrumentale aGettone inDiscotecaOSalaBallo : Bool)
      (oreMusicaDalVivo oreApertura : Nat)
  /-- @fonte tu_iva tab.C 3
  «lezioni di ballo collettive; rievocazioni storiche, giostre e manifestazioni
  similari» -/
  | n3_balloRievocazioni
  /-- @fonte tu_iva tab.C 4
  «spettacoli teatrali di qualsiasi tipo, compresi balletto, opere liriche, prosa,
  operetta, commedia musicale, rivista; concerti vocali strumentali, attivita'
  circensi e dello spettacolo viaggiante, spettacoli di burattini, marionette e
  maschere, compresi corsi mascherati e in costume, ovunque tenuti» -/
  | n4_teatroConcertiCirco
  /-- @fonte tu_iva tab.C 5
  «mostre e fiere campionarie; esposizioni scientifiche, artistiche e
  industriali, rassegne cinematografiche riconosciute con decreto del Ministero
  delle finanze ed altre manifestazioni similari» -/
  | n5_mostreFiere (rassegnaCinematografica riconosciutaDM : Bool)
  /-- @fonte tu_iva tab.C 6
  «prestazioni di servizio fornite in locali aperti al pubblico mediante
  radiodiffusioni circolari, trasmesse in forma codificata; la diffusione
  radiotelevisiva, anche a domicilio, con accesso condizionato effettuata in
  forma digitale a mezzo di reti via cavo o via satellite» -/
  | n6_radiodiffusioneCodificata (inLocaliPubbliciCodificata digitaleAccessoCondizionatoCavoSatellite : Bool)
  deriving DecidableEq, Repr

/-- Whether an activity falls in tabella C. -/
def inTabellaC : AttivitaTabellaC → Bool
  | .n3_esecuzioneMusicale conc gett disco live aper =>
      !conc && !gett && (!disco || 2 * live ≥ aper)
  | .n5_mostreFiere rassegna ric => !rassegna || ric
  | .n6_radiodiffusioneCodificata l d => l || d
  | _ => true

theorem tabC_discoteca : inTabellaC (.n3_esecuzioneMusicale false false true 3 6) = true ∧
    inTabellaC (.n3_esecuzioneMusicale false false true 2 6) = false := by decide
theorem tabC_jukebox : inTabellaC (.n3_esecuzioneMusicale false true false 0 0) = false := by decide

/-! ## Tabella D — Oggetti d'arte, d'antiquariato o da collezione -/

/-- Works of art, letter a). -/
inductive OggettoArteD
  /-- pictures, collages, paintings and drawings wholly by hand by the artist,
  other than plans, industrial designs, hand-decorated manufactured articles,
  theatrical scenery (NC 9701) -/
  | quadro (eseguitoInteramenteAMano esclusoPianiManufattiScenari : Bool)
  /-- original engravings, prints, lithographs from plates wholly worked by hand,
  no mechanical or photomechanical process (NC 9702 00 00) -/
  | incisione (matriciLavorateAMano procedimentoMeccanico : Bool)
  /-- original sculptures wholly by the artist; casts limited to eight copies
  controlled by the artist (NC 9703 00 00); more than eight allowed for casts
  before 1 January 1989 in cases set by the Member State -/
  | scultura (eseguitaDallArtista : Bool) (esemplariFusione : Option Nat) (fusioneAnte1989Autorizzata : Bool)
  /-- tapestries (NC 5805 00 00) and wall textiles (NC 6304 00 00) hand-made from
  artists' original designs, at most eight copies -/
  | arazzo (esemplari : Nat)
  /-- unique ceramics wholly by the artist and signed -/
  | ceramica (esemplareUnico firmata : Bool)
  /-- enamels on copper wholly by hand, at most eight numbered copies signed by
  the artist or studio, excluding trinkets and jewellery -/
  | smalto (esemplari : Nat) (numeratiFirmati oreficeria : Bool)
  /-- photographs by the artist, printed by or under him, signed and numbered, at
  most thirty copies -/
  | fotografia (esemplari : Nat) (firmateNumerate : Bool)
  deriving DecidableEq, Repr

def oggettoArteAmmesso : OggettoArteD → Bool
  | .quadro m e => m && e
  | .incisione m p => m && !p
  | .scultura a f e => a && (match f with | none => true | some n => n ≤ 8 || e)
  | .arazzo n => n ≤ 8
  | .ceramica u f => u && f
  | .smalto n nf o => n ≤ 8 && nf && !o
  | .fotografia n f => n ≤ 30 && f

/-- Collectors' items, letter b). -/
inductive OggettoCollezioneD
  /-- stamps, revenue stamps, postmarks, first-day covers, postal stationery,
  used or unused but not current nor to be current (NC 9704 00 00) -/
  | francobolli (aventiCorso : Bool)
  /-- zoological, botanical, mineralogical, anatomical, historical,
  archaeological, palaeontological, ethnographic or numismatic collections and
  pieces (NC 9705 00 00) -/
  | collezioniScientificheStoriche
  deriving DecidableEq, Repr

/-- Objects of tabella D. -/
inductive OggettoTabellaD
  /-- @fonte tu_iva tab.D a
  «"Oggetti d'arte": - quadri «collages» e quadretti simili ... - incisioni,
  stampe e litografie originali ... - opere originali dell'arte statuaria o
  dell'arte scultoria ... - arazzi ... - esemplari unici di ceramica ... - smalti
  su rame ... - fotografie eseguite dell'artista ...» -/
  | a_arte (o : OggettoArteD)
  /-- @fonte tu_iva tab.D b
  «"Oggetti da collezione": - francobolli, marche da bollo, marche postali, buste
  primo giorno di emissione, interi postali e simili, obliterati o non obliterati
  ma non aventi corso ne' destinati ad aver corso (codice NC 9704 00 00); -
  collezioni ed esemplari per collezioni di zoologia, di botanica, ... o
  numismatico (codice NC 9705 00 00)» -/
  | b_collezione (o : OggettoCollezioneD)
  /-- @fonte tu_iva tab.D c
  «"Oggetti di antiquariato": i beni diversi dagli oggetti d'arte e da
  collezione, aventi piu' di cento anni di eta' (codice 9706 00 00).» -/
  | c_antiquariato (etaAnni : Nat)
  deriving DecidableEq, Repr

/-- Whether an object falls in tabella D. -/
def inTabellaD : OggettoTabellaD → Bool
  | .a_arte o => oggettoArteAmmesso o
  | .b_collezione (.francobolli c) => !c
  | .b_collezione .collezioniScientificheStoriche => true
  | .c_antiquariato e => e > 100

/-- Customs code (NC) cited by tabella D for an object, when the table gives
one. -/
def codiceNCTabellaD : OggettoTabellaD → List Nat
  | .a_arte (.quadro ..) => [9701]
  | .a_arte (.incisione ..) => [97020000]
  | .a_arte (.scultura ..) => [97030000]
  | .a_arte (.arazzo ..) => [58050000, 63040000]
  | .a_arte _ => []
  | .b_collezione (.francobolli _) => [97040000]
  | .b_collezione .collezioniScientificheStoriche => [97050000]
  | .c_antiquariato _ => [97060000]

theorem tabD_antiquariato : inTabellaD (.c_antiquariato 101) = true ∧ inTabellaD (.c_antiquariato 100) = false := by decide
theorem tabD_fotografie : inTabellaD (.a_arte (.fotografia 30 true)) = true ∧
    inTabellaD (.a_arte (.fotografia 31 true)) = false := by decide
theorem tabD_scultura_nove : inTabellaD (.a_arte (.scultura true (some 9) false)) = false ∧
    inTabellaD (.a_arte (.scultura true (some 9) true)) = true := by decide

end LeanLeggi.Codice.Iva.Allegati
