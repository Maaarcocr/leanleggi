import LeanLeggi.Codice.Registro.Art044_070
/-!
# TU imposta di registro (D.Lgs. 123/2025) — Allegato 1: tariffa, parti I e II

The tariff of the imposta di registro. Parte I lists the acts subject to
registration «in termine fisso», parte II those subject «solo in caso d'uso»
(the tabella of acts with no obligation is in `Allegato1Tabella.lean`).

Every tariff entry is a constructor of `VoceTariffa1`; `misura?` gives the
measure the tariff sets (a rate on the base or a fixed amount), `minimo` the
floor it sets, `parte` the part it belongs to. Entries that say «le stesse
imposte … dei corrispondenti atti» carry the corresponding entry. The notes
are functions next to their article. Money is in euro cents.

At the end, the wrappers apply the tariff to the articles that take it as a
parameter (TU artt. 1, 5, 35, 44, 45, 32, 33).
-/
namespace LeanLeggi.Codice.Registro.Allegati
open LeanLeggi.Codice LeanLeggi.Codice.Registro

/-- Whole euro to cents. -/
def euro (n : Int) : Euro := n * 100

/-- The fixed measure of tariff parte I art. 12 (euro 200,00), which is the
«misura fissa» the articles refer to. -/
def fissa200 : Euro := euro 200

/-! ## Parte I, art. 1 — Trasferimenti immobiliari -/

/-- What a transfer under parte I art. 1 is about. -/
inductive OggettoArt1
  /-- a casa di abitazione; `a1a8a9` = in cadastral category A1, A8 or A9 -/
  | casaAbitazione (a1a8a9 : Bool)
  /-- terreni agricoli e relative pertinenze -/
  | terrenoAgricolo
  /-- any other immovable or real right of enjoyment on it -/
  | altroImmobile
  deriving DecidableEq, Repr

/-- The «prima casa» conditions of nota I to parte I art. 1, as facts. -/
structure CondizioniNotaI where
  /-- a) the property is in the comune where the buyer resides -/
  residenzaNelComune : Bool := false
  /-- a) the buyer will establish residence there within eighteen months and
  declares it in the deed («a pena di decadenza») -/
  residenzaEntro18MesiDichiarata : Bool := false
  /-- a) the comune is the one where the buyer carries on his activity -/
  attivitaNelComune : Bool := false
  /-- a) buyer moved abroad for work and the property is in the comune of
  birth or of residence/activity before moving -/
  emigratoComuneNascitaOPrecedente : Bool := false
  /-- a) years of residence or activity in Italy of the emigrated buyer -/
  anniInItalia : Nat := 0
  /-- nota I c. 9: permanent personnel of the armed forces or police -/
  forzeArmatePolizia : Bool := false
  /-- b) declares in the deed not to own (alone or in community with the
  spouse) another house in the comune -/
  dichiaraNessunaCasaNelComune : Bool := false
  /-- c) declares in the deed not to own anywhere in Italy, even in shares,
  another house bought with the listed reliefs -/
  dichiaraNessunaCasaAgevolata : Bool := false
  /-- nota I c. 5: c) fails only because of a house bought with the reliefs,
  which is to be sold within two years (a) and b) hold ignoring it) -/
  casaAgevolataDaAlienare : Bool := false
  deriving DecidableEq, Repr

/-- Condition a) of nota I c. 1, with the c. 9 waiver. -/
def condizioneA (c : CondizioniNotaI) : Bool :=
  c.forzeArmatePolizia || c.residenzaNelComune || c.residenzaEntro18MesiDichiarata
    || c.attivitaNelComune || (c.emigratoComuneNascitaOPrecedente && decide (c.anniInItalia ≥ 5))

/-- @fonte tu_registro all.1 I.1.notaI.1
«Ai fini dell'applicazione dell'aliquota del 2 per cento … devono ricorrere le
seguenti condizioni: a) che l'immobile sia ubicato nel territorio del comune in
cui l'acquirente ha o stabilisca entro diciotto mesi dall'acquisto la propria
residenza o … in quello in cui l'acquirente svolge la propria attivita' ovvero,
se l'acquirente si e' trasferito all'estero per ragioni di lavoro e abbia
risieduto o svolto la propria attivita' in Italia per almeno cinque anni, nel
comune di nascita o in quello in cui aveva la residenza …; b) … di non essere
titolare esclusivo o in comunione con il coniuge … di altra casa di abitazione
nel territorio del comune …; c) … di non essere titolare, neppure per quote …
su tutto il territorio nazionale … su altra casa di abitazione acquistata …
con le agevolazioni». (The c. 5 alternative to c) is `casaAgevolataDaAlienare`.) -/
def condizioniNotaI (c : CondizioniNotaI) : Bool :=
  condizioneA c && c.dichiaraNessunaCasaNelComune
    && (c.dichiaraNessunaCasaAgevolata || c.casaAgevolataDaAlienare)

/-- Where the nota I declarations may be made. -/
inductive SedeDichiarazione | attoDiAcquisto | contrattoPreliminare
    | dichiarazioneSuccessione | attoDiDonazione
  deriving DecidableEq, Repr

/-- @fonte tu_registro all.1 I.1.notaI.2
«In caso di cessioni soggette ad imposta sul valore aggiunto le dichiarazioni
… possono essere effettuate, oltre che nell'atto di acquisto, anche in sede di
contratto preliminare.» -/
def sedeAmmessaAcquisto (cessioneIva : Bool) : SedeDichiarazione → Bool
  | .attoDiAcquisto => true
  | .contrattoPreliminare => cessioneIva
  | _ => false

/-- Cadastral categories of a pertinenza. -/
inductive CategoriaPertinenza | C2 | C6 | C7 | altra
  deriving DecidableEq, Repr

/-- @fonte tu_registro all.1 I.1.notaI.3
The relief extends to the pertinenze, even bought by separate act; «Sono
ricomprese tra le pertinenze, limitatamente a una, per ciascuna categoria, le
unita' immobiliari classificate o classificabili nelle categorie catastali
C/2, C/6 e C/7, che siano destinate a servizio della casa». Returns, for the
pertinenze bought (in order), whether each gets the relief. -/
def pertinenzeAgevolate (condizioni : Bool) (ps : List CategoriaPertinenza) : List Bool :=
  go [] ps
where
  go (usate : List CategoriaPertinenza) : List CategoriaPertinenza → List Bool
    | [] => []
    | p :: ps =>
        let ok := condizioni && p != .altra && !usate.contains p
        ok :: go (if ok then p :: usate else usate) ps

/-- @fonte tu_registro all.1 I.1.notaI.4
On a false declaration, or a transfer of the house before five years from the
purchase, the ordinary registro, ipotecaria and catastale taxes are due, plus
the sanction of TU sanzioni art. 44-bis c. 1 and default interest (art. 56
c. 4); for IVA sales the office recovers the rate difference. «Le predette
disposizioni non si applicano nel caso in cui il contribuente, entro un anno
dall'alienazione …, proceda all'acquisto di altro immobile da adibire a
propria abitazione principale.» -/
def decadenzaPrimaCasa (mendace trasferitoEntroCinqueAnni riacquistoEntroUnAnno : Bool) : Bool :=
  mendace || (trasferitoEntroCinqueAnni && !riacquistoEntroUnAnno)

/-- Amount recovered on decadenza (nota I c. 4): difference between the tax at
the ordinary rate and the relieved one, plus sanction and interest. -/
def recuperoDecadenza (impostaOrdinaria impostaAgevolata sanzione interessi : Euro) : Euro :=
  (impostaOrdinaria - impostaAgevolata) + sanzione + interessi

/-- @fonte tu_registro all.1 I.1.notaI.5
The 2 % rate applies also when c) is not met but a) and b) are met ignoring
the house bought with the reliefs, «a condizione che quest'ultimo immobile sia
alienato entro due anni dalla data dell'atto. In mancanza di detta
alienazione … si applica quanto previsto dal comma 4.» Returns whether the
c. 4 consequences follow. -/
def decadenzaMancataAlienazione (c : CondizioniNotaI) (alienataEntroDueAnni : Bool) : Bool :=
  c.casaAgevolataDaAlienare && !c.dichiaraNessunaCasaAgevolata && !alienataEntroDueAnni

/-- @fonte tu_registro all.1 I.1.notaI.6
«Le dichiarazioni di cui al comma 1, lettere a), b) e c), sono rese
dall'interessato nella dichiarazione di successione o nell'atto di donazione.
Nel caso di decadenza dal beneficio o di dichiarazione mendace, si applicano
le sanzioni previste dal comma 4.» -/
def sedeAmmessaSuccessioneDonazione : SedeDichiarazione → Bool
  | .dichiarazioneSuccessione => true
  | .attoDiDonazione => true
  | _ => false

/-- @fonte tu_registro all.1 I.1.notaI.7
Who, within one year from selling a house bought with the prima casa rate,
acquires another house (not A1, A8, A9) meeting a), b), c) gets «un credito
d'imposta fino a concorrenza dell'imposta di registro o dell'imposta sul
valore aggiunto corrisposta in relazione al precedente acquisto agevolato»;
it «non puo' essere superiore … all'imposta … dovuta per l'acquisto agevolato
della nuova casa». -/
def creditoPrimaCasa (riacquistoEntroUnAnno condizioni nuovaA1A8A9 : Bool)
    (impostaPrecedente impostaNuova : Euro) : Euro :=
  if riacquistoEntroUnAnno && condizioni && !nuovaA1A8A9 then min impostaPrecedente impostaNuova else 0

/-- Uses of the nota I credit. -/
inductive UsoCredito
  | registroNuovoAcquisto | impostePosteriori | irpef | compensazione | rimborso
  deriving DecidableEq, Repr

/-- @fonte tu_registro all.1 I.1.notaI.8
The credit can reduce the registro tax on the new purchase, or, «per l'intero
importo», the registro, ipotecaria, catastale, succession and gift taxes on
later acts, or IRPEF of the next return, or be set off; «Il credito d'imposta
in ogni caso non da' luogo a rimborsi.» -/
def usoCreditoAmmesso : UsoCredito → Bool
  | .rimborso => false
  | _ => true

/-- @fonte tu_registro all.1 I.1.notaI.9
For housing bought by permanent personnel of the armed forces and police
«non e' richiesta la condizione della residenza nel comune ove sorge l'unita'
abitativa, prevista dal comma 1, lettera a)» (`forzeArmatePolizia`). -/
theorem notaI9_forzeArmate (c : CondizioniNotaI) :
    condizioneA { c with forzeArmatePolizia := true } = true := by
  simp [condizioneA]

/-- Facts for parte I art. 1. -/
structure FattiArt1 where
  oggetto : OggettoArt1
  condizioni : CondizioniNotaI := {}
  /-- transferee is a coltivatore diretto or IAP enrolled in the social
  security scheme -/
  coltivatoreDirettoOIAP : Bool := false
  deriving DecidableEq, Repr

/-- @fonte tu_registro all.1 I.1.1
«Atti traslativi a titolo oneroso della proprieta' di beni immobili in genere
e atti traslativi o costitutivi di diritti reali immobiliari di godimento …:
9 per cento; se il trasferimento ha per oggetto case di abitazione, ad
eccezione di quelle di categoria catastale A1, A8 e A9, ove ricorrano le
condizioni di cui alla nota I: 2 per cento; se il trasferimento ha per oggetto
terreni agricoli … a favore di soggetti diversi dai coltivatori diretti e dagli
imprenditori agricoli professionali, iscritti nella relativa gestione
previdenziale e assistenziale: 15 per cento». -/
def aliquotaI_1 (f : FattiArt1) : Aliquota :=
  match f.oggetto with
  | .casaAbitazione false => if condizioniNotaI f.condizioni then (2, 100) else (9, 100)
  | .casaAbitazione true => (9, 100)
  | .terrenoAgricolo => if f.coltivatoreDirettoOIAP then (9, 100) else (15, 100)
  | .altroImmobile => (9, 100)

/-- @fonte tu_registro all.1 I.1.2
«Nei casi di cui al comma 1, l'imposta, comunque, non puo' essere inferiore a
1.000 euro.» -/
def minimoI_1 : Euro := euro 1000

/-- Taxes connected to a parte I art. 1 act. -/
inductive TributoConnesso | bollo | tasseIpotecarieCatastali | ipotecaria | catastale
  deriving DecidableEq, Repr

/-- @fonte tu_registro all.1 I.1.3
Art. 1 acts and the formalities directly following them for the cadastre and
the real-estate registers «sono esenti dall'imposta di bollo, dalle tasse per
i servizi ipotecari e catastali … e sono soggetti a ciascuna delle imposte
ipotecaria e catastale nella misura fissa di euro 50». -/
def connessiI_1 : TributoConnesso → Misura
  | .bollo => .nonDovuta
  | .tasseIpotecarieCatastali => .nonDovuta
  | .ipotecaria => .fissa (euro 50)
  | .catastale => .fissa (euro 50)

/-! ## Parte I, artt. 2–3 -/

/-- @fonte tu_registro all.1 I.2.1
«Atti di cui all'articolo 1, comma 1 relativi a beni diversi da quelli
indicati nello stesso articolo e nel successivo articolo 7: 3 per cento; se il
trasferimento avviene a favore dello Stato, ovvero a favore di enti pubblici
territoriali, o consorzi costituiti esclusivamente tra gli stessi, ovvero a
favore di comunita' montane: euro 200,00». -/
def misuraI_2_1 (aFavoreStatoEnti : Bool) : Misura :=
  if aFavoreStatoEnti then .fissa (euro 200) else .proporzionale (3, 100)

/-- @fonte tu_registro all.1 I.2.2
«Contratti di associazione in partecipazione con apporto di beni diversi da
quelli indicati nell'articolo 1 e nel successivo articolo 7: euro 200,00». -/
def misuraI_2_2 : Misura := .fissa (euro 200)

/-- @fonte tu_registro all.1 I.2.3
«Trasferimenti coattivi di beni mobili non registrati: euro 10,00». -/
def misuraI_2_3 : Misura := .fissa (euro 10)

/-- @fonte tu_registro all.1 I.3.1
«Atti di natura dichiarativa relativi a beni o rapporti di qualsiasi natura,
salvo il successivo articolo 7: 1 per cento». -/
def misuraI_3 : Misura := .proporzionale (1, 100)

/-! ## Parte I, art. 7 — Unità da diporto -/

/-- A pleasure craft, with its length overall in centimetres. -/
inductive UnitaDiporto
  | natante (lunghezzaCm : Nat)
  | imbarcazione (lunghezzaCm : Nat)
  | nave
  deriving DecidableEq, Repr

/-- @fonte tu_registro all.1 I.7.1.a.1.a
@fonte tu_registro all.1 I.7.1.a.1.b
@fonte tu_registro all.1 I.7.1.a.2.a
@fonte tu_registro all.1 I.7.1.a.2.b
@fonte tu_registro all.1 I.7.1.a.2.c
@fonte tu_registro all.1 I.7.1.a.2.d
@fonte tu_registro all.1 I.7.1.a.3
«Atti di natura traslativa o dichiarativa aventi per oggetto: a) unita' da
diporto: 1) natanti: a) fino a sei metri di lunghezza fuori tutto euro 71,00;
b) oltre sei metri … euro 142,00; 2) imbarcazioni: a) fino a otto metri …
euro 404,00; b) fino a dodici metri … euro 607,00; c) fino a diciotto metri …
euro 809,00; d) oltre diciotto metri … euro 1.011,00; 3) navi euro
5.055,00». -/
def importoI_7 : UnitaDiporto → Euro
  | .natante l => if l ≤ 600 then euro 71 else euro 142
  | .imbarcazione l =>
      if l ≤ 800 then euro 404 else if l ≤ 1200 then euro 607
      else if l ≤ 1800 then euro 809 else euro 1011
  | .nave => euro 5055

/-! ## Parte I, art. 4 — Atti societari -/

/-- The cases of parte I art. 4 c. 1 a) (costituzione e aumento del capitale o
patrimonio). -/
inductive ConferimentoA
  /-- 1) immovables or real rights of enjoyment on them, save n. 2) -/
  | n1 (f : FattiArt1)
  /-- 2) buildings specifically for commercial, artistic or professional
  activity (or areas for building them), «sempreche' i fabbricati siano
  ultimati entro cinque anni dal conferimento e presentino le indicate
  caratteristiche» (`condizioniRispettate`); when they are not, the
  contribution falls back to n. 1) («salvo il successivo n. 2)»), the art. 1
  rates on the facts `f` -/
  | n2 (condizioniRispettate : Bool) (f : FattiArt1)
  /-- 3) businesses, business branches, professional complexes -/
  | n3
  /-- 4) pleasure craft -/
  | n4 (u : UnitaDiporto)
  /-- 5) money, movables (not tabella art. 12 vehicles), other rights -/
  | n5
  /-- 6) conversion of bonds into shares or capitalization of reserves -/
  | n6
  deriving DecidableEq, Repr

/-- @fonte tu_registro all.1 I.4.1.a.1
@fonte tu_registro all.1 I.4.1.a.2
@fonte tu_registro all.1 I.4.1.a.3
@fonte tu_registro all.1 I.4.1.a.4
@fonte tu_registro all.1 I.4.1.a.5
@fonte tu_registro all.1 I.4.1.a.6
Art. 4 c. 1 a), «costituzione e aumento del capitale o patrimonio»: 1)
immovables «le stesse aliquote di cui all'articolo 1»; 2) buildings
«destinati specificamente all'esercizio di attivita' commerciali …» «4 per
cento»; 3) businesses «euro 200,00»; 4) pleasure craft «le stesse imposte di
cui al successivo articolo 7»; 5) money, movables and other rights «euro
200,00»; 6) conversion of bonds or capitalization of reserves «euro 200,00».
(Only the rates of art. 1 are recalled, not its c. 2 floor.) -/
def misuraConferimento : ConferimentoA → Misura
  | .n1 f => .proporzionale (aliquotaI_1 f)
  | .n2 ok f => if ok then .proporzionale (4, 100) else .proporzionale (aliquotaI_1 f)
  | .n3 => .fissa (euro 200)
  | .n4 u => .fissa (importoI_7 u)
  | .n5 => .fissa (euro 200)
  | .n6 => .fissa (euro 200)

/-- @fonte tu_registro all.1 I.4.notaI
«La proprieta' e i diritti reali su immobili o unita' da diporto si intendono
conferiti alla data dell'atto che comporta il loro trasferimento o la loro
costituzione.» -/
def dataConferimento (dataAtto : Giorno) : Giorno := dataAtto

/-- @fonte tu_registro all.1 I.4.notaIV
«Gli atti di cui alla lettera a) sono soggetti all'imposta nella misura fissa
di euro 200,00 se la societa' destinataria del conferimento ha la sede legale
o amministrativa in altro Stato membro dell'Unione europea.» -/
def misuraI_4_a (c : ConferimentoA) (sedeAltroStatoUE : Bool) : Misura :=
  if sedeAltroStatoUE then .fissa (euro 200) else misuraConferimento c

/-- Lease objects, parte I art. 5 c. 1. -/
inductive OggettoLocazione
  | fondoRustico
  /-- immobili strumentali of TU IVA art. 37 c. 1 h) -/
  | immobileStrumentale
  | altro
  deriving DecidableEq, Repr

/-! ## The entries of the tariff -/

/-- One entry of tariff parti I and II of allegato 1. -/
inductive VoceTariffa1
  | I_1 (f : FattiArt1)
  | I_2_1 (aFavoreStatoEnti : Bool)
  | I_2_2
  | I_2_3
  | I_3
  /-- art. 4 c. 1 a) (`sedeAltroStatoUE`: nota IV) -/
  | I_4_a (c : ConferimentoA) (sedeAltroStatoUE : Bool)
  | I_4_b
  | I_4_c
  | I_4_d1
  /-- d) 2): assignment to members «in ogni altro caso»: the a) case of what
  is assigned -/
  | I_4_d2 (c : ConferimentoA)
  /-- e) (registered within one year of the opening of the succession, nota II) -/
  | I_4_e
  | I_4_f
  | I_4_g
  | I_4_h
  | I_5_1 (o : OggettoLocazione)
  | I_5_2
  | I_5_3
  | I_5_4
  | I_6
  | I_7 (u : UnitaDiporto)
  | I_8_1_a (corrispondente : VoceTariffa1)
  | I_8_1_b
  | I_8_1_c
  | I_8_1_d
  | I_8_1_e
  | I_8_1_f
  | I_8_2
  | I_9
  | I_10
  | I_11
  | I_12
  | I_14
  | II_1_a (corrispondente : VoceTariffa1)
  | II_1_b
  | II_2_1
  | II_2_2 (corrispondenteArt8 : VoceTariffa1)
  | II_3
  | II_4
  | II_5
  | II_6
  | II_7
  | II_8
  | II_9
  | II_10
  | II_11
  | II_12_a
  | II_12_b (corrispondente : VoceTariffa1)
  deriving Repr

/-- The measure the tariff sets for an entry; `none` when the tariff states
none (parte II art. 3). -/
def misura? : VoceTariffa1 → Option Misura
  | .I_1 f => some (.proporzionale (aliquotaI_1 f))
  | .I_2_1 s => some (misuraI_2_1 s)
  | .I_2_2 => some misuraI_2_2
  | .I_2_3 => some misuraI_2_3
  | .I_3 => some misuraI_3
  | .I_4_a c s => some (misuraI_4_a c s)
  | .I_4_b | .I_4_c | .I_4_d1 | .I_4_e | .I_4_f | .I_4_g | .I_4_h => some (.fissa (euro 200))
  | .I_4_d2 c => some (misuraConferimento c)
  | .I_5_1 .fondoRustico => some (.proporzionale (5, 1000))
  | .I_5_1 .immobileStrumentale => some (.proporzionale (1, 100))
  | .I_5_1 .altro => some (.proporzionale (2, 100))
  | .I_5_2 => some (.proporzionale (2, 100))
  | .I_5_3 => some (.proporzionale (5, 1000))
  | .I_5_4 => some (.fissa (euro 200))
  | .I_6 => some (.proporzionale (5, 1000))
  | .I_7 u => some (.fissa (importoI_7 u))
  | .I_8_1_a c => misura? c
  | .I_8_1_b => some (.proporzionale (3, 100))
  | .I_8_1_c => some (.proporzionale (1, 100))
  | .I_8_1_d | .I_8_1_e | .I_8_1_f => some (.fissa (euro 200))
  | .I_8_2 => some (.proporzionale (3, 100))
  | .I_9 => some (.proporzionale (4, 100))
  | .I_10 => some (.proporzionale (3, 100))
  | .I_11 | .I_12 | .I_14 => some (.fissa (euro 200))
  | .II_1_a c => misura? c
  | .II_1_b => some (.fissa (euro 200))
  | .II_2_1 => some (.fissa (euro 200))
  | .II_2_2 c => misura? c
  | .II_3 => none
  | .II_4 | .II_5 | .II_7 | .II_8 | .II_9 | .II_10 | .II_11 => some (.fissa (euro 200))
  | .II_6 => some (.proporzionale (5, 1000))
  | .II_12_a => some (.fissa (euro 200))
  | .II_12_b c => misura? c

/-- The floor the tariff sets for an entry (art. 1 c. 2; art. 5 nota II). -/
def minimo : VoceTariffa1 → Euro
  | .I_1 _ => minimoI_1
  | .I_5_1 _ => euro 67
  | .I_8_1_a c => minimo c
  | .II_1_a c => minimo c
  | .II_2_2 c => minimo c
  | .II_12_b c => minimo c
  | _ => 0

/-- The part of the tariff an entry belongs to. -/
def parte : VoceTariffa1 → ParteTariffa
  | .II_1_a _ | .II_1_b | .II_2_1 | .II_2_2 _ | .II_3 | .II_4 | .II_5 | .II_6 | .II_7
  | .II_8 | .II_9 | .II_10 | .II_11 | .II_12_a | .II_12_b _ => .parteII
  | _ => .parteI

/-- Tax on an entry and base, before the TU art. 45 rounding: the tariff
measure, never below the tariff floor. -/
def impostaTariffa (v : VoceTariffa1) (base : Euro) : Option Euro :=
  (misura? v).map fun m => max (importoMisura base m) (minimo v)

/-- Entries of parte I artt. 5 and 7, which TU art. 45 c. 2 excludes from the
art. 12 floor. -/
def articoloI5o7 : VoceTariffa1 → Bool
  | .I_5_1 _ | .I_5_2 | .I_5_3 | .I_5_4 | .I_7 _ => true
  | _ => false

/-! ### The entries, item by item -/

/-- @fonte tu_registro all.1 I.4.1.b
@fonte tu_registro all.1 I.4.1.c
@fonte tu_registro all.1 I.4.1.d.1
@fonte tu_registro all.1 I.4.1.e
@fonte tu_registro all.1 I.4.1.f
@fonte tu_registro all.1 I.4.1.g
@fonte tu_registro all.1 I.4.1.h
Art. 4 c. 1: b) «fusione tra societa', scissione delle stesse, conferimento di
aziende …; operazioni straordinarie di cui all'articolo 178 del testo unico …
imposte sui redditi»; c) «altre modifiche statutarie, comprese le
trasformazioni e le proroghe»; d) 1) assignments to members «se soggette
all'imposta sul valore aggiunto o aventi per oggetto utili in denaro»; e)
«regolarizzazione di societa' di fatto, derivanti da comunione ereditaria di
azienda …»; f) «operazioni di societa' ed enti esteri di cui all'articolo 4
del testo unico»; g) «atti propri dei gruppi europei di interesse economico»;
h) «fusioni effettuate tra i confidi»: each «euro 200,00». -/
theorem misureI_4_fisse :
    [VoceTariffa1.I_4_b, .I_4_c, .I_4_d1, .I_4_e, .I_4_f, .I_4_g, .I_4_h].all
      (fun v => match misura? v with | some (.fissa 20000) => true | _ => false) = true := by
  decide

/-- @fonte tu_registro all.1 I.4.1.d.2
Assignment to members «in ogni altro caso: le stesse aliquote di cui alla
lettera a)». -/
theorem misuraI_4_d2 (c : ConferimentoA) :
    misura? (.I_4_d2 c) = some (misuraConferimento c) := rfl

/-- @fonte tu_registro all.1 I.4.notaII
«L'imposta di cui alla lettera e) si applica se l'atto di regolarizzazione e'
registrato entro un anno dall'apertura della successione. In ogni altro caso
… l'imposta si applica a norma dell'articolo 26 del testo unico» (`none`:
the enunciation rule of TU art. 26 governs). -/
def voceRegolarizzazione (registratoEntroUnAnno : Bool) : Option VoceTariffa1 :=
  if registratoEntroUnAnno then some .I_4_e else none

/-- @fonte tu_registro all.1 I.4.notaV
«Per gli atti propri dei gruppi europei di interesse economico contemplati al
comma 1, lettera a), numero 4), si applicano le imposte ivi previste.» As
written, the GEIE acts get the measures of a) 4) (pleasure craft, art. 7);
see `AnomalieAllegati` for the clash with lettera g). -/
def voceGEIENotaV (u : UnitaDiporto) : VoceTariffa1 := .I_4_a (.n4 u) false

/-- @fonte tu_registro all.1 I.4.notaVI
GEIE transfers of immovables or real rights on them, «di cui al comma 1,
lettera g), scontano l'imposta ipotecaria e l'imposta catastale in misura
fissa» (euro 200, the fixed measure of allegato 2 and TU art. 79 c. 2). -/
def ipoCatastaliGEIE : Misura × Misura := (.fissa (euro 200), .fissa (euro 200))

/-- @fonte tu_registro all.1 I.5.1.a
@fonte tu_registro all.1 I.5.1.b
@fonte tu_registro all.1 I.5.1.c
@fonte tu_registro all.1 I.5.2
@fonte tu_registro all.1 I.5.3
@fonte tu_registro all.1 I.5.4
«Locazione e affitti di beni immobili: a) quando hanno per oggetto fondi
rustici 0,50 per cento; b) quando hanno per oggetto immobili strumentali,
ancorche' assoggettati all'imposta sul valore aggiunto, di cui all'articolo
37, comma 1, lettera h), del testo unico … IVA 1 per cento; c) in ogni altro
caso 2 per cento. 2. Concessioni su beni demaniali, cessioni e surrogazioni
relative 2 per cento. 3. Concessioni di diritti d'acqua a tempo determinato
… 0,50 per cento. 4. Contratti di comodato di beni immobili euro 200,00». -/
theorem misureI_5 :
    misura? (.I_5_1 .fondoRustico) = some (.proporzionale (5, 1000))
    ∧ misura? (.I_5_1 .immobileStrumentale) = some (.proporzionale (1, 100))
    ∧ misura? (.I_5_1 .altro) = some (.proporzionale (2, 100))
    ∧ misura? .I_5_2 = some (.proporzionale (2, 100))
    ∧ misura? .I_5_3 = some (.proporzionale (5, 1000))
    ∧ misura? .I_5_4 = some (.fissa 20000) := by decide

/-- @fonte tu_registro all.1 I.5.notaI
«Per i contratti di locazione e sublocazione di immobili urbani di durata
pluriennale, l'imposta, se corrisposta per l'intera durata del contratto, si
riduce di una percentuale pari alla meta' del tasso di interesse legale
moltiplicato per il numero delle annualita'; la cessione senza corrispettivo
degli stessi contratti e' assoggettata all'imposta nella misura fissa di euro
67,00.» -/
def impostaLocazioneAnticipata (impostaIntera : Euro) (saggioLegale : Aliquota) (annualita : Nat) : Euro :=
  impostaIntera - impostaIntera * saggioLegale.1 * annualita / (2 * saggioLegale.2)

def impostaCessioneGratuitaLocazione : Euro := euro 67

/-- @fonte tu_registro all.1 I.5.notaII
«In ogni caso, l'ammontare dell'imposta, per le locazioni e gli affitti di
beni immobili, non puo' essere inferiore alla misura fissa di euro 67,00.» -/
theorem minimoLocazioni (o : OggettoLocazione) : minimo (.I_5_1 o) = 6700 := rfl

/-- @fonte tu_registro all.1 I.5.notaIII
For the denuncia of rural leases of TU art. 21 c. 4, «l'aliquota si applica
sulla somma dei corrispettivi pattuiti per i singoli contratti. In ogni caso,
l'ammontare dell'imposta dovuta per la denuncia non puo' essere inferiore alla
misura fissa di euro 67,00.» -/
def impostaDenunciaFondiRustici (corrispettivi : List Euro) : Euro :=
  max (applica corrispettivi.sum (5, 1000)) (euro 67)

/-- @fonte tu_registro all.1 I.6.1
«Cessioni di crediti, compensazioni e remissioni di debiti, quietanze, tranne
quelle rilasciate mediante scrittura privata non autenticata; garanzie reali e
personali a favore di terzi, se non richieste dalla legge: 0,50 per cento». -/
theorem misuraI_6 : misura? .I_6 = some (.proporzionale (5, 1000)) := rfl

/-- @fonte tu_registro all.1 I.6.notaI
«Le garanzie personali prestate in solido da piu' soggetti danno luogo
all'applicazione di una sola imposta, salva l'applicazione dell'imposta fissa
per quelle non contestuali.» One proportional tax for the joint guarantee,
the fixed tax for each later, non-contextual act. -/
def impostaGaranzieSolidali (garantito : Euro) (attiNonContestuali : Nat) : Euro :=
  applica garantito (5, 1000) + fissa200 * attiNonContestuali

/-- @fonte tu_registro all.1 I.8.1.a
@fonte tu_registro all.1 I.8.1.b
@fonte tu_registro all.1 I.8.1.c
@fonte tu_registro all.1 I.8.1.d
@fonte tu_registro all.1 I.8.1.e
@fonte tu_registro all.1 I.8.1.f
@fonte tu_registro all.1 I.8.2
Judicial acts defining a civil case (also partially): a) transferring or
creating real rights «le stesse imposte stabilite per i corrispondenti atti»;
b) «recanti condanna al pagamento di somme o valori …» 3 per cento; c) «di
accertamento di diritti a contenuto patrimoniale» 1 per cento; d) «non recanti
trasferimento, condanna o accertamento …» euro 200,00; e) declaring nullity,
annulment or termination euro 200,00; f) «di omologazione» euro 200,00. 2.
Consiglio di Stato and TAR acts ordering payment of sums other than costs: 3
per cento. -/
theorem misureI_8 (c : VoceTariffa1) :
    misura? (.I_8_1_a c) = misura? c
    ∧ misura? .I_8_1_b = some (.proporzionale (3, 100))
    ∧ misura? .I_8_1_c = some (.proporzionale (1, 100))
    ∧ misura? .I_8_1_d = some (.fissa 20000)
    ∧ misura? .I_8_1_e = some (.fissa 20000)
    ∧ misura? .I_8_1_f = some (.fissa 20000)
    ∧ misura? .I_8_2 = some (.proporzionale (3, 100)) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- @fonte tu_registro all.1 I.8.notaI
«I decreti ingiuntivi emessi in sostituzione di quelli divenuti inefficaci ai
sensi dell'articolo 644 del codice di procedura civile sono soggetti
all'imposta in misura fissa.» -/
def voceDecretoIngiuntivo (sostitutivoArt644 : Bool) (ordinaria : VoceTariffa1) : VoceTariffa1 :=
  if sostitutivoArt644 then .I_12 else ordinaria

/-- @fonte tu_registro all.1 I.8.notaII
Acts under c. 1 b) and c. 2 «non sono soggetti all'imposta proporzionale per
la parte in cui dispongono il pagamento di corrispettivi o prestazioni
soggetti all'imposta sul valore aggiunto ai sensi dell'articolo 44». Base of
the proportional tax. -/
def baseCondanna (condanna parteIva : Euro) : Euro := max 0 (condanna - parteIva)

/-- @fonte tu_registro all.1 I.8.notaIII
«I provvedimenti che accertano l'acquisto per usucapione della proprieta' di
beni immobili o di diritti reali di godimento … sono soggette all'imposta
secondo le disposizioni di cui alla presente tariffa, parte I, articolo 1.» -/
def voceUsucapione (f : FattiArt1) : VoceTariffa1 := .I_1 f

/-- @fonte tu_registro all.1 I.8.notaIV
«I processi verbali di conciliazione di valore non superiore a euro 51.646
sono esenti dall'imposta di registro.» -/
def conciliazioneEsente (valore : Euro) : Bool := decide (valore ≤ euro 51646)

/-- @fonte tu_registro all.1 I.8.notaV
«I provvedimenti della Corte di Cassazione sono esenti dall'obbligo della
registrazione.» -/
def obbligoCassazione : Obbligo := .nessuno

/-- @fonte tu_registro all.1 I.8.notaVI
Measures under art. 148 c.c. between parents and children «sono esenti
dall'imposta di registro. Agli stessi non si applica la previsione di cui al
comma 1, lettera b).» Returns the tax (none due). -/
def impostaProvvedimentoArt148 (_condanna : Euro) : Euro := 0

/-- @fonte tu_registro all.1 I.8.notaVII
Decisions on objections to the statement of liabilities in liquidazione
giudiziale ascertaining IVA credits «sono soggette all'imposta di registro in
misura fissa. Alle stesse non si applica la previsione di cui al comma 1,
lettera c).» -/
def voceOpposizioneStatoPassivo (creditiIva : Bool) : VoceTariffa1 :=
  if creditiIva then .I_12 else .I_8_1_c

/-- @fonte tu_registro all.1 I.9.1
Assignments by the users of finance leases of business immovables (TU IVA art.
37 c. 1 l)), even to be built and even if subject to IVA: «4 per cento». -/
theorem misuraI_9 : misura? .I_9 = some (.proporzionale (4, 100)) := rfl

/-- @fonte tu_registro all.1 I.9.notaI
«l'imposta si applica sul corrispettivo pattuito per la cessione aumentato
della quota capitale compresa nei canoni ancora da pagare oltre al prezzo di
riscatto.» -/
def baseCessioneLeasing (corrispettivo quotaCapitaleResidua prezzoRiscatto : Euro) : Euro :=
  corrispettivo + quotaCapitaleResidua + prezzoRiscatto

/-- @fonte tu_registro all.1 I.10.1
«Atti diversi da quelli altrove indicati aventi per oggetto prestazioni a
contenuto patrimoniale ivi compresi i contratti che trasferiscono diritti
edificatori comunque denominati: 3 per cento». -/
theorem misuraI_10 : misura? .I_10 = some (.proporzionale (3, 100)) := rfl

/-- @fonte tu_registro all.1 I.11.1
@fonte tu_registro all.1 I.12.1
@fonte tu_registro all.1 I.14.1
Art. 11 «Contratti preliminari di ogni specie»; art. 12 public acts and
authenticated deeds without patrimonial content (except the procure of parte
II), those negotiating shares of art. 4 entities or tabella art. 8 securities
or acts in the tabella other than its artt. 4, 5, 11, 13 and 14, «atti di
ogni specie per i quali e' prevista l'applicazione dell'imposta in misura
fissa»; art. 14 acts of institutions reorganized into service companies or
private legal persons: each «euro 200,00». -/
theorem misureI_11_12_14 :
    misura? .I_11 = some (.fissa 20000) ∧ misura? .I_12 = some (.fissa 20000)
    ∧ misura? .I_14 = some (.fissa 20000) ∧ fissa200 = 20000 := ⟨rfl, rfl, rfl, rfl⟩

/-- @fonte tu_registro all.1 I.11.notaI
If the preliminary contract provides for a caparra confirmatoria or advance
payments not subject to IVA, «si applica l'aliquota dello 0,5 per cento o la
minore imposta applicabile per il contratto definitivo. In entrambi i casi
l'imposta pagata e' imputata all'imposta principale dovuta per la
registrazione del contratto definitivo». First the tax on the sums, then the
tax left on the final contract. -/
def impostaSommePreliminare (somme : Euro) (aliquotaDefinitivo : Aliquota) : Euro :=
  min (applica somme (5, 1000)) (applica somme aliquotaDefinitivo)

def impostaDefinitivoNetta (principaleDefinitivo pagataSulPreliminare : Euro) : Euro :=
  max 0 (principaleDefinitivo - pagataSulPreliminare)

/-! Items with no rule content:
@nonnormativo tu_registro all.1 I.13 «ARTICOLO ABROGATO DAL D.LGS. 5 AGOSTO 2026, N. 141»
-/

/-! ## Parte II -/

/-- @fonte tu_registro all.1 II.1.1.a
@fonte tu_registro all.1 II.1.1.b
Parte II art. 1: a) acts of parte I artt. 2 c. 1, 3, 6, 10 and 11 «formati
mediante corrispondenza», except those for which the civil code requires the
written form on pain of nullity and those on businesses: «le stesse imposte
previste per i corrispondenti atti nella presente tariffa, parte I»; b) acts
of TU art. 5 c. 2 on supplies subject to IVA: «euro 200,00». Returns the entry
for an act made by correspondence, `none` if it is not a parte II act. -/
def voceCorrispondenza (corrispondente : VoceTariffa1) (formaScrittaAPenaDiNullita aziende : Bool) :
    Option VoceTariffa1 :=
  let ammesso := match corrispondente with
    | .I_2_1 _ | .I_3 | .I_6 | .I_10 | .I_11 => true
    | _ => false
  if ammesso && !formaScrittaAPenaDiNullita && !aziende then some (.II_1_a corrispondente) else none

theorem misuraII_1_b : misura? .II_1_b = some (.fissa 20000) ∧ parte .II_1_b = .parteII := ⟨rfl, rfl⟩

/-- @fonte tu_registro all.1 II.1.notaI
Banking, financial and consumer-credit contracts (finance leases of immovables
included) for which TUB titolo VI requires the written form on pain of nullity
«sono assoggettati a registrazione solo in caso d'uso». -/
def obbligoContrattoBancario (formaScrittaTUB : Bool) : Option Obbligo :=
  if formaScrittaTUB then some .casoDUso else none

/-- @fonte tu_registro all.1 II.2.1
«Scritture private non autenticate ad eccezione dei contratti di cui alla
presente tariffa, parte I, articolo 5, quando l'ammontare dell'imposta risulti
inferiore a euro 200,00 o quando abbiano per oggetto la negoziazione di quote
di partecipazione … o di titoli indicati nella tabella all'articolo 8: euro
200,00». Whether a private deed falls here. -/
def rientraII_2_1 (contrattoArt5 : Bool) (impostaCalcolata : Euro) (negoziazioneQuoteOTitoli : Bool) : Bool :=
  !contrattoArt5 && (decide (impostaCalcolata < euro 200) || negoziazioneQuoteOTitoli)

/-- @fonte tu_registro all.1 II.2.2
«Lodi arbitrali non dichiarati esecutivi: le stesse imposte previste nella
presente tariffa, parte I, all'articolo 8». -/
def voceLodo (corrispondenteArt8 : VoceTariffa1) : VoceTariffa1 := .II_2_2 corrispondenteArt8

/-- @fonte tu_registro all.1 II.3.1
«Locazioni e affitti di immobili, non formati per atto pubblico o scrittura
privata autenticata di durata non superiore a trenta giorni complessivi
nell'anno.» Registration only in case of use; the tariff states no measure
(`misura? .II_3 = none`: the gap is in the text, see `AnomalieAllegati`), so
nothing of the entry is left unencoded. -/
def voceLocazioneBreve (attoPubblicoOAutenticato : Bool) (giorniNellAnno : Nat) : Option VoceTariffa1 :=
  if !attoPubblicoOAutenticato && giorniNellAnno ≤ 30 then some .II_3 else none

/-- @fonte tu_registro all.1 II.4.1
@fonte tu_registro all.1 II.5.1
@fonte tu_registro all.1 II.6.1
@fonte tu_registro all.1 II.7.1
@fonte tu_registro all.1 II.8.1
@fonte tu_registro all.1 II.9.1
@fonte tu_registro all.1 II.10.1
@fonte tu_registro all.1 II.11.1
Parte II: 4 private deeds of loan of movables; 5 private deeds without
patrimonial content, accounts, writings, drawings, models, photographs; 7
«Procure, deleghe e simili rilasciate per il compimento di un solo atto e per
l'intervento in assemblea»; 8 expropriation acts other than parte I art. 1; 9
payment orders on public treasuries; 10 current and savings account books; 11
self-employment contracts not subject to IVA: each «euro 200,00». 6
«Quietanze rilasciate mediante scritture private non autenticate: 0,50 per
cento». All in case of use. -/
theorem misureII_4_11 :
    [VoceTariffa1.II_4, .II_5, .II_7, .II_8, .II_9, .II_10, .II_11].all
      (fun v => (match misura? v with | some (.fissa 20000) => true | _ => false)
        && parte v == .parteII) = true
    ∧ misura? .II_6 = some (.proporzionale (5, 1000)) := by decide

/-- @fonte tu_registro all.1 II.12.1.a
@fonte tu_registro all.1 II.12.1.b
Acts made abroad other than those of TU art. 2 c. 1 d): a) «che se formati
nello Stato sarebbero soggetti all'imposta fissa ai sensi dell'articolo 44 del
testo unico: euro 200,00»; b) «in ogni altro caso: le stesse imposte
stabilite per i corrispondenti atti formati nello Stato». -/
def voceAttoEstero (fissaArt44 : Bool) (corrispondente : VoceTariffa1) : VoceTariffa1 :=
  if fissaArt44 then .II_12_a else .II_12_b corrispondente

/-- @fonte tu_registro all.1 II.12.1.a
@collega tu_registro 44 1
@collega tu_registro 44 2
Parte II art. 12 a) with TU art. 44: a foreign act is in a) when, formed in
the State, it «sarebbe soggetto all'imposta fissa ai sensi dell'articolo 44»,
i.e. when `misuraArt44` gives the fixed measure (a supply subject to IVA under
c. 1, not a lease of business immovables under c. 2). -/
def voceAttoEsteroC (o : OperazioneIva) (locazioneStrumentale : Bool) (corrispondente : VoceTariffa1) :
    VoceTariffa1 :=
  voceAttoEstero (!locazioneStrumentale && soggettaIvaArt44 o) corrispondente

theorem voceAttoEsteroC_eq (o : OperazioneIva) (l : Bool) (c : VoceTariffa1) :
    voceAttoEsteroC o l c = voceAttoEstero (!l && soggettaIvaArt44 o) c := rfl

/-- The flag passed to `voceAttoEstero` is exactly «fixed under art. 44». -/
theorem voceAttoEsteroC_fissa (o : OperazioneIva) (l : Bool) (a : Aliquota) :
    (!l && soggettaIvaArt44 o) = true ↔ misuraArt44 o l fissa200 a = .fissa fissa200 := by
  unfold misuraArt44
  cases l <;> cases h : soggettaIvaArt44 o <;> simp

/-! ## Content checks -/

/-- Sample prima casa facts: buyer resident in the comune, b) and c) declared. -/
def condizioniPrimaCasa : CondizioniNotaI :=
  { residenzaNelComune := true, dichiaraNessunaCasaNelComune := true, dichiaraNessunaCasaAgevolata := true }

def fattiPrimaCasa : FattiArt1 := { oggetto := .casaAbitazione false, condizioni := condizioniPrimaCasa }

/-- A prima casa (not A1/A8/A9, buyer resident, b) and c) declared) for
200,000 euro pays 2 % = 4,000 euro. -/
theorem primaCasa200k :
    impostaTariffa (.I_1 fattiPrimaCasa) (euro 200000)
      = some (euro 4000) := by decide

/-- A villa in A8 pays 9 % even with all the conditions. -/
theorem villaA8 :
    aliquotaI_1 { fattiPrimaCasa with oggetto := .casaAbitazione true } = (9, 100) := rfl

/-- A shop contributed to a company: 4 % if completed within five years with
the stated features, otherwise the art. 1 rate (9 %). -/
theorem conferimentoStrumentale :
    misuraConferimento (.n2 true { oggetto := .altroImmobile }) = .proporzionale (4, 100)
    ∧ misuraConferimento (.n2 false { oggetto := .altroImmobile }) = .proporzionale (9, 100) := ⟨rfl, rfl⟩

/-- A cheap plot (5,000 euro at 9 % = 450) still pays the 1,000 euro floor. -/
theorem minimoMille : impostaTariffa (.I_1 { oggetto := .altroImmobile }) (euro 5000) = some (euro 1000) := by
  decide

/-- Agricultural land bought by a non-farmer: 15 %. -/
theorem terrenoNonCD : aliquotaI_1 { oggetto := .terrenoAgricolo } = (15, 100) := rfl

/-- A 10-metre boat: 607 euro; a 6-metre natante: 71 euro. -/
theorem barche : importoI_7 (.imbarcazione 1000) = euro 607 ∧ importoI_7 (.natante 600) = euro 71 := by
  decide

/-- A residential lease of 3,000 euro a year at 2 % = 60 euro: the 67 euro
floor applies. -/
theorem locazioneMinima : impostaTariffa (.I_5_1 .altro) (euro 3000) = some (euro 67) := by decide

/-- A judgment ordering payment of 100,000 euro: 3,000 euro. -/
theorem condanna : impostaTariffa .I_8_1_b (euro 100000) = some (euro 3000) := by decide

/-- Nota I art. 5: a 4-year lease paid upfront with a 2 % legal rate is cut by
4 % (half the rate × 4). -/
theorem riduzionePluriennale : impostaLocazioneAnticipata 100000 (2, 100) 4 = 96000 := by decide

/-! ## Wiring into the articles -/

/-- TU art. 1 c. 1 («nella misura indicata nella tariffa») with the tariff
entry of the act; an entry with no measure gives no tax. -/
def impostaRegistroVoce (soggettoARegistrazione presentatoVolontariamente : Bool)
    (v : VoceTariffa1) (base : Euro) : Euro :=
  match misura? v with
  | some m => max (impostaRegistro soggettoARegistrazione presentatoVolontariamente m base)
                  (if soggettoARegistrazione || presentatoVolontariamente then minimo v else 0)
  | none => 0

/-- TU art. 5 c. 1: obligation from the part of the tariff the entry is in. -/
def obbligoVoce (v : VoceTariffa1) : Obbligo := obbligoDaTariffa (parte v)

/-- TU art. 45 cc. 1–2 with the tariff: proportional entries are liquidated
(rounded) and never below the parte I art. 12 fixed measure (save artt. 5 and
7, which keep their own floors); fixed entries are their amount. -/
def impostaPrincipaleVoce (v : VoceTariffa1) (base : Euro) : Option Euro :=
  match misura? v with
  | some (.proporzionale a) => some (max (impostaPrincipale base a fissa200 (articoloI5o7 v)) (minimo v))
  | some (.fissa i) => some i
  | some .nonDovuta => some 0
  | none => none

/-- TU art. 44 c. 2 with the tariff: the fixed measure is the art. 12 one,
the rate is that of the entry (for a lease of business immovables, parte I
art. 5 c. 1 b), 1 %). -/
def misuraArt44Voce (o : OperazioneIva) (locazioneStrumentale : Bool) (aliquotaVoce : Aliquota) : Misura :=
  misuraArt44 o locazioneStrumentale fissa200 aliquotaVoce

/-- Rate of a proportional entry (0 for fixed or missing measures). -/
def aliquotaVoce (v : VoceTariffa1) : Aliquota :=
  match misura? v with
  | some (.proporzionale a) => a
  | _ => (0, 1)

/-- TU art. 35 c. 1 with the tariff: assignment of a parte I art. 5 contract
takes the art. 5 rate of the object assigned. -/
def aliquotaCessioneContrattoVoce (contratto : VoceTariffa1) (oggettoArt5 : Option OggettoLocazione) :
    Aliquota :=
  match oggettoArt5 with
  | some o => aliquotaCessioneContratto (aliquotaVoce contratto) true (aliquotaVoce (.I_5_1 o))
  | none => aliquotaCessioneContratto (aliquotaVoce contratto) false (0, 1)

/-- TU art. 32 c. 1 with the tariff: fixed tax 200 plus the parte I art. 6
(0.5 %) or art. 10 (3 %) rate on the termination price. -/
def impostaRisoluzioneEspressaVoce (corrispettivo : Euro) (art6 : Bool) : Euro :=
  impostaRisoluzioneEspressa fissa200 corrispettivo (aliquotaVoce (if art6 then .I_6 else .I_10))

/-- TU art. 33 c. 1 with the tariff: obligations at the parte I art. 10 rate,
otherwise the fixed 200. -/
def impostaTransazioneVoce (obblighiPagamento : Euro) : Euro :=
  impostaTransazione obblighiPagamento (aliquotaVoce .I_10) fissa200

theorem transazione : impostaTransazioneVoce 0 = 20000 ∧ impostaTransazioneVoce 1000000 = 30000 := by
  decide

/-- TU art. 45 c. 2 on a prima casa of 30,000 euro: 2 % = 600, raised to the
1,000 euro floor of parte I art. 1 c. 2. -/
theorem principalePrimaCasaPiccola :
    impostaPrincipaleVoce (.I_1 fattiPrimaCasa) (euro 30000) = some (euro 1000) := by
  decide

end LeanLeggi.Codice.Registro.Allegati
