import LeanLeggi.Codice.TributiMinori.VocabolarioA
/-!
# TU tributi erariali minori, Titolo II: imposta sugli intrattenimenti, artt. 24–37

The rates and the list of taxable activities are in the tariff of allegato 2,
not in the articles: they are inputs here, supplied in `Allegati`
(Allegato2.lean: `soggettoAllegato2`, `aliquotaArt27`).

@nonnormativo tu_tributi_minori 26-ter 3 mere delegation of implementing rules to a provvedimento
@nonnormativo tu_tributi_minori 37 1 confirmation of the repeal of the diritti erariali sui pubblici spettacoli
@nonnormativo tu_tributi_minori 37 2 confirmation of repeals (L. 959/1949 art. 5, L. 67/1963)
-/
namespace LeanLeggi.Codice.TributiMinori
open LeanLeggi.Codice

/-! ## Art. 24 — Presupposto -/

/-- @fonte tu_tributi_minori 24 1
«Sono soggetti all'imposta gli intrattenimenti, i giochi e le altre attivita'
indicati nella tariffa di cui all'allegato 2 …, che si svolgono nel territorio
dello Stato.» -/
def intrattenimentoSoggetto (inTariffaAllegato2 svoltoInItalia : Bool) : Bool :=
  inTariffaAllegato2 && svoltoInItalia

/-! ## Art. 25 — Soggetti d'imposta -/

/-- @fonte tu_tributi_minori 25 1
Liable: «chiunque organizza gli intrattenimenti e le altre attivita'» of the
tariff «ovvero esercita case da gioco». -/
def soggettoIntrattenimenti (organizzaAttivitaTariffa esercitaCasaDaGioco : Bool) : Bool :=
  organizzaAttivitaTariffa || esercitaCasaDaGioco

/-- @fonte tu_tributi_minori 25 2
When casino operation is reserved by law to a public body, the body is liable
«anche se ne delega ad altri la gestione». Returns whether the body is the
taxable person (the delegated manager is not, under this rule). -/
def soggettoCasaRiservata (riservataAEntePubblico : Bool) (_gestioneDelegata : Bool) : Bool :=
  riservataAEntePubblico

/-! ## Art. 26 — Base imponibile -/

/-- @fonte tu_tributi_minori 26 1
Base: the amount of the access titles (artt. 26-bis, 26-ter) sold to the
public, or the price paid to attend or take part, «al netto dell'imposta sul
valore aggiunto in quanto dovuta». -/
def baseTitoli (prezziLordi : List Euro) (ivaDovuta : Euro) : Euro :=
  somma prezziLordi - ivaDovuta

/-- Further items of the base, art. 26 c. 2. -/
structure IntegrazioniBase where
  /-- @fonte tu_tributi_minori 26 2 a
  «gli aumenti apportati ai prezzi delle consumazioni o servizi offerti al
  pubblico» -/
  aumentiConsumazioni : Euro := 0
  /-- @fonte tu_tributi_minori 26 2 b
  consideration for compulsorily imposed accessory supplies and services -/
  accessoriImposti : Euro := 0
  /-- @fonte tu_tributi_minori 26 2 c
  subscriptions, sponsorship, broadcasting rights, contributions from anyone,
  value of endowments and «ogni altro provento comunque connesso» -/
  altriProventi : Euro := 0

/-- @fonte tu_tributi_minori 26 2
«Costituiscono, altresi', base imponibile» items a)–c). -/
def integrazioni (i : IntegrazioniBase) : Euro :=
  i.aumentiConsumazioni + i.accessoriImposti + i.altriProventi

/-- Activities organised by an entity for its members. -/
structure EnteSoci where
  /-- the entity's only purpose is organising the taxable activities -/
  scopoUnico : Bool
  quoteAssociative : Euro
  /-- share of the dues referable to the taxable activity (when it also does other things) -/
  quotaRiferibile : Euro
  prezzoTitoliEPostiRiservati : Euro
  vociComma2 : IntegrazioniBase

/-- @fonte tu_tributi_minori 26 3 a
Whole amount of dues «se l'ente abbia come unico scopo quello di organizzare
tali intrattenimenti». -/
def baseSoci_a (e : EnteSoci) : Euro := if e.scopoUnico then e.quoteAssociative else 0

/-- @fonte tu_tributi_minori 26 3 b
The part of the dues referable to the taxable activity, when the entity also
carries out other activities. -/
def baseSoci_b (e : EnteSoci) : Euro := if e.scopoUnico then 0 else e.quotaRiferibile

/-- @fonte tu_tributi_minori 26 3 c
Plus the price of access titles and reserved seats and the c. 2 a)–c) items. -/
def baseSoci_c (e : EnteSoci) : Euro := e.prezzoTitoliEPostiRiservati + integrazioni e.vociComma2

/-- @fonte tu_tributi_minori 26 3
Base for activities organised for members: a) or b), plus c). -/
def baseSoci (e : EnteSoci) : Euro := baseSoci_a e + baseSoci_b e + baseSoci_c e

/-- @fonte tu_tributi_minori 26 4
Casinos: daily base = takings from games minus winnings paid, plus any other
receipt connected with the games. -/
def baseCasaDaGioco (introiti vincitePagate altriIntroiti : Euro) : Euro :=
  introiti - vincitePagate + altriIntroiti

/-- @fonte tu_tributi_minori 26 5
Excluded from the base: compulsory recharge of the entertainment tax and what
is due to the public bodies to which casinos are reserved by law. -/
def baseNettaEsclusioni (base rivalsaObbligatoria dovutoEntiConcedenti : Euro) : Euro :=
  base - rivalsaObbligatoria - dovutoEntiConcedenti

/-! ## Art. 26-bis — Titoli di accesso -/

/-- How an access title is issued. -/
inductive Emissione
  | misuratoreFiscale (modelloApprovatoAgenzia : Bool)
  | biglietteriaAutomatizzata (giaInServizio conformeL18_1983 : Bool)
  | apparecchiaturaSpeciale (autorizzataProvvedimento : Bool)
  | sistemaCentralizzato
  | altro

/-- @fonte tu_tributi_minori 26-bis 1
Organisers must give each participant, on payment, a title issued by an
approved fiscal meter or by automated ticket offices already in service that
conform to L. 18/1983 meters. -/
def emissioneComma1 : Emissione → Bool
  | .misuratoreFiscale ok => ok
  | .biglietteriaAutomatizzata s c => s && c
  | _ => false

/-- @fonte tu_tributi_minori 26-bis 2
Special distribution equipment, even with different features, may be
authorised by provvedimento; the request may come from producers or from the
holders of the premises. -/
def richiedenteAmmesso (produttore titolareLocale : Bool) : Bool := produttore || titolareLocale

/-- @fonte tu_tributi_minori 26-bis 3
Titles «possono essere emessi mediante sistemi elettronici centralizzati
gestiti anche da terzi». @parziale criteria and controls are left to a
provvedimento. -/
def emissioneRegolare : Emissione → Bool
  | .apparecchiaturaSpeciale a => a
  | .sistemaCentralizzato => true
  | e => emissioneComma1 e

/-- Who may be exonerated from fiscal meters. -/
structure Organizzatore where
  optanteL398_1991 : Bool := false
  apsArt5Dlgs460 : Bool := false
  attivitaPerSoci : Bool := false
  proLoco : Bool := false
  bandaCoroCompagniaAmatoriale : Bool := false
  manifestazioneOrganizzataDaSe : Bool := false

/-- @fonte tu_tributi_minori 26-bis 4
L. 398/1991 optants, and APS (art. 5 D.Lgs. 460/1997) for entertainment for
members, «sono esonerati dall'obbligo di utilizzare i misuratori fiscali». -/
def esoneroMisuratori4 (o : Organizzatore) : Bool :=
  o.optanteL398_1991 || (o.apsArt5Dlgs460 && o.attivitaPerSoci)

/-- @fonte tu_tributi_minori 26-bis 5
The exoneration extends to pro loco and amateur bands, choirs and theatre
companies, for the events they organise. -/
def esoneroMisuratori (o : Organizzatore) : Bool :=
  esoneroMisuratori4 o ||
    ((o.proLoco || o.bandaCoroCompagniaAmatoriale) && o.manifestazioneOrganizzataDaSe)

/-- Art. 26-bis as a whole: the title is issued correctly, or the organiser is
exonerated. -/
def titoloInRegola (o : Organizzatore) (e : Emissione) : Bool :=
  esoneroMisuratori o || emissioneRegolare e

/-! ## Art. 26-ter — Abbonamenti -/

/-- @fonte tu_tributi_minori 26-ter 1
Subscriptions: base per performance = total amount ÷ number of performances
the subscription gives right to; the tax is settled on each collection report. -/
def baseAbbonamento (importoComplessivo : Euro) (numeroPrestazioni : Nat) : Euro :=
  if numeroPrestazioni = 0 then importoComplessivo else importoComplessivo / numeroPrestazioni

theorem baseAbbonamento_es : baseAbbonamento 10000 10 = 1000 := by decide

/-- @fonte tu_tributi_minori 26-ter 2
«Sono ammessi abbonamenti anche per attivita' organizzate da piu' soggetti in
diversi locali»: the base per performance is the same whoever organises it.
Returns the base attributed to each organiser. -/
def baseAbbonamentoPerOrganizzatore (importoComplessivo : Euro) (prestazioniPerOrganizzatore : List Nat) : List Euro :=
  let n := (prestazioniPerOrganizzatore.foldl (· + ·) 0)
  prestazioniPerOrganizzatore.map fun (k : Nat) => baseAbbonamento importoComplessivo n * (k : Int)

/-! ## Art. 27 — Aliquote -/

/-- @fonte tu_tributi_minori 27 1
The rates are those of the tariff «in vigore al momento iniziale
dell'intrattenimento». `tariffe` lists (start of validity, rate), oldest first. -/
def aliquotaIntrattenimento (tariffe : List (Nat × PuntiBase)) (inizioIntrattenimento : Nat) : Option PuntiBase :=
  (tariffe.filter (·.1 ≤ inizioIntrattenimento)).getLast?.map (·.2)

/-! ## Art. 28 — Beneficenza -/

/-- Facts of a charity event. -/
structure Beneficenza where
  /-- proceeds go to public bodies or ONLUS (art. 10 D.Lgs. 460/1997) for charity -/
  destinatarioQualificato : Bool
  /-- days of activity organised for this purpose by the same organiser in the year -/
  giornateAnno : Nat
  incassi : Euro
  imposte : Euro
  spese : Euro
  versatoAlBeneficiario : Euro
  dichiarazionePreventiva : Bool
  rendicontoTenuto : Bool
  organizzatoreEntePubblico : Bool

/-- @fonte tu_tributi_minori 28 2
Funds raised, net of expenses and «comunque in misura non inferiore ai due
terzi degli incassi al netto delle imposte», go to the beneficiary. Returns
the minimum to be paid over. -/
def minimoAlBeneficiario (b : Beneficenza) : Euro :=
  max (b.incassi - b.imposte - b.spese) ((b.incassi - b.imposte) * 2 / 3)

/-- @fonte tu_tributi_minori 28 3
The relief requires a prior declaration to the assessing office and a
rendiconto of receipts and expenses of each initiative, kept under TU
adempimenti art. 29 cc. 1–4. -/
def adempimentiBeneficenza (b : Beneficenza) : Bool := b.dichiarazionePreventiva && b.rendicontoTenuto

/-- All conditions of cc. 1–3. -/
def condizioniBeneficenza (b : Beneficenza) : Bool :=
  b.destinatarioQualificato && b.giornateAnno ≤ 12 &&
    b.versatoAlBeneficiario ≥ minimoAlBeneficiario b && adempimentiBeneficenza b

/-- @fonte tu_tributi_minori 28 1
The base on those proceeds «e' ridotta del 50 per cento», provided the same
organiser's events «non superino nel corso dell'anno dodici giornate di
attivita'» (and cc. 2–3 are met). -/
def baseBeneficenza (b : Beneficenza) (base : Euro) : Euro :=
  if condizioniBeneficenza b then base / 2 else base

/-- @fonte tu_tributi_minori 28 4
If a public body organises the charity event, «l'imposta non e' dovuta»,
provided all conditions of cc. 1–3 are met. -/
def impostaBeneficenza (b : Beneficenza) (base : Euro) (aliq : PuntiBase) : Euro :=
  if b.organizzatoreEntePubblico && condizioniBeneficenza b then 0
  else applicaPB (baseBeneficenza b base) aliq

/-! ## Art. 28-bis — Imponibili forfetari -/

inductive AttivitaForfait
  /-- @fonte tu_tributi_minori 28-bis 1 a
  recorded music, without other compulsorily imposed services, in public
  establishments -/
  | musicaNonDalVivo
  /-- @fonte tu_tributi_minori 28-bis 1 b
  activities of minimal importance, and taxable activities carried on jointly
  with non-taxable ones -/
  | minimaImportanzaOCongiunta
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori 28-bis 3
«E' data facolta' di optare per la determinazione dell'imponibile in via
ordinaria.» Applied in `imponibileForfait`. -/
def opzioneOrdinaria (optato : Bool) : Bool := optato

/-- @fonte tu_tributi_minori 28-bis 2
Base: 50% of proceeds for a); for b) 50% «sempreche' i ricavi dell'anno
solare precedente siano ammontati a un importo non superiore a euro
25.822,84». Otherwise (or on option, c. 3) the ordinary base. -/
def imponibileForfait (a : AttivitaForfait) (proventi baseOrdinaria ricaviAnnoPrec : Euro) (optato : Bool) : Euro :=
  if opzioneOrdinaria optato then baseOrdinaria
  else match a with
    | .musicaNonDalVivo => proventi / 2
    | .minimaImportanzaOCongiunta => if ricaviAnnoPrec ≤ 2582284 then proventi / 2 else baseOrdinaria

/-- @fonte tu_tributi_minori 28-bis 1
«L'imposta si applica su imponibili determinati a norma del comma 2» for
activities a) and b). -/
def imponibileArt28bis (a : Option AttivitaForfait) (proventi baseOrdinaria ricaviAnnoPrec : Euro) (optato : Bool) : Euro :=
  match a with
  | some x => imponibileForfait x proventi baseOrdinaria ricaviAnnoPrec optato
  | none => baseOrdinaria

/-! ## Art. 28-ter — Apparecchi da gioco -/

/-- Kind of gaming device under art. 110 TULPS. -/
inductive Apparecchio110 | comma7a | comma7c | comma7Altro | comma6 | altro
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori 28-ter 2 a
Flat average annual base from 2004: «1.800 euro» for art. 110 c. 7 lett. a)
devices. -/
def imponibileForfetario2a : Euro := 180000

/-- @fonte tu_tributi_minori 28-ter 2 b
«1.800 euro, per gli apparecchi di cui alla lettera c)» of art. 110 c. 7. -/
def imponibileForfetario2b : Euro := 180000

/-- @fonte tu_tributi_minori 28-ter 2
Flat average annual base for art. 110 c. 7 devices, «per l'anno 2004 e per
ciascuno di quelli successivi». -/
def imponibileForfetarioBase : Apparecchio110 → Option Euro
  | .comma7a => some imponibileForfetario2a
  | .comma7c => some imponibileForfetario2b
  | _ => none

/-- @fonte tu_tributi_minori 28-ter 4
A provvedimento ADM «adottato entro il 31 gennaio dell'anno cui gli stessi si
riferiscono» may vary the flat bases of c. 2 and fix flat bases for
mechanical or electromechanical devices. `variazione` = (date of adoption,
new base). -/
def imponibileForfetario (anno : Nat) (a : Apparecchio110) (variazione : Option (Data × Euro)) : Option Euro :=
  match variazione with
  | some (d, b) => if d.le ⟨anno, 1, 31⟩ then some b else imponibileForfetarioBase a
  | none => imponibileForfetarioBase a

/-- @fonte tu_tributi_minori 28-ter 1
Single payment of the flat tax «entro il 16 marzo di ogni anno ovvero entro
il giorno 16 del mese successivo a quello di prima installazione» for devices
installed after 1 March; from 1 January 2004 only for art. 110 c. 7 devices.
Returns the payment deadline, if the regime applies. @parziale the 2003
transitional denuncia (by 21 March 2003) and the confiscation and licence
withdrawal for non-compliance are not encoded. -/
def termineVersamentoApparecchi (a : Apparecchio110) (anno : Nat) (primaInstallazione : Option Data) : Option Data :=
  if a == .comma7a || a == .comma7c || a == .comma7Altro then
    match primaInstallazione with
    | some d =>
      if d.anno == anno && d.lt ⟨anno, 3, 2⟩ == false then
        let m := d.mAss + 1
        some ⟨annoDi m, meseDi m, 16⟩
      else some ⟨anno, 3, 16⟩
    | none => some ⟨anno, 3, 16⟩
  else none

/-- @fonte tu_tributi_minori 28-ter 3
Telematic network(s) of ADM concessionaires for the art. 110 c. 6 devices,
chosen by public procedure by 30 June 2004. @parziale institutional rule;
implementation delegated to ministerial decrees. -/
def gestioneTelematicaObbligatoria (a : Apparecchio110) : Bool := a == .comma6

/-! ## Art. 29 — Agevolazioni -/

/-- @fonte tu_tributi_minori 29 1
The reliefs of D.Lgs. 460/1997 for entertainment during celebrations,
anniversaries or awareness campaigns remain, on their conditions.
@parziale renvoi to D.Lgs. 460/1997: the relief itself is an input. -/
def agevolazione460Spetta (inConcomitanzaCelebrazioni condizioni460Rispettate : Bool) : Bool :=
  inConcomitanzaCelebrazioni && condizioni460Rispettate

/-! ## Artt. 30–36 — Biglietti ridotti e gratuiti -/

/-- Kind of reduced-price buyer. -/
inductive CategoriaRiduzione
  | militareDiTruppa | ragazzo | categoriaProvvedimento
  | iscrittoEnteNazionaleAssistenziale   -- art. 3 c. 6 lett. e) L. 287/1991
  | categoriaOrganizzatore
  | altra
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori 30 1
Reduced-price tickets to soldiers, young people, other categories set by
provvedimento, and members of national welfare bodies recognised by the
Interior Ministry: tax «commisurata al prezzo pagato in misura ridotta». -/
def categoriaComma30_1 : CategoriaRiduzione → Bool
  | .militareDiTruppa | .ragazzo | .categoriaProvvedimento | .iscrittoEnteNazionaleAssistenziale => true
  | _ => false

/-- @fonte tu_tributi_minori 30 2
Same for categories of participants determined by the organiser. -/
def categoriaComma30_2 (c : CategoriaRiduzione) : Bool := c == .categoriaOrganizzatore

/-- @fonte tu_tributi_minori 35 1
Reduced-price tickets to other categories, and free tickets beyond the art. 32
percentages: tax on «prezzi interi stabiliti per i corrispondenti biglietti a
pagamento». Base of a reduced-price ticket. -/
def baseBigliettoRidotto (c : CategoriaRiduzione) (prezzoRidotto prezzoIntero : Euro) : Euro :=
  if categoriaComma30_1 c || categoriaComma30_2 c then prezzoRidotto else prezzoIntero

/-- @fonte tu_tributi_minori 31 1
No tax on free tickets granted to «grandi invalidi di guerra e ai loro
accompagnatori». -/
def gratuitoInvalidoEsente (grandeInvalidoOAccompagnatore provato : Bool) : Bool :=
  grandeInvalidoOAccompagnatore && provato

/-- @fonte tu_tributi_minori 31 2
Proof: identity card with photo issued by ANMIG; the right to a companion by
the railway booklet. -/
def provaInvalido (tesseraANMIGConFoto accompagnatore libretto : Bool) : Bool :=
  tesseraANMIGConFoto && (!accompagnatore || libretto)

/-- @fonte tu_tributi_minori 32 1
Periodic activities: permanent personal passes and free titles are untaxed
«nel limite del 5 per cento della capienza del locale, ragguagliato a
ciascuna categoria di posti». Free quota per category. -/
def quotaGratuitiPeriodica (capienzaCategoria : Nat) : Nat := capienzaCategoria * 5 / 100

/-- @fonte tu_tributi_minori 32 2
Non-periodic activities: «limitatamente al 2 per cento dei posti di ciascuna
categoria». -/
def quotaGratuitiNonPeriodica (postiCategoria : Nat) : Nat := postiCategoria * 2 / 100

/-- @fonte tu_tributi_minori 32 3
Places without fixed capacity: the percentages are computed daily on the paid
titles sold. Returns the free quota. -/
def quotaGratuiti (periodica : Bool) (capienza : Option Nat) (pagatiEsitatiGiorno : Nat) : Nat :=
  let n := capienza.getD pagatiEsitatiGiorno
  if periodica then quotaGratuitiPeriodica n else quotaGratuitiNonPeriodica n

/-- @fonte tu_tributi_minori 32 5
Passes and titles issued to authorities with special institutional duties are
not counted in the percentages (same rule in art. 34 c. 2). -/
def gratuitiComputabili (gratuitiTotali gratuitiAutorita : Nat) : Nat := gratuitiTotali - gratuitiAutorita

/-- @fonte tu_tributi_minori 32 4
Free titles beyond the limits are taxed on the price of the corresponding
paid category. Returns the taxable base for a category. -/
def baseGratuitiEccedenti (periodica : Bool) (capienza : Option Nat) (pagatiEsitati gratuitiTotali gratuitiAutorita : Nat)
    (prezzoCategoria : Euro) : Euro :=
  let eccedenza := gratuitiComputabili gratuitiTotali gratuitiAutorita - quotaGratuiti periodica capienza pagatiEsitati
  (eccedenza : Int) * prezzoCategoria

theorem gratuiti_es : baseGratuitiEccedenti true (some 200) 0 15 2 1000 = 3000 := by decide

/-- @fonte tu_tributi_minori 33 1
Permanent personal passes issued by CONI, national sports federations, the
agriculture ministry, ACI and other national bodies for free entry to events
of their sector are untaxed «limitatamente al contingente stabilito ogni
quadriennio» by ministerial decree. Returns the taxable passes. -/
def tessereTassabili (tessereRilasciate contingenteDM : Nat) : Nat := tessereRilasciate - contingenteDM

/-- @fonte tu_tributi_minori 34 1
Untaxed permanent passes are valid only with the stamp of the assessing
office. -/
def tesseraValida (timbroUfficio : Bool) : Bool := timbroUfficio

/-- @fonte tu_tributi_minori 34 1
@fonte tu_tributi_minori 33 1
Taxable permanent passes of a category, given whether each bears the
office's stamp: an unstamped pass is not a valid untaxed pass, so it is
taxed; stamped ones are untaxed up to the quota (art. 33 contingent or art.
32 percentage). -/
def tessereTassabiliConTimbro (timbri : List Bool) (quotaEsente : Nat) : Nat :=
  let valide := (timbri.filter tesseraValida).length
  (timbri.length - valide) + (valide - quotaEsente)

theorem tessera_senza_timbro_tassata : tessereTassabiliConTimbro [false, true] 5 = 1 := by decide

/-- @fonte tu_tributi_minori 34 2
In the art. 32 and 33 quotas, passes to authorities with special duties and
those of TU adempimenti art. 328 are not counted. -/
def tessereComputabili (totali autorita art328 : Nat) : Nat := totali - autorita - art328

/-- @fonte tu_tributi_minori 36 1
No surcharge or special contribution exempt from tax may be asked on tickets
or subscriptions, «neppure per fini assistenziali o di beneficenza»: any
surcharge is part of the base. -/
def soprapprezzoConsentito (_finalitaBenefica : Bool) : Bool := false

def baseConSoprapprezzo (prezzo soprapprezzo : Euro) : Euro := prezzo + soprapprezzo

end LeanLeggi.Codice.TributiMinori
