import LeanLeggi.Codice.TributiMinori.VocabolarioA
/-!
# TU tributi erariali minori (D.Lgs. 174/2024), Titolo I: imposte sulle assicurazioni, artt. 1–23

The rates of the tariffs (tabelle A, B, C of allegato 1) are not in the
source text of the articles: they are inputs (`PuntiBase`, membership flags),
supplied as far as the text allows in `Allegati.regimeArt1Allegato1`
(Allegato1.lean).

Odd points found in the text (see the final report): art. 12 c. 2 still says
«12,5 per cento» while c. 8 has raised the acconto to 100% from 2021;
artt. 13 c. 3 and 20 c. 3 refer to «articolo 1, comma 1, lettera e)» for the
«ditta o persona per conto della quale e' fatta l'assicurazione», which is
the wording of lettera d) (goods in transit), not of lettera e).

@nonnormativo tu_tributi_minori 10 2 mere authorization of a ministerial decree (registro a schede mobili)
@nonnormativo tu_tributi_minori 12 5 mere delegation of the denuncia form to a provvedimento
-/
namespace LeanLeggi.Codice.TributiMinori
open LeanLeggi.Codice

/-! ## Art. 1 — Oggetto dell'imposta -/

/-- Kinds of insurance named in art. 1 c. 1. -/
inductive RamoAss
  | immobiliEContenuto | veicoliNaviAeromobili | viaggioVacanza
  | merciTrasportate | danniAltro | vita
  deriving DecidableEq, Repr

/-- Facts about an insurance contract relevant to art. 1. -/
structure Assicurazione where
  ramo : RamoAss
  /-- a) the immovables are in the territory of the Republic -/
  immobiliInItalia : Bool := false
  /-- a) the movables in them are «in transito commerciale» -/
  mobiliInTransitoCommerciale : Bool := false
  /-- b) the vehicle, ship or aircraft is registered in Italy -/
  immatricolatoInItalia : Bool := false
  /-- c) start and end of cover -/
  inizio : Data := ⟨0, 1, 1⟩
  fine : Data := ⟨0, 1, 1⟩
  /-- c) stipulated in the territory of the Republic -/
  stipulataInItalia : Bool := false
  /-- d) goods carried from or to Italy -/
  trasportoDaOVersoItalia : Bool := false
  /-- d) stipulated on behalf of persons domiciled or seated in Italy -/
  perContoDiDomiciliatiInItalia : Bool := false
  /-- d) tax paid abroad on this insurance -/
  impostaPagataEstero : Bool := false
  /-- e), f) the contraente has domicile in Italy or, if a legal person, the
  seat or establishment the contract refers to (e) / to which the insured
  persons belong (e, f) -/
  contraenteCollegatoItalia : Bool := false

/-- @fonte tu_tributi_minori 1 1 a
«le assicurazioni riguardanti beni immobili o beni mobili in essi contenuti
che non siano in transito commerciale, quando i beni immobili sono situati nel
territorio della Repubblica». -/
def soggetta1a (a : Assicurazione) : Bool :=
  a.ramo == .immobiliEContenuto && a.immobiliInItalia && !a.mobiliInTransitoCommerciale

/-- @fonte tu_tributi_minori 1 1 b
«le assicurazioni riguardanti veicoli, navi o aeromobili immatricolati o
registrati in Italia». -/
def soggetta1b (a : Assicurazione) : Bool :=
  a.ramo == .veicoliNaviAeromobili && a.immatricolatoInItalia

/-- @fonte tu_tributi_minori 1 1 c
«assicurazioni aventi durata inferiore o pari a quattro mesi e relative a
rischi inerenti a un viaggio o a una vacanza, quando sono stipulate nel
territorio della Repubblica». -/
def soggetta1c (a : Assicurazione) : Bool :=
  a.ramo == .viaggioVacanza && a.fine.le (a.inizio.piuMesi 4) && a.stipulataInItalia

/-- @fonte tu_tributi_minori 1 1 d
Goods carried from or to Italy, insured on behalf of persons domiciled or
seated in Italy, «sempreche' … non sia stata pagata imposta all'estero». -/
def soggetta1d (a : Assicurazione) : Bool :=
  a.ramo == .merciTrasportate && a.trasportoDaOVersoItalia &&
    a.perContoDiDomiciliatiInItalia && !a.impostaPagataEstero

/-- @fonte tu_tributi_minori 1 1 e
Other non-life insurance, when the contraente has domicile (or, for a legal
person, the relevant seat or establishment) in Italy. -/
def soggetta1e (a : Assicurazione) : Bool :=
  a.ramo == .danniAltro && a.contraenteCollegatoItalia

/-- @fonte tu_tributi_minori 1 1 f
Life insurance, when the contraente has domicile (or the seat or
establishment of the insured persons) in Italy. -/
def soggetta1f (a : Assicurazione) : Bool :=
  a.ramo == .vita && a.contraenteCollegatoItalia

/-- @fonte tu_tributi_minori 1 1
«Sono soggette alle imposte stabilite nell'annessa tariffa generale» the
insurances of lettere a)–f). -/
def soggettaTariffa (a : Assicurazione) : Bool :=
  soggetta1a a || soggetta1b a || soggetta1c a || soggetta1d a || soggetta1e a || soggetta1f a

/-- @fonte tu_tributi_minori 1 2
«non si applicano alle assicurazioni concernenti attivita' o enti per i
quali le imposte indirette siano corrisposte in abbonamento». -/
def esclusaAbbonamento (impostaIndirettaInAbbonamento : Bool) : Bool :=
  impostaIndirettaInAbbonamento

/-- @fonte tu_tributi_minori 1 3
Insurances listed in tariff B pay the reduced rate: the rate is tariff B's
when the insurance is listed there, tariff A's otherwise. -/
def aliquotaTariffa (aliqA : PuntiBase) (aliqB : Option PuntiBase) : PuntiBase :=
  aliqB.getD aliqA

/-- @fonte tu_tributi_minori 1 4
«Sono esenti … le operazioni elencate nell'annessa tabella C … nonche' quelle
per le quali l'esenzione sia prevista da leggi speciali.» -/
def esenteTabellaC (inTabellaC esenteLeggeSpeciale : Bool) : Bool :=
  inTabellaC || esenteLeggeSpeciale

/-- @fonte tu_tributi_minori 1 5
Rate «ridotta alla misura dello 0,05 per cento a decorrere dal 1° gennaio
1998» for marine-navigation risks of ships registered in Italy (art. 2
lett. A of tariff A), «a eccezione dei prolungamenti … rilasciati per
concedere garanzia per giacenze a terra che non superino la durata di
sessanta giorni». Encoded literally: an extension for on-land storage of at
most sixty days is excluded from the reduced rate (see the report: the
literal reading favours longer storage). `prolungamentoGiacenza` = days of
storage covered by an extension. Returns the reduced rate when it applies. -/
def aliquotaNavigazioneMarittima (dataPremio : Data) (rischioNavigazioneNaveItaliana : Bool)
    (prolungamentoGiacenza : Option Nat) : Option PuntiBase :=
  let escluso := match prolungamentoGiacenza with
    | some giorni => giorni ≤ 60
    | none => false
  if rischioNavigazioneNaveItaliana && !escluso && (⟨1998, 1, 1⟩ : Data).le dataPremio then some 5 else none

/-- @fonte tu_tributi_minori 1 6
Premiums of contracts stipulated by the collective defence organisations of
farmers (art. 11 D.Lgs. 102/2004) in favour of their members are exempt. -/
def esenteOrganizzazioniAgricole (stipulanteOrganizzazioneArt11 aFavoreDeiSoci : Bool) : Bool :=
  stipulanteOrganizzazioneArt11 && aFavoreDeiSoci

/-- @fonte tu_tributi_minori 1 7
«Sono esenti dall'imposta le assicurazioni di beni soggetti alla disciplina
del codice dei beni culturali e del paesaggio». -/
def esenteBeniCulturali (beneCulturale : Bool) : Bool := beneCulturale

/-- How an insurance contract is treated under art. 1. -/
inductive RegimeArt1
  | fuoriCampo | abbonamento | esente | soggetta (aliquota : PuntiBase)
  deriving DecidableEq, Repr

/-- Facts on exemptions and tariffs, art. 1 cc. 2–7. -/
structure FattiRegimeArt1 where
  /-- c. 2: activity or entity whose indirect taxes are paid «in abbonamento» -/
  impostaIndirettaInAbbonamento : Bool := false
  /-- c. 4: listed in tabella C -/
  inTabellaC : Bool := false
  /-- c. 4: exempt under a special law -/
  esenteLeggeSpeciale : Bool := false
  /-- c. 6: contract stipulated by an art. 11 D.Lgs. 102/2004 farmers' organisation -/
  stipulanteOrganizzazioneArt11 : Bool := false
  /-- c. 6: in favour of its members -/
  aFavoreDeiSoci : Bool := false
  /-- c. 7: the insured goods are subject to the codice dei beni culturali -/
  beneCulturale : Bool := false
  /-- c. 1: rate of tariff A for the contract -/
  aliqA : PuntiBase := 0
  /-- c. 3: rate of tariff B, when the contract is listed there -/
  aliqB : Option PuntiBase := none

/-- @fonte tu_tributi_minori 1 2
@fonte tu_tributi_minori 1 4
@fonte tu_tributi_minori 1 7
Art. 1 as a whole: outside the scope of c. 1 → not taxed; «non si applicano»
to insurance of activities or entities in abbonamento (c. 2); exempt when in
tabella C or under special laws (c. 4), for farmers' organisations (c. 6) or
for cultural goods (c. 7); otherwise taxed at tariff B's reduced rate if
listed there (c. 3), else at tariff A's. -/
def regimeArt1 (a : Assicurazione) (f : FattiRegimeArt1) : RegimeArt1 :=
  if !soggettaTariffa a then .fuoriCampo
  else if esclusaAbbonamento f.impostaIndirettaInAbbonamento then .abbonamento
  else if esenteTabellaC f.inTabellaC f.esenteLeggeSpeciale
      || esenteOrganizzazioniAgricole f.stipulanteOrganizzazioneArt11 f.aFavoreDeiSoci
      || esenteBeniCulturali f.beneCulturale then .esente
  else .soggetta (aliquotaTariffa f.aliqA f.aliqB)

/-- Tax on a premium payment under art. 1 (and art. 5 c. 1). -/
def impostaArt1 (a : Assicurazione) (f : FattiRegimeArt1) (imponibile : Euro) : Euro :=
  match regimeArt1 a f with
  | .soggetta aliq => applicaPB imponibile aliq
  | _ => 0

theorem beneCulturale_esente (a : Assicurazione) (f : FattiRegimeArt1)
    (h : soggettaTariffa a = true) (hab : f.impostaIndirettaInAbbonamento = false)
    (hc : f.beneCulturale = true) : regimeArt1 a f = .esente := by
  simp [regimeArt1, h, esclusaAbbonamento, hab, esenteBeniCulturali, hc]

/-! ## Art. 2 — Assicurazioni obbligatorie dei veicoli e dei natanti -/

inductive RischioVeicolo
  | rcObbligatoria | altroRischioVeicolo | infortunioConducente | assistenzaStradale
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori 2 1
«nella misura del 12,5 per cento», also for other risks of the vehicle or
vessel; driver-accident and roadside-assistance cover are included «a
prescindere dalla distinta indicazione nel contratto» for contracts
stipulated or renewed from 1 January 2026 (L. 199/2025 art. 1 c. 64).
Returns the rate when the 12,5% rule governs. -/
def aliquotaVeicoli (r : RischioVeicolo) (stipulaORinnovo : Data) : Option PuntiBase :=
  match r with
  | .rcObbligatoria | .altroRischioVeicolo => some 1250
  | .infortunioConducente | .assistenzaStradale =>
      if (⟨2026, 1, 1⟩ : Data).le stipulaORinnovo then some 1250 else none

/-- @fonte tu_tributi_minori 2 2
Receipts given to the insurer by the insured, the injured party or their
successors for payments under c. 1 contracts, even formal or settling deeds
and even including legal costs, fall under art. 15 (stamp duty absorbed,
exempt from registro). -/
def quietanzaRegolataArt15 (contrattoComma1 rilasciataDaAssicuratoODanneggiatoOAventiCausa : Bool) : Bool :=
  contrattoComma1 && rilasciataDaAssicuratoODanneggiatoOAventiCausa

/-- @fonte tu_tributi_minori 2 3
Operations for compensation paid by the Fondo di garanzia vittime della
strada, and those between CONSAP (its autonomous management) and insurers,
«sono esenti da qualsiasi tassa e imposta indiretta sugli affari e dalle
formalita' della registrazione». -/
def esenteFondoGaranzia (pagamentoRisarcimentoFondo rapportoConsapImprese : Bool) : Bool :=
  pagamentoRisarcimentoFondo || rapportoConsapImprese

/-- @fonte tu_tributi_minori 2 4
The tax on motor-vehicle third-party liability, «esclusi i ciclomotori», is
a «tributo proprio derivato delle province e delle citta' metropolitane»
(art. 60 cc. 1, 3, 5 D.Lgs. 446/1997 apply). -/
def tributoProvinciale (rcVeicoloAMotore ciclomotore : Bool) : Bool :=
  rcVeicoloAMotore && !ciclomotore

/-- @fonte tu_tributi_minori 2 5
Provinces may raise or lower the rate «in misura non superiore a 3,5 punti
percentuali»; the change takes effect «dal primo giorno del secondo mese
successivo» to publication on the MEF website. Returns the rate in force in
month `m`. -/
def aliquotaProvinciale (variazione : PuntiBase) (mesePubblicazione m : MeseAss) : Option PuntiBase :=
  if variazione > 350 || variazione < -350 then none
  else if m ≥ mesePubblicazione + 2 then some (1250 + variazione) else some 1250

theorem aliquotaProvinciale_max : aliquotaProvinciale 350 10 12 = some 1600 := by decide
theorem aliquotaProvinciale_decorrenza : aliquotaProvinciale 350 10 11 = some 1250 := by decide

/-- @fonte tu_tributi_minori 2 6
The denuncia form is approved by provvedimento; the tax is paid in the ways
of TU versamenti artt. 3 cc. 1–3 and 5–9, 7 cc. 1–8, 8, 9 cc. 1–4, 12, 13,
14 and 18. @parziale pure renvoi: the referenced payment rules are recorded
as a list, not re-encoded here. -/
def rinvioTUVersamenti : List (String × String) :=
  [("3", "1-3,5-9"), ("7", "1-8"), ("8", "*"), ("9", "1-4"), ("12", "*"), ("13", "*"),
   ("14", "*"), ("18", "*")]

/-- Who carries out liquidation, assessment and collection of the provincial
RC-auto tax. -/
inductive GestoreImposta | agenziaEntrate | provincia
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori 2 7
Violations of c. 4 are assessed by the provinces; liquidation, assessment and
collection are done by the Agenzia delle entrate «sino alla stipula delle
predette convenzioni», and afterwards by the Agency only for what the
convention entrusts to it. The denuncia form must show amounts paid to each
province, by contract and destination entity. -/
def gestoreLiquidazione (convenzioneStipulata attivitaAffidataAllAgenzia : Bool) : GestoreImposta :=
  if !convenzioneStipulata || attivitaAffidataAllAgenzia then .agenziaEntrate else .provincia

def accertamentoViolazioniComma4 : GestoreImposta := .provincia

/-- @fonte tu_tributi_minori 2 8
Cc. 4–7 apply on the whole national territory (in derogation of art. 16
D.Lgs. 68/2011), not in the Regione Siciliana; resolutions adopted before
D.L. 16/2012 are saved. -/
def commi4_7Applicabili (regioneSiciliana : Bool) : Bool := !regioneSiciliana

/-- @fonte tu_tributi_minori 2 8
«Sono fatte salve le deliberazioni emanate prima dell'approvazione del
decreto-legge 2 marzo 2012, n. 16». -/
def deliberaSalvata (dataDelibera : Data) : Bool := dataDelibera.lt ⟨2012, 3, 2⟩

/-! ## Art. 3 — Coassicurazione -/

/-- @fonte tu_tributi_minori 3 1
«Nel caso di subentro di un assicuratore in un rapporto di coassicurazione
non e' dovuta nuovamente l'imposta in relazione al premio ceduto». -/
def impostaPremioCeduto (subentroCoassicurazione : Bool) (premioCeduto : Euro) (aliq : PuntiBase) : Euro :=
  if subentroCoassicurazione then 0 else applicaPB premioCeduto aliq

/-! ## Art. 4 — Riassicurazioni -/

/-- @fonte tu_tributi_minori 4 1
Reinsurance is not taxed when the original insurance paid the tax, is in
tabella C, or is otherwise exempt under special laws; otherwise it is taxed
under art. 1 «avuto riguardo all'oggetto dell'assicurazione originaria».
Returns the rate applicable to the reinsurance, if any. -/
def aliquotaRiassicurazione (originariaTassata originariaTabellaC originariaEsente : Bool)
    (originaria : Assicurazione) (aliqOriginaria : PuntiBase) : Option PuntiBase :=
  if originariaTassata || originariaTabellaC || originariaEsente then none
  else if soggettaTariffa originaria then some aliqOriginaria else none

/-- @fonte tu_tributi_minori 4 2
It suffices that the reinsurance «risulti dai libri e registri … o da
qualsiasi altro mezzo». -/
def riassicurazioneProvata (daLibriORegistri daAltroMezzo : Bool) : Bool :=
  daLibriORegistri || daAltroMezzo

/-! ## Art. 5 — Determinazione dell'imposta -/

/-- @fonte tu_tributi_minori 5 1
The tax is due «proporzionalmente per ogni centesimo di euro di ciascun
pagamento del premio», as each payment is made in Italy or abroad, and is not
reduced if the premium is later refunded. Total tax on a list of payments;
`rimborsato` deliberately plays no role. -/
def impostaSuPagamenti (pagamenti : List Euro) (aliq : PuntiBase) (_rimborsato : Euro) : Euro :=
  somma (pagamenti.map fun p => applicaPB p aliq)

theorem impostaSuPagamenti_rimborso (ps : List Euro) (a : PuntiBase) (r : Euro) :
    impostaSuPagamenti ps a r = impostaSuPagamenti ps a 0 := rfl

/-- @fonte tu_tributi_minori 5 2
Taxable premium: the whole premium «con l'aggiunta di tutti gli accessori e
senza alcuna detrazione», i.e. every amount paid by the contraente, except
sums refunded to the insurer as insurance tax. -/
def imponibilePremio (premio accessori altriImporti rivalsaImposta : Euro) : Euro :=
  premio + accessori + altriImporti - rivalsaImposta

/-- @fonte tu_tributi_minori 5 3
Mutual insurance: the base is all sums paid by members to the mutual, except
refunded taxes; contributions to guarantee funds of art. 2548 c.c. are not
taxable. -/
def imponibileMutua (sommeVersate imposteRifuse conferimentiFondoGaranzia : Euro) : Euro :=
  sommeVersate - imposteRifuse - conferimentiFondoGaranzia

/-! ## Art. 6 — Rappresentante fiscale -/

/-- Facts about an insurer operating in Italy under freedom to provide services. -/
structure ImpresaLPS where
  liberaPrestazione : Bool
  /-- c. 7: main seat in the EU, or in an EEA state ensuring adequate exchange of information -/
  sedeUEOSEEConScambio : Bool
  /-- c. 3: has its own establishment in Italy -/
  stabilimentoInItalia : Bool
  /-- has appointed a fiscal representative -/
  rappresentanteNominato : Bool

/-- @fonte tu_tributi_minori 6 1
Insurers operating «in libera prestazione di servizi devono nominare un
rappresentante fiscale» for the tax on premiums of the contracts concluded
(subject to the exclusion of c. 7). -/
def obbligoRappresentante (i : ImpresaLPS) : Bool :=
  i.liberaPrestazione && !i.sedeUEOSEEConScambio

/-- @fonte tu_tributi_minori 6 2
The representative must reside in Italy and the appointment must be
communicated to the Agenzia delle entrate office in Rome and to IVASS. -/
def nominaValida (residenteInItalia comunicataAgenziaRoma comunicataIVASS : Bool) : Bool :=
  residenteInItalia && comunicataAgenziaRoma && comunicataIVASS

/-- @fonte tu_tributi_minori 6 3
An insurer with its own establishment in Italy may have it act as fiscal
representative. -/
def stabilimentoPuoFungere (i : ImpresaLPS) : Bool :=
  i.liberaPrestazione && i.stabilimentoInItalia

/-- @fonte tu_tributi_minori 6 4
Register entry kept by the fiscal representative for each contract
(establishment and LPS): contraente, number, start and end date, risk,
premium or instalments collected, rate, tax. -/
structure VoceRegistroRappresentante where
  contraente : String
  numeroContratto : String
  decorrenza : Data
  scadenza : Data
  naturaRischio : String
  premioIncassato : Euro
  aliquota : PuntiBase
  imposta : Euro
  dataIncasso : Data
  dataIscrizione : Data
  copiaContrattoTenuta : Bool

/-- @fonte tu_tributi_minori 6 4
The register is chronological by collection date; each contract is entered
«entro il mese successivo alla predetta data»; a copy of every contract is
kept. -/
def registroRappresentanteRegolare (vs : List VoceRegistroRappresentante) : Bool :=
  vs.all (fun v => v.dataIscrizione.mAss ≤ v.dataIncasso.mAss + 1 && v.copiaContrattoTenuta) &&
  (vs.zip vs.tail).all (fun (a, b) => a.dataIncasso.le b.dataIncasso)

/-- @fonte tu_tributi_minori 6 5
The fiscal representative files «entro il 31 maggio di ciascun anno» the
denuncia of premiums collected in the previous calendar year, by category
and rate; art. 12 applies. Returns the deadline for premiums of `anno`. -/
def termineDenunciaRappresentante (anno : Nat) : Data := ⟨anno + 1, 5, 31⟩

/-- @fonte tu_tributi_minori 6 6
Art. 28 L. 1216/1961, art. 56 TU sanzioni and art. 14 apply to the fiscal
representative. @parziale renvoi to sanction and inspection rules of other
acts; only the extension of art. 14 duties is encoded. -/
def rappresentanteSoggettoArt14 (rappresentanteFiscale : Bool) : Bool := rappresentanteFiscale

/-- @fonte tu_tributi_minori 6 7
The article does not apply to insurers seated in the EU or in an EEA state
with adequate exchange of information; LPS insurers without a fiscal
representative file the annual denuncia themselves by 31 May. Returns who
files the denuncia, if anyone under art. 6. -/
def obbligatoDenunciaLPS (i : ImpresaLPS) : Option String :=
  if !i.liberaPrestazione then none
  else if i.rappresentanteNominato then some "rappresentante fiscale"
  else some "impresa"

/-! ## Art. 7 — Registro delle assicurazioni -/

/-- @fonte tu_tributi_minori 7 1
National insurers and foreign insurers operating in Italy keep, for every
financial year, a register (ministerial model) of every sum paid to them, in
Italy or abroad, directly or through agents, for premiums and accessories. -/
def obbligoRegistro (assicuratoreNazionaleOEsteroOperanteInItalia esercitaRamiTassati : Bool) : Bool :=
  assicuratoreNazionaleOEsteroOperanteInItalia && esercitaRamiTassati

/-- Treatment of a sum in the register. -/
inductive NaturaPartita | soggetta | riassicurazione | esente
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori 7 2
Each payment is entered «partitamente per ogni polizza e per ciascuna delle
categorie», keeping taxable sums apart from reinsurance and exempt contracts:
the key of a register line. -/
structure ChiaveRegistrazione where
  polizza : String
  categoria : String
  natura : NaturaPartita

/-- Contents of a register line, art. 7 c. 3. -/
structure PartitaRegistro where
  /-- @fonte tu_tributi_minori 7 3 a
  agency or office where the item is entered, or the representative or
  special agent for items not entered in any agency -/
  agenzia : String
  /-- @fonte tu_tributi_minori 7 3 b
  number(s) of the policy, certificate and appendix -/
  numeriPolizza : List String
  /-- @fonte tu_tributi_minori 7 3 c
  date of the policy, «quando i numeri non siano sufficienti per
  identificarla» -/
  dataPolizza : Option Data
  numeriSufficienti : Bool
  /-- @fonte tu_tributi_minori 7 3 d
  months of the arrears, current or advance instalments after the first, for
  continuing policies; the year too when not the current one. Each entry is
  (month, year the instalment actually falls in, year written in the
  register). -/
  mesiScadenzaRate : List (Nat × Nat × Option Nat)
  /-- @fonte tu_tributi_minori 7 3 e
  period covered by the collection, for subscription policies settled by
  periodic accounts -/
  periodoAbbonamento : Option (Data × Data)
  /-- @fonte tu_tributi_minori 7 3 f
  month of the contraente's payment, with the year when not the current one -/
  mesePagamento : Nat
  /-- year in which the contraente actually paid -/
  annoEffettivoPagamento : Nat
  /-- year written in the register, if any -/
  annoPagamento : Option Nat
  /-- @fonte tu_tributi_minori 7 3 g
  amount collected for premium and accessories -/
  importoIncassato : Euro
  /-- @fonte tu_tributi_minori 7 3 h
  amount collected as recharge (rivalsa) of the tax -/
  rivalsa : Euro

/-- @fonte tu_tributi_minori 7 3
All indications are present: date when numbers are insufficient; year when
the month is not in the current year (lettere c, d, f): a month of another
year must carry that year. -/
def partitaCompleta (p : PartitaRegistro) (annoCorrente : Nat) (polizzaContinuativa polizzaAbbonamento : Bool) : Bool :=
  -- a year left implicit (`none`) means the current year
  (p.numeriSufficienti || p.dataPolizza.isSome) &&
  (!polizzaAbbonamento || p.periodoAbbonamento.isSome) &&
  (!polizzaContinuativa || !p.mesiScadenzaRate.isEmpty) &&
  p.mesiScadenzaRate.all (fun (m, eff, ind) => 1 ≤ m && m ≤ 12 &&
    (eff == annoCorrente || ind == some eff)) &&
  1 ≤ p.mesePagamento && p.mesePagamento ≤ 12 &&
  (p.annoEffettivoPagamento == annoCorrente || p.annoPagamento == some p.annoEffettivoPagamento)

/-- @fonte tu_tributi_minori 7 4
Items are entered «entro il secondo mese successivo al trimestre in cui il
contraente ha eseguito il pagamento». Quarters are counted from the start of
the financial year. Returns the last month allowed. -/
def termineIscrizione (inizioEsercizio mesePagamento : MeseAss) : MeseAss :=
  let k := mesePagamento - inizioEsercizio
  inizioEsercizio + (k / 3) * 3 + 2 + 2

theorem termineIscrizione_es : termineIscrizione (meseAss 2027 1) (meseAss 2027 2) = meseAss 2027 5 := by decide

/-- @fonte tu_tributi_minori 7 5
Items paid directly at the insurer's seat and not entered at any agency
«vanno iscritte nel registro per ordine di mese». -/
def ordinePerMese (mesiPagamento : List MeseAss) : Bool :=
  (mesiPagamento.zip mesiPagamento.tail).all fun (a, b) => a ≤ b

/-- @fonte tu_tributi_minori 7 6
Allowed ways of splitting the register: by category, by agency or group of
agencies or offices, by special agent. -/
inductive SeparazioneRegistroAmmessa | perCategoria | perAgenzieOUffici | perIncaricatiSpeciali

/-- @fonte tu_tributi_minori 7 7
Option to keep in two registers the items for newly issued policies and for
policies already issued. -/
inductive DivisioneNuoveEmissioni | polizzeNuovaEmissione | polizzeGiaEmesse

/-- @fonte tu_tributi_minori 7 8
The register is totalled at the end of each quarter and closed at the end of
the year with a dated and signed declaration stating, in words, the total of
each column. -/
structure ChiusuraRegistro where
  totaliTrimestrali : Bool
  dichiarazioneDataFirmata : Bool
  totaliInLettere : Bool

def chiusuraRegolare (c : ChiusuraRegistro) : Bool :=
  c.totaliTrimestrali && c.dichiarazioneDataFirmata && c.totaliInLettere

/-- @fonte tu_tributi_minori 7 9
Items of the last quarter not entered in it may be entered «entro i tre mesi
successivi alla chiusura dell'esercizio» (and the c. 8 operations repeated).
Returns the last month allowed, given the last month of the year. -/
def termineUltimoTrimestre (ultimoMeseEsercizio : MeseAss) : MeseAss := ultimoMeseEsercizio + 3

/-- @fonte tu_tributi_minori 7 10
With several registers, each is totalled and closed and the totals are
carried into one of them, with the c. 8 declaration on the cumulative amounts. -/
def totaleCumulativo (totaliRegistri : List Euro) : Euro := somma totaliRegistri

/-! ## Art. 8 — Partite riscosse a mezzo di agenti -/

/-- @fonte tu_tributi_minori 8 1
Option to register agents' items cumulatively per rendiconto of each agent
and per category, grouping categories with the same rate, instead of per
policy: the register line is then the total of the rendiconto for one rate. -/
def registrazioneCumulativa (incassiRendicontoPerAliquota : List (PuntiBase × Euro)) (aliq : PuntiBase) : Euro :=
  somma ((incassiRendicontoPerAliquota.filter (·.1 == aliq)).map (·.2))

/-- A rendiconto of an agent, art. 8 c. 2. -/
structure Rendiconto where
  /-- @fonte tu_tributi_minori 8 2 a
  «siano datati, numerati e firmati dagli agenti e incaricati» -/
  datatoNumeratoFirmato : Bool
  /-- @fonte tu_tributi_minori 8 2 b
  shows the list of items with all indications prescribed for the register -/
  distintaCompleta : Bool
  /-- @fonte tu_tributi_minori 8 2 c
  kept ten years by the insurer at the seat where the register is kept -/
  anniConservazione : Nat

/-- @fonte tu_tributi_minori 8 2
The option of c. 1 requires registration by rendiconti for all business
through agents and every rendiconto to meet a)–c) (ten-year keeping). -/
def facoltaCumulativaAmmessa (tuttiGliAffariPerRendiconti : Bool) (rs : List Rendiconto) : Bool :=
  tuttiGliAffariPerRendiconti &&
    rs.all fun r => r.datatoNumeratoFirmato && r.distintaCompleta && r.anniConservazione ≥ 10

/-- @fonte tu_tributi_minori 8 3
When the insurer uses the option, agents keep the art. 7 register for their
operations and copies of all rendiconti sent. -/
def obblighiAgente (assicuratoreUsaFacolta : Bool) : Bool := assicuratoreUsaFacolta

/-- @fonte tu_tributi_minori 8 3
The agent complies when, the option being used, he keeps the art. 7 register
for his operations and a copy of every rendiconto sent to the insurer. -/
def agenteInRegola (assicuratoreUsaFacolta tieneRegistroArt7 : Bool)
    (rendicontiInviati copieTenute : List Nat) : Bool :=
  !obblighiAgente assicuratoreUsaFacolta ||
    (tieneRegistroArt7 && rendicontiInviati.all (copieTenute.contains ·))

/-- @fonte tu_tributi_minori 8 4
For art. 14 and art. 56 TU sanzioni, rendiconti whose totals have been
carried into the register «sono considerati come parte integrante del
registro». -/
def rendicontoParteRegistro (totaliRiportati : Bool) : Bool := totaliRiportati

/-- @fonte tu_tributi_minori 8 4
The register as seen by art. 14 and art. 56 TU sanzioni: its own pages plus
every rendiconto (number, totals carried?) whose totals were carried into it. -/
def registroIntegrato (pagineRegistro : List Nat) (rendiconti : List (Nat × Bool)) : List Nat :=
  pagineRegistro ++ (rendiconti.filter (fun r => rendicontoParteRegistro r.2)).map (·.1)

/-! ## Art. 9 — Coassicurazione comunitaria -/

/-- @fonte tu_tributi_minori 9 1
The leading co-insurer established in Italy pays the tax on the whole premium
and accessories of a Community co-insurance contract, with recourse against
the other co-insurers for their shares. Returns (tax paid by the leader,
amount recoverable from the others). -/
def impostaDelegataria (premioGlobale : Euro) (aliq : PuntiBase) (quotaDelegataria : Int × Int) : Euro × Euro :=
  let t := applicaPB premioGlobale aliq
  (t, t - t * quotaDelegataria.1 / quotaDelegataria.2)

/-- @fonte tu_tributi_minori 9 2
A leading co-insurer not established in Italy must appoint a representative
for the payment. -/
def delegatariaDeveNominare (stabilitaInItalia : Bool) : Bool := !stabilitaInItalia

/-! ## Art. 10 — Tenuta del registro -/

/-- @fonte tu_tributi_minori 10 1
The register follows art. 2215 c.c.; its «vidimazione … e' esente da tassa di
concessione governativa». -/
def tassaVidimazioneRegistro : Euro := 0

/-! ## Art. 11 — Conservazione -/

inductive SedeRegistro | sedeAssicuratore | sedeRappresentanteInItalia | sedeAgenzia
  | sedePrincipale | ciascunaSedeIndipendente
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori 11 1
Where the register is kept: the seat of an Italian insurer, the seat of the
Italian representative of a foreign insurer, the agency for art. 8 agents;
with several seats, the main one or each seat that is accounting-wise
independent. -/
def sediAmmesse (italiano agenteArt8 piuSedi : Bool) : List SedeRegistro :=
  if agenteArt8 then [.sedeAgenzia]
  else if piuSedi then [.sedePrincipale, .ciascunaSedeIndipendente]
  else if italiano then [.sedeAssicuratore] else [.sedeRappresentanteInItalia]

/-- @fonte tu_tributi_minori 11 2
Kept «per dieci anni, computabili dalla fine dell'esercizio cui si
riferisce». Returns the last year of keeping. -/
def conservazioneRegistroFino (annoFineEsercizio : Nat) : Nat := annoFineEsercizio + 10

/-- @fonte tu_tributi_minori 11 3
Original policies are kept five years from the day they ceased to have
effect. -/
def conservazionePolizzeFino (cessazione : Data) : Data := { cessazione with anno := cessazione.anno + 5 }

/-! ## Art. 12 — Denuncia e versamenti -/

/-- @fonte tu_tributi_minori 12 1
Monthly payment «entro il mese solare successivo» of the tax on premiums
collected in each month (plus adjustments for the second preceding month);
for November the deadline is 20 December. Returns the deadline. -/
def termineVersamentoMensile (anno mese : Nat) : Data :=
  if mese == 11 then ⟨anno, 12, 20⟩
  else
    let m := meseAss anno mese + 1
    ⟨annoDi m, meseDi m, ultimoGiorno (annoDi m) (meseDi m)⟩

/-- @fonte tu_tributi_minori 12 2
By 16 November, an advance on the previous year's tax net of motor
third-party liability; it may be offset against the monthly payments from the
following February. The percentage is the one of c. 8 (the «12,5 per cento»
written here was superseded). Returns (deadline, advance). -/
def acconto (anno : Nat) (impostaAnnoPrec impostaRCAutoAnnoPrec : Euro) (percentuale : PuntiBase) : Data × Euro :=
  (⟨anno, 11, 16⟩, applicaPB (impostaAnnoPrec - impostaRCAutoAnnoPrec) percentuale)

/-- First month in which the advance can be offset. -/
def primoScomputoAcconto (anno : Nat) : MeseAss := meseAss (anno + 1) 2

/-- @fonte tu_tributi_minori 12 3
Annual denuncia «entro il 31 maggio» of premiums collected in the year ended,
by category, per the register, to the office of the seat. -/
def termineDenunciaAnnuale (esercizio : Nat) : Data := ⟨esercizio + 1, 5, 31⟩

/-- Status of a late denuncia. -/
inductive EsitoDenuncia | tempestiva | validaInRitardo | omessaMaTitoloRiscossione
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori 12 4
Denunce filed within ninety days of the deadline are valid (late-filing
sanctions apply); beyond ninety days they are deemed omitted but are still
title for collecting the tax on the amounts stated. Days of delay given. -/
def esitoDenuncia (giorniRitardo : Int) : EsitoDenuncia :=
  if giorniRitardo ≤ 0 then .tempestiva
  else if giorniRitardo ≤ 90 then .validaInRitardo
  else .omessaMaTitoloRiscossione

/-- @fonte tu_tributi_minori 12 6
The office makes the final liquidation «entro il 15 giugno»; the balance
due or the excess is computed in the first monthly payment after the
communication. Returns (deadline, balance: positive = due). -/
def liquidazioneDefinitiva (anno : Nat) (impostaDovuta versamenti : Euro) : Data × Euro :=
  (⟨anno + 1, 6, 15⟩, impostaDovuta - versamenti)

def meseComputoConguaglio (meseComunicazione : MeseAss) : MeseAss := meseComunicazione + 1

/-- @fonte tu_tributi_minori 12 7
Amount due rounded to the euro: up from 50 cents, down otherwise. -/
def importoDaPagare (x : Euro) : Euro := arrotondaEuro x

theorem arrotonda_su : importoDaPagare 12350 = 12400 := by decide
theorem arrotonda_giu : importoDaPagare 12349 = 12300 := by decide

/-- @fonte tu_tributi_minori 12 8
The advance of c. 2 is «elevata all'85 per cento per l'anno 2019, al 90 per
cento per l'anno 2020 e al 100 per cento a decorrere dall'anno 2021»
(before 2019: the 12,5% of c. 2). -/
def percentualeAcconto (anno : Nat) : PuntiBase :=
  if anno ≥ 2021 then 10000 else if anno == 2020 then 9000 else if anno == 2019 then 8500 else 1250

/-- Advance actually due for `anno`, cc. 2 and 8 together. -/
def accontoDovuto (anno : Nat) (impostaAnnoPrec impostaRCAutoAnnoPrec : Euro) : Euro :=
  (acconto anno impostaAnnoPrec impostaRCAutoAnnoPrec (percentualeAcconto anno)).2

theorem acconto_2027 : accontoDovuto 2027 100000 40000 = 60000 := by decide

/-! ## Art. 13 — Assicuratori all'estero -/

/-- @fonte tu_tributi_minori 13 1
For insurance taken with insurers abroad by contraenti domiciled or seated in
Italy, the contraente files the denuncia and pays the tax at the office of
his domicile. -/
def contraenteObbligato (assicuratoreEstero contraenteInItalia : Bool) : Bool :=
  assicuratoreEstero && contraenteInItalia

/-- @fonte tu_tributi_minori 13 2
The denuncia is due «entro un mese dal giorno del pagamento del premio» and
the tax is paid together with it. -/
def termineDenunciaEstero (pagamentoPremio : Data) : Data := pagamentoPremio.piuMesi 1

/-- @fonte tu_tributi_minori 13 3
At customs, for goods carried from or to Italy, the customs office checks
whether transport insurance exists and, if taken abroad, whether the tax was
paid; otherwise it reports it to the office of the contraente (or, «nell'ipotesi
di cui all'articolo 1, comma 1, lettera e)», of the insured). Returns whether
a report is due. -/
def segnalazioneDogana (assicurazioneTrasporto conAssicuratoreEstero impostaPagata : Bool) : Bool :=
  assicurazioneTrasporto && conAssicuratoreEstero && !impostaPagata

/-! ## Art. 14 — Obblighi in sede di accertamento -/

/-- @fonte tu_tributi_minori 14 1
Insurers and agents must show the register «a ogni richiesta» and allow its
comparison with books, policies, receipts, papers and the art. 12 denunce. -/
def esibizioneDovuta (richiesta : Bool) : Bool := richiesta

/-- @fonte tu_tributi_minori 14 2
On request they supply the inspectors with the data showing that the register
matches the records and that each policy's premiums are entered. -/
def informazioniDovute (richiesta : Bool) : Bool := richiesta

/-- Conduct of the insurer or agent during an inspection, art. 14. -/
structure CondottaVerifica where
  /-- c. 1: the register was requested by the art. 28 L. 1216/1961 officials or the offices -/
  richiestaRegistro : Bool
  registroEsibito : Bool
  /-- c. 1: examination and comparison with books, policies, receipts, papers and art. 12 denunce allowed -/
  riscontroConsentito : Bool
  /-- c. 2: information requested by the inspectors -/
  richiestaInformazioni : Bool
  informazioniFornite : Bool

/-- @fonte tu_tributi_minori 14 1
@fonte tu_tributi_minori 14 2
The duties of cc. 1–2 are met: on request the register is shown and its
comparison allowed (c. 1); the information asked for is supplied (c. 2). -/
def obblighiVerificaAdempiuti (c : CondottaVerifica) : Bool :=
  (!esibizioneDovuta c.richiestaRegistro || (c.registroEsibito && c.riscontroConsentito)) &&
  (!informazioniDovute c.richiestaInformazioni || c.informazioniFornite)

/-- @fonte tu_tributi_minori 14 3
On any refusal, even partial, of cc. 1–2 the inspectors draw up a processo
verbale di constatazione (art. 151 TU adempimenti). -/
def verbaleRifiuto (rifiutoAnchePArziale : Bool) : Bool := rifiutoAnchePArziale

/-- @fonte tu_tributi_minori 14 3
A verbale is due as soon as any duty of cc. 1–2 is not met. -/
def verbaleDovuto (c : CondottaVerifica) : Bool := verbaleRifiuto (!obblighiVerificaAdempiuti c)

/-! ## Art. 15 — Bollo e registro -/

/-- @fonte tu_tributi_minori 15 1
The stamp duties on insurance, reinsurance and life-annuity contracts,
receipts, quittances and every act of acquisition, management and execution
of those contracts between the insurer and other insurers, agents,
intermediaries, collaborators and insured «sono compenetrate» in the
insurance tax: no separate stamp duty. -/
def bolloSeparato (attoInerenteContrattoAssicurazione : Bool) (bolloOrdinario : Euro) : Euro :=
  if attoInerenteContrattoAssicurazione then 0 else bolloOrdinario

/-- @fonte tu_tributi_minori 15 2
Those contracts, receipts and quittances are exempt from registro tax and
from registration. -/
def esenteRegistro (attoComma1 : Bool) : Bool := attoComma1

/-- @fonte tu_tributi_minori 15 2
Registro tax on a contract, receipt or quittance of c. 1, and whether
registration is required: none for c. 1 acts. -/
def registroAttoAssicurativo (attoComma1 : Bool) (impostaOrdinaria : Euro) (registrazioneOrdinaria : Bool) :
    Euro × Bool :=
  if esenteRegistro attoComma1 then (0, false) else (impostaOrdinaria, registrazioneOrdinaria)

/-! ## Art. 16 — Rivalsa -/

/-- @fonte tu_tributi_minori 16 1
«Salvo patto contrario», insurers may recharge the tax to the contraenti. -/
def dirittoRivalsa (pattoContrario : Bool) : Bool := !pattoContrario

/-- @fonte tu_tributi_minori 16 2
When recharged, the exact tax refunded is shown separately in the contract
and receipts. -/
def indicazioneRivalsaRegolare (rivalsaApplicata indicataDistintamente : Bool) : Bool :=
  !rivalsaApplicata || indicataDistintamente

/-! ## Art. 17 — Autorità giudiziaria -/

/-- @fonte tu_tributi_minori 17 1
Courts and arbitrators may not rule on taxable insurance, reinsurance or
annuity contracts «per i quali non sia stata regolarmente pagata l'imposta
dovuta e l'eventuale sanzione». (Exceptions: cc. 2 and 4.) -/
def pronunciaVietata (contrattoSoggetto impostaESanzionePagate : Bool) : Bool :=
  contrattoSoggetto && !impostaESanzionePagate

/-- @fonte tu_tributi_minori 17 2
In justified urgency the judge may only order conservation of things exposed
to theft or decay, keeping the deed and informing the tax office. -/
def provvedimentoUrgenteAmmesso (necessitaUrgenza soloConservativo : Bool) : Bool :=
  necessitaUrgenza && soloConservativo

/-- @fonte tu_tributi_minori 17 3
«La prova del regolare pagamento dell'imposta puo' essere data con qualsiasi
mezzo»: any piece of evidence of payment suffices. -/
def pagamentoProvato (prove : List Bool) : Bool := prove.any id

/-- @fonte tu_tributi_minori 17 4
Cc. 1–2 do not apply to criminal proceedings and to the description of
documents in inventories and conservative acts. -/
def divietoApplicabile (procedimentoPenale descrizioneInventario : Bool) : Bool :=
  !procedimentoPenale && !descrizioneInventario

/-- Art. 17 cc. 1 and 4 together. -/
def pronunciaPreclusa (contrattoSoggetto pagate penale inventario : Bool) : Bool :=
  pronunciaVietata contrattoSoggetto pagate && divietoApplicabile penale inventario

/-! ## Art. 18 — Sentenze straniere -/

/-- @fonte tu_tributi_minori 18 1
Foreign judgments and awards on art. 1 and 4 operations cannot be declared
effective in Italy «se non venga esibito il certificato comprovante
l'avvenuto pagamento dell'imposta e dell'eventuale sanzione». -/
def sentenzaStranieraDelibabile (operazioneArt1o4 certificatoPagamento : Bool) : Bool :=
  !operazioneArt1o4 || certificatoPagamento

/-! ## Art. 19 — Denuncia da parte degli assicuratori -/

/-- Contents of the start-of-business denuncia, art. 19 c. 1. -/
structure DenunciaInizio where
  /-- @fonte tu_tributi_minori 19 1 a
  «la qualita' delle operazioni che intendono fare» -/
  operazioni : List String
  /-- @fonte tu_tributi_minori 19 1 b
  main seat and seats of branches -/
  sedi : List String
  /-- @fonte tu_tributi_minori 19 1 c
  name and domicile of managers, representatives, attorneys and signatories -/
  responsabili : List String
  /-- @fonte tu_tributi_minori 19 1 d
  whether they intend to use the art. 8 option -/
  facoltaArt8 : Bool

/-- @fonte tu_tributi_minori 19 1
Insurers (including annuity providers) file the denuncia in writing
«entro trenta giorni dall'inizio della loro attivita'», at the office of
their main seat. Returns the last day. -/
def termineDenunciaInizio (inizioAttivita : Giorno) : Giorno := inizioAttivita + 30

/-- @fonte tu_tributi_minori 19 2
Representatives of foreign insurers file the same denuncia at the office of
their residence. -/
def ufficioCompetenteDenuncia (rappresentanteEstero : Bool) : String :=
  if rappresentanteEstero then "ufficio della residenza del rappresentante"
  else "ufficio della sede principale"

/-- @fonte tu_tributi_minori 19 3
Every change of the elements is notified «entro i successivi trenta giorni». -/
def termineModifica (modifica : Giorno) : Giorno := modifica + 30

/-! ## Art. 20 — Responsabilità -/

/-- @fonte tu_tributi_minori 20 1
Representatives and special agents in Italy of foreign insurers are jointly
liable with the insurer for taxes and sanctions. -/
def solidaleRappresentante (rappresentanteOIncaricatoDiEstero : Bool) : Bool :=
  rappresentanteOIncaricatoDiEstero

/-- Who answers for a foreign insurer's taxes and sanctions. -/
inductive ObbligatoEstero | assicuratoreEstero | rappresentante | incaricatoSpeciale
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori 20 1
Joint debtors for a foreign insurer's taxes and sanctions (and for breaches
of the rules): the insurer plus its representatives and special agents in
the State. -/
def solidaliAssicuratoreEstero (haRappresentante haIncaricatiSpeciali : Bool) : List ObbligatoEstero :=
  [.assicuratoreEstero] ++ (if haRappresentante then [.rappresentante] else []) ++
    (if haIncaricatiSpeciali then [.incaricatoSpeciale] else [])

/-- Persons involved in an insurance taken abroad. -/
inductive Coobbligato | contraente | assicuratoreEstero | intermediarioInItalia | perContoDi
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori 20 2
For insurance taken abroad by contraenti domiciled or seated in Italy, the
foreign insurer and anyone in Italy who intermediated are jointly liable
with the contraente (sanctions of the insurance code on the broker
reserved). -/
def solidaliEstero (intermediazioneInItalia : Bool) : List Coobbligato :=
  [.contraente, .assicuratoreEstero] ++ (if intermediazioneInItalia then [.intermediarioInItalia] else [])

/-- @fonte tu_tributi_minori 20 3
For «le assicurazioni previste dall'articolo 1, comma 1, lettera e)» the
person on whose behalf the insurance is made is jointly liable. (The
on-behalf wording matches lettera d); the reference is kept as written.) -/
def solidalePerContoDi (assicurazioneLetteraE fattaPerContoDiTerzi : Bool) : Bool :=
  assicurazioneLetteraE && fattaPerContoDiTerzi

/-! ## Art. 21 — Liquidazione in valuta estera -/

/-- Exchange rate as euro cents per unit of foreign currency, scaled by 10^6. -/
abbrev Cambio := Int

/-- @fonte tu_tributi_minori 21 1 a
Currencies tradeable in Italy: the weekly average rate from the daily
quotations of the previous week ascertained by the Banca d'Italia. -/
def cambioNegoziabile (quotazioniSettimanaPrecedente : List Cambio) : Cambio :=
  if quotazioniSettimanaPrecedente.isEmpty then 0
  else somma quotazioniSettimanaPrecedente / quotazioniSettimanaPrecedente.length

/-- @fonte tu_tributi_minori 21 1 b
Other currencies: the ratio between the official USD parity of the currency
and the weekly average USD rate of lettera a). `paritaUSD` = units of the
currency per USD, scaled by 10^6. -/
def cambioAltreValute (paritaUSD cambioMedioUSD : Cambio) : Cambio :=
  if paritaUSD == 0 then 0 else cambioMedioUSD * 1000000 / paritaUSD

/-- @fonte tu_tributi_minori 21 1
Conversion of a foreign-currency taxable value into euro cents at a rate
fixed by a) or b). -/
def imponibileInEuro (importoValuta : Int) (cambio : Cambio) : Euro :=
  importoValuta * cambio / 1000000

/-- @fonte tu_tributi_minori 21 2
The weekly average rate used is the one valid on the day the premium was
paid: the week whose rate applies is the week of payment. -/
def settimanaCambio (settimanaPagamento : Nat) : Nat := settimanaPagamento

/-- @fonte tu_tributi_minori 21 2
@fonte tu_tributi_minori 21 1 a
Rate for a premium paid on day `giorno` (days numbered from a Monday, weeks
of seven days): the weekly average «valido per il giorno» of payment, i.e.
the average of the daily quotations of the week before the payment week
(lettera a). `quotazione d` = quotation of day `d`, if any. -/
def cambioPerPagamento (quotazione : Nat → Option Cambio) (giorno : Nat) : Cambio :=
  let s := settimanaCambio (giorno / 7)
  if s = 0 then 0 else
  cambioNegoziabile (((List.range 7).map (fun i => (s - 1) * 7 + i)).filterMap quotazione)

/-! ## Art. 22 — Comunicazione delle infrazioni -/

/-- @fonte tu_tributi_minori 22 1
Infringements of insurance-supervision rules found by the competent bodies
are communicated to the tax offices. -/
def comunicaAgliUfficiFinanziari (infrazioneVigilanzaAccertata : Bool) : Bool := infrazioneVigilanzaAccertata

/-- @fonte tu_tributi_minori 22 2
Tax offices communicate to those bodies the infringements they find. -/
def comunicaAgliOrganiVigilanza (infrazioneAccertataDagliUffici : Bool) : Bool := infrazioneAccertataDagliUffici

/-- Bodies exchanging information under art. 22. -/
inductive Organo22 | organiVigilanzaCAP | ufficiFinanziari
  deriving DecidableEq, Repr

/-- @fonte tu_tributi_minori 22 1
@fonte tu_tributi_minori 22 2
The two-way flow: an infringement found by the supervisory bodies (of
insurance-supervision rules) goes to the tax offices for tax measures; one
found by the tax offices goes to the supervisory bodies for measures under
the insurance code. Returns the recipient, if a communication is due. -/
def destinatarioComunicazione (accertatoDa : Organo22) (infrazioneAccertata : Bool) : Option Organo22 :=
  match accertatoDa with
  | .organiVigilanzaCAP => if comunicaAgliUfficiFinanziari infrazioneAccertata then some .ufficiFinanziari else none
  | .ufficiFinanziari => if comunicaAgliOrganiVigilanza infrazioneAccertata then some .organiVigilanzaCAP else none

/-! ## Art. 23 — Trentino-Alto Adige -/

/-- @fonte tu_tributi_minori 23 1
Fire insurers operating in Trentino-Alto Adige deduct from the tax on fire
and global insurance including fire the contribution paid annually to the
Cassa regionale antincendi (L.R. 24/1954 art. 32). -/
def impostaIncendioNetta (operaInTAA : Bool) (impostaIncendio contributoCassa : Euro) : Euro :=
  if operaInTAA then impostaIncendio - contributoCassa else impostaIncendio

end LeanLeggi.Codice.TributiMinori
