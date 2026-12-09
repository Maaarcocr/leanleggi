import LeanLeggi.Codice.Registro.Allegato3Tariffa
import LeanLeggi.Codice.Registro.Art152_170
/-!
# TU imposta di registro — Allegato 3: imposta di bollo

The allegato has a tariff (parte I, «atti, documenti e registri soggetti
all'imposta di bollo fin dall'origine», and parte II, «in caso d'uso»), encoded
in `Allegato3Tariffa.lean` from the Gazzetta Ufficiale text, and a tabella of
acts «esenti dall'imposta di bollo in modo assoluto» (35 articles), encoded
here.

The tabella is encoded as `EsenzioneBollo`, one constructor per numbered item
(comma or letter), with the conditions the item states; `esente` tells whether
the exemption applies. Wiring: TU art. 139 (`dovutoBolloVoce`,
`impostaBolloVoce`), art. 140 (`obbligoBolloVoce`), art. 141 (`modiBolloVoce`).
-/
namespace LeanLeggi.Codice.Registro.Allegati
open LeanLeggi.Codice LeanLeggi.Codice.Registro

/-! ## Tabella — atti esenti in modo assoluto -/

/-- @fonte tu_registro all.3 tabella.1.1
@fonte tu_registro all.3 tabella.2.1
@fonte tu_registro all.3 tabella.3.1
@fonte tu_registro all.3 tabella.4.1
@fonte tu_registro all.3 tabella.5.1
@fonte tu_registro all.3 tabella.5.2
@fonte tu_registro all.3 tabella.5.3
@fonte tu_registro all.3 tabella.5.4
@fonte tu_registro all.3 tabella.5.5
@fonte tu_registro all.3 tabella.5.6
@fonte tu_registro all.3 tabella.6.1
@fonte tu_registro all.3 tabella.6.2
@fonte tu_registro all.3 tabella.7.1
@fonte tu_registro all.3 tabella.8.1
@fonte tu_registro all.3 tabella.8.2
@fonte tu_registro all.3 tabella.8.3
@fonte tu_registro all.3 tabella.9.1
@fonte tu_registro all.3 tabella.9.2
@fonte tu_registro all.3 tabella.9.3
@fonte tu_registro all.3 tabella.10.1
@fonte tu_registro all.3 tabella.11.1
@fonte tu_registro all.3 tabella.12.1
@fonte tu_registro all.3 tabella.12.2
@fonte tu_registro all.3 tabella.12.3
@fonte tu_registro all.3 tabella.13.1
@fonte tu_registro all.3 tabella.14.1
@fonte tu_registro all.3 tabella.14.2
@fonte tu_registro all.3 tabella.14.3
@fonte tu_registro all.3 tabella.15.1
@fonte tu_registro all.3 tabella.15.2.a
@fonte tu_registro all.3 tabella.15.2.b
@fonte tu_registro all.3 tabella.15.2.c
@fonte tu_registro all.3 tabella.15.3
@fonte tu_registro all.3 tabella.15.4
@fonte tu_registro all.3 tabella.15.5
@fonte tu_registro all.3 tabella.16.1
@fonte tu_registro all.3 tabella.17.1
@fonte tu_registro all.3 tabella.18.1
@fonte tu_registro all.3 tabella.18.2
@fonte tu_registro all.3 tabella.19.1
@fonte tu_registro all.3 tabella.19.2
@fonte tu_registro all.3 tabella.19.3
@fonte tu_registro all.3 tabella.19.4
@fonte tu_registro all.3 tabella.19.5
@fonte tu_registro all.3 tabella.19.6
@fonte tu_registro all.3 tabella.20.1
@fonte tu_registro all.3 tabella.21.1
@fonte tu_registro all.3 tabella.22.1
@fonte tu_registro all.3 tabella.22.2.a
@fonte tu_registro all.3 tabella.22.2.b
@fonte tu_registro all.3 tabella.22.2.c
@fonte tu_registro all.3 tabella.22.2.d
@fonte tu_registro all.3 tabella.23.1
@fonte tu_registro all.3 tabella.24.1
@fonte tu_registro all.3 tabella.24.2
@fonte tu_registro all.3 tabella.25.1
@fonte tu_registro all.3 tabella.26.1
@fonte tu_registro all.3 tabella.27.1
@fonte tu_registro all.3 tabella.28.1
@fonte tu_registro all.3 tabella.29.1
@fonte tu_registro all.3 tabella.30.1
@fonte tu_registro all.3 tabella.31.1
@fonte tu_registro all.3 tabella.32.1
@fonte tu_registro all.3 tabella.33.1
@fonte tu_registro all.3 tabella.34.1
@fonte tu_registro all.3 tabella.35.1
«TABELLA — Atti, documenti e registri esenti dall'imposta di bollo in modo
assoluto»: one constructor per item (article, comma, letter), with the
conditions and exclusions the item states as Bool parameters (`esente`
evaluates them). -/
inductive EsenzioneBollo
  /-- 1.1 «Petizioni agli organi legislativi; atti e documenti riguardanti la
  formazione delle liste elettorali, … all'esercizio dei diritti elettorali» -/
  | e1_1
  /-- 2.1 «Elenchi e ruoli concernenti l'ufficio del giudice popolare, la leva
  militare e altre prestazioni personali verso lo Stato …» -/
  | e2_1
  /-- 3.1 acts of criminal, public-security and disciplinary proceedings,
  «esclusi gli atti di cui all'articolo 16 della tariffa» (`attoArt16Tariffa`) -/
  | e3_1 (attoArt16Tariffa : Bool)
  /-- 4.1 extracts and copies requested in the State's interest by public
  offices «quando non ricorre l'ipotesi prevista dall'articolo 154» -/
  | e4_1 (ipotesiArt154 : Bool)
  /-- 5.1 acts of assessment and collection of any tax, returns and documents
  filed for the tax laws, «con esclusione di ricorsi, opposizioni ed altri
  atti difensivi del contribuente» (`attoDifensivo`) -/
  | e5_1 (attoDifensivo : Bool)
  /-- 5.2 records and decisions of the Corti di giustizia tributaria, copies of
  appeals and filed acts -/
  | e5_2
  /-- 5.3 registers required by tax laws «a esclusione dei repertori tenuti dai
  notai» (`repertorioNotarile`) -/
  | e5_3 (repertorioNotarile : Bool)
  /-- 5.4 acts of the (also executive) collection of taxes and public revenues -/
  | e5_4
  /-- 5.5 «Istanze di rimborso e di sospensione del pagamento di qualsiasi
  tributo» and attachments -/
  | e5_5
  /-- 5.6 «Delegazioni di pagamento e atti di delega di cui all'articolo 3
  della legge 21 dicembre 1978, n. 843» -/
  | e5_6
  /-- 6.1–6.2 invoices and documents of tariff artt. 9 and 10 on payment for
  IVA operations; if IVA is not shown, only «a condizione che gli stessi
  contengano l'indicazione» that they concern IVA operations -/
  | e6 (ivaEvidenziata indicazioneOperazioniIva : Bool)
  /-- 7.1 documents between members of a gruppo IVA, for operations that, if
  made to a non-member, would be exempt under tabella artt. 6 and 19 -/
  | e7_1 (esenteSeVersoNonPartecipante : Bool)
  /-- 8.1 public debt securities, postal savings, bank and Poste receipts not
  subject to the substitute duty of tariff art. 9 c. 3, savings books … -/
  | e8_1
  /-- 8.2 shares, quotas, bonds and other serial negotiable securities and
  acts for their issue and trading -/
  | e8_2
  /-- 8.3 receipts for redemption of those securities and for contributions
  to political, trade-union, religious, cultural, sports associations -/
  | e8_3
  /-- 9.1 copies, certificates etc. «nell'interesse di persone non abbienti» -/
  | e9_1
  /-- 9.2 «Domande per il conseguimento di sussidi o per l'ammissione in
  istituti di beneficenza e relativi documenti» -/
  | e9_2
  /-- 9.3 receipts for charitable donations «a condizione che sull'atto
  risulti tale scopo» -/
  | e9_3 (scopoRisultaDallAtto : Bool)
  /-- 10.1 registry certificates requested by sports clubs on instruction of
  their federations -/
  | e10_1
  /-- 11.1 applications for contributions to victims of calamities under a
  state of emergency, with a causal link to the event -/
  | e11_1 (nessoCausale : Bool)
  /-- 12.1 acts on compulsory social insurance and family allowances -/
  | e12_1
  /-- 12.2 applications and documents for pensions and severance payments -/
  | e12_2
  /-- 12.3 applications for enrolment with the job centres -/
  | e12_3
  /-- 13.1 health certificates «quando tali certificati sono richiesti
  nell'esclusivo interesse della pubblica igiene e profilassi» -/
  | e13_1 (esclusivoInteresseIgiene : Bool)
  /-- 14.1 compulsory school, pre-school and nursery acts, report cards -/
  | e14_1
  /-- 14.2 study grants and exemptions from school fees -/
  | e14_2
  /-- 14.3 religious-teaching options -/
  | e14_3
  /-- 15.1 proceedings before the Corte costituzionale -/
  | e15_1
  /-- 15.2 a) proceedings on compulsory social insurance and family allowances -/
  | e15_2_a
  /-- 15.2 b) individual employment or public-employment disputes -/
  | e15_2_b
  /-- 15.2 c) pension disputes -/
  | e15_2_c
  /-- 15.3 conciliation before job centres or under collective agreements -/
  | e15_3
  /-- 15.4 enforcement on immovables in the c. 2 and c. 3 proceedings -/
  | e15_4
  /-- 15.5 proceedings before the conciliatore, «escluse le sentenze» -/
  | e15_5 (sentenza : Bool)
  /-- 16.1 guardianship of minors and interdicts, «con esclusione degli atti e
  dei contratti compiuti dal tutore in rappresentanza» (`attoDelTutore`);
  adoption, fostering; recognition of natural children -/
  | e16_1 (attoDelTutore : Bool)
  /-- 17.1 disabled parking badge for persons with reduced or impeded
  permanent motor capacity -/
  | e17_1
  /-- 18.1 applications for exempt certificates, civil-status copies, criminal
  record certificates -/
  | e18_1
  /-- 18.2 self-certifications under DPR 445/2000 artt. 46 and 47 -/
  | e18_2
  /-- 19.1 customs bills, certificates of origin -/
  | e19_1
  /-- 19.2 acts on currency and coin or bullion -/
  | e19_2
  /-- 19.3 export invoices, pro-forma invoices for export/import clearance,
  applications for refund of export taxes -/
  | e19_3
  /-- 19.4 receipts of sums entrusted to employees, intermediaries and
  forwarders for expenses in the firm's interest -/
  | e19_4
  /-- 19.5 import authorization applications under TFEU art. 135 -/
  | e19_5
  /-- 19.6 the import/export regime extends to intra-EU operations -/
  | e19_6
  /-- 20.1 acts of State, regions, provinces, comuni, their consortia and
  associations, comunità montane «sempreche' vengano tra loro scambiati» -/
  | e20_1 (scambiatiTraLoro : Bool)
  /-- 21.1 acts to be sent to the civil-status office; birth and death reports -/
  | e21_1
  /-- 22.1 passports and identity cards and equivalents -/
  | e22_1
  /-- 22.2 a) passport documents for emigrants for work and their families -/
  | e22_2_a
  /-- 22.2 b) for Italians abroad repatriated or returning for military service -/
  | e22_2_b
  /-- 22.2 c) for ministers of religion who are missionaries -/
  | e22_2_c
  /-- 22.2 d) for the indigent -/
  | e22_2_d
  /-- 23.1 acts of mutual-aid societies, cooperatives and agrarian mutuals -/
  | e23_1
  /-- 24.1 transfers of land for direct-farmer holdings, redemption of
  emphyteutic rents -/
  | e24_1
  /-- 24.2 applications, certificates, transcription notes and copies -/
  | e24_2
  /-- 25.1 applications for EU and national agricultural aid and loans -/
  | e25_1
  /-- 26.1 expropriation by the State and public entities -/
  | e26_1
  /-- 27.1 «Testamenti in qualunque forma redatti e schede dei testamenti
  segreti» -/
  | e27_1
  /-- 28.1 tickets and passes for passenger transport -/
  | e28_1
  /-- 29.1 employment contracts, rural leases, colonia parziaria and company
  contracts «di qualsiasi specie e in qualunque forma redatti»; libretti
  colonici -/
  | e29_1
  /-- 30.1 receipts of salaries, pensions and other employment pay -/
  | e30_1
  /-- 31.1 accounts of State and local agents, tax collectors -/
  | e31_1
  /-- 32.1 acts of sports federations, promotion bodies and non-profit
  amateur sports clubs recognized by CONI -/
  | e32_1
  /-- 33.1 acts of political movements and parties required by law -/
  | e33_1
  /-- 34.1 recognition in Italy of patents for inventions, utility models and
  designs -/
  | e34_1
  /-- 35.1 basic accounts for socially disadvantaged customers (TUB art.
  126-viciesquater c. 1) -/
  | e35_1
  deriving DecidableEq, Repr

/-- Whether the exemption applies, given the conditions and exclusions of the
item. -/
def esente : EsenzioneBollo → Bool
  | .e3_1 art16 => !art16
  | .e4_1 art154 => !art154
  | .e5_1 difensivo => !difensivo
  | .e5_3 notarile => !notarile
  | .e6 evidenziata indicazione => evidenziata || indicazione
  | .e7_1 esenteSeNonPartecipante => esenteSeNonPartecipante
  | .e9_3 scopo => scopo
  | .e11_1 nesso => nesso
  | .e13_1 igiene => igiene
  | .e15_5 sentenza => !sentenza
  | .e16_1 tutore => !tutore
  | .e20_1 scambiati => scambiati
  | _ => true

/-- Article of the tabella an item belongs to. -/
def articoloTabellaBollo : EsenzioneBollo → Nat
  | .e1_1 => 1 | .e2_1 => 2 | .e3_1 _ => 3 | .e4_1 _ => 4
  | .e5_1 _ | .e5_2 | .e5_3 _ | .e5_4 | .e5_5 | .e5_6 => 5
  | .e6 _ _ => 6 | .e7_1 _ => 7 | .e8_1 | .e8_2 | .e8_3 => 8
  | .e9_1 | .e9_2 | .e9_3 _ => 9 | .e10_1 => 10 | .e11_1 _ => 11
  | .e12_1 | .e12_2 | .e12_3 => 12 | .e13_1 _ => 13 | .e14_1 | .e14_2 | .e14_3 => 14
  | .e15_1 | .e15_2_a | .e15_2_b | .e15_2_c | .e15_3 | .e15_4 | .e15_5 _ => 15
  | .e16_1 _ => 16 | .e17_1 => 17 | .e18_1 | .e18_2 => 18
  | .e19_1 | .e19_2 | .e19_3 | .e19_4 | .e19_5 | .e19_6 => 19
  | .e20_1 _ => 20 | .e21_1 => 21
  | .e22_1 | .e22_2_a | .e22_2_b | .e22_2_c | .e22_2_d => 22
  | .e23_1 => 23 | .e24_1 | .e24_2 => 24 | .e25_1 => 25 | .e26_1 => 26 | .e27_1 => 27
  | .e28_1 => 28 | .e29_1 => 29 | .e30_1 => 30 | .e31_1 => 31 | .e32_1 => 32
  | .e33_1 => 33 | .e34_1 => 34 | .e35_1 => 35

/-! ## Wiring into the articles -/

/-- TU art. 139 with the allegato 3 tabella: stamp duty is due on an act in
the tariff, not excluded by art. 139 c. 2, unless the act is in the tabella of
absolute exemptions. -/
def dovutoBollo (inTariffaAllegato3 attoLegislativo attoAmministrativoEnteTerritoriale
    previstoEspressamente : Bool) (esenzione : Option EsenzioneBollo) : Bool :=
  soggettoBollo inTariffaAllegato3 attoLegislativo attoAmministrativoEnteTerritoriale previstoEspressamente
    && !(esenzione.map esente).getD false

/-- The input-measure variant of `impostaBolloVoce` (before the tariff was
encoded): the tariff measure of the act is given. -/
def impostaBolloTariffa (misuraTariffa : Misura) (base : Euro) : Euro := importoMisura base misuraTariffa

/-- The input-measure variant of `impostaBolloVoce`. -/
def impostaBolloVoceMisura (inTariffa attoLegislativo attoAmministrativo previsto : Bool)
    (esenzione : Option EsenzioneBollo) (misuraTariffa : Misura) (base : Euro) : Euro :=
  if dovutoBollo inTariffa attoLegislativo attoAmministrativo previsto esenzione
  then impostaBolloTariffa misuraTariffa base else 0

/-- Tariff items that expressly provide for administrative acts of the State,
regions, provinces, comuni and their consortia (TU art. 139 c. 2, «se non
espressamente previsti nella tariffa»): parte I art. 4 cc. 1 and 4, «Atti e
provvedimenti degli organi dell'amministrazione dello Stato, delle regioni,
delle province, dei comuni, loro consorzi e associazioni …». -/
def attoAmministrativoPrevistoVoce : VoceBollo → Bool
  | .I_4_1 | .I_4_4 => true
  | _ => false

/-- @fonte tu_registro 139 1
@fonte tu_registro 139 2
TU art. 139 with the allegato 3 tariff and tabella: «Sono soggetti all'imposta
di bollo gli atti, i documenti e i registri indicati nella tariffa» (`voce`:
the tariff item of the act, `none` if not in the tariff); not legislative acts
nor administrative acts of territorial entities not expressly in the tariff
(c. 2, computed from the item); and not acts in the tabella of absolute
exemptions. -/
def dovutoBolloVoce (voce : Option VoceBollo) (attoLegislativo attoAmministrativoEnteTerritoriale : Bool)
    (esenzione : Option EsenzioneBollo) : Bool :=
  dovutoBollo voce.isSome attoLegislativo attoAmministrativoEnteTerritoriale
    ((voce.map attoAmministrativoPrevistoVoce).getD false) esenzione

/-- @fonte tu_registro 139 1
TU art. 139 with the tariff and the tabella: the stamp duty on an act, from
its tariff item and the facts of the document (`impostaVoce`, with TU art. 141
cc. 3–4 on proportional duties). -/
def impostaBolloVoce (voce : Option VoceBollo) (attoLegislativo attoAmministrativoEnteTerritoriale : Bool)
    (esenzione : Option EsenzioneBollo) (f : FattiBollo := {}) : Euro :=
  match voce with
  | some v => if dovutoBolloVoce voce attoLegislativo attoAmministrativoEnteTerritoriale esenzione
              then impostaVoce v f else 0
  | none => 0

/-- @fonte tu_registro 140 1
TU art. 140 c. 1 on a tariff item: from the outset for parte I items formed in
Italy, in case of use for parte II items (art. 141 c. 2 aside). -/
def obbligoBolloVoce (v : VoceBollo) (formatoNelloStato : Bool) : Obbligo :=
  obbligoBollo (parteVoce v) formatoNelloStato

/-- @fonte tu_registro 141 1
TU art. 141 c. 1: «L'imposta di bollo si corrisponde secondo le indicazioni
della tariffa»: the modes of the item, read by the art. 141 modes (contrassegno
= c. 1 a); the virtual and versamento modes = c. 1 b)); `none` when the
tariff names no mode for the item. -/
def modoArt141 : ModoTariffaBollo → Option ModoBollo
  | .contrassegno | .contrassegniCambiali => some .contrassegnoTelematico
  | .virtuale | .versamentoTUVersamenti | .conTributiFormalita | .conAltriTributiLiquidati
  | .dispPagamentoTelematica | .virtualeCamereCommercio | .contoCorrentePostale
  | .riscossaDagliUffici => some .virtuale
  | .conImpostaRegistro => some .conRegistrazione

def modiBolloVoce (v : VoceBollo) : List ModoBollo := (modiVoce v).filterMap modoArt141

/-- Tabella art. 3 c. 1 exempts acts of criminal, public-security and
disciplinary proceedings «esclusi gli atti di cui all'articolo 16 della
tariffa»: the exclusion computed from the tariff item. -/
def esenzionePenale (v : VoceBollo) : EsenzioneBollo :=
  .e3_1 (match v with | .I_16_1_a | .I_16_1_b | .I_16_2 => true | _ => false)

/-- Tabella art. 6 c. 1 covers «Fatture e altri documenti di cui agli articoli
9 e 10 della tariffa» paying for IVA operations: whether an item is one of
them. -/
def voceArtt9e10 : VoceBollo → Bool
  | .I_9_1 | .I_9_2 | .I_9_3_a | .I_9_3_b _ | .I_9_4 _ | .I_10_1 => true
  | _ => false

def esenzioneFatturaIva (v : VoceBollo) (ivaEvidenziata indicazione : Bool) : Option EsenzioneBollo :=
  if voceArtt9e10 v then some (.e6 ivaEvidenziata indicazione) else none

/-! ## Content checks -/

/-- A notary's repertorio is not exempt under tabella art. 5 c. 3; other
registers required by tax law are. -/
theorem repertorioNotarile : esente (.e5_3 true) = false ∧ esente (.e5_3 false) = true := ⟨rfl, rfl⟩

/-- A will, in any form, is exempt (art. 27). -/
theorem testamento (t p : Bool) :
    dovutoBollo true false t p (some .e27_1) = false := by
  simp [dovutoBollo, esente]

/-- An IVA invoice that does not show IVA and does not say it concerns IVA
operations is not exempt under art. 6. -/
theorem fatturaSenzaIndicazione : esente (.e6 false false) = false := rfl

/-- A regional payment delegation to a credit institute: 16 euro (tariff art. 6
nota 3); under art. 3 L. 843/1978: exempt. -/
theorem delegazioni :
    bolloDelegazionePagamento true true false = some 1600 ∧ bolloDelegazionePagamento true true true = some 0 :=
  ⟨rfl, rfl⟩

/-- An invoice with IVA shown: exempt (tabella art. 6); a 200 euro invoice for
an operation outside IVA: 2 euro (tariff art. 9 c. 1). -/
theorem fatture :
    impostaBolloVoce (some .I_9_1) false false (esenzioneFatturaIva .I_9_1 true false) { somma := euro 200 } = 0
    ∧ impostaBolloVoce (some .I_9_1) false false none { somma := euro 200 } = euro 2 := by decide

/-- A criminal judgment of condemnation pays (tariff art. 16, excluded from
tabella art. 3); a criminal-procedure petition is exempt. -/
theorem penale :
    impostaBolloVoce (some .I_16_1_b) false false (some (esenzionePenale .I_16_1_b)) { fogli := 2 } = euro 32
    ∧ impostaBolloVoce (some .I_3_1) false false (some (esenzionePenale .I_3_1)) = 0 := by decide

/-- A certificate issued by a comune pays (tariff art. 4 c. 1 expressly
provides for it); an act of a comune not in the tariff does not. -/
theorem attiComune :
    impostaBolloVoce (some .I_4_1) false true none = euro 16
    ∧ dovutoBolloVoce none false true none = false := by decide

/-- Parte II items are due in case of use; parte I items from the outset. -/
theorem obblighi :
    obbligoBolloVoce .II_23_1 true = .casoDUso ∧ obbligoBolloVoce .I_2_1 true = .termineFisso := by decide

end LeanLeggi.Codice.Registro.Allegati
