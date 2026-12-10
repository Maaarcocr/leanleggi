import LeanLeggi.Codice.Iva.Art046_052
/-!
# TU IVA (D.Lgs. 10/2026), artt. 53–55: depositi IVA, carburanti nei depositi
fiscali, rivalsa
-/
namespace LeanLeggi.Codice.Iva
open LeanLeggi.Codice

/-! ## Art. 53 — Depositi IVA -/

/-- Kinds of operator for art. 53 c. 1. -/
inductive GestoreDeposito
  /-- general warehouses with customs authorisation, or free-zone operators -/
  | magazzinoGeneraleAutorizzato
  /-- a) excise tax warehouses (art. 1 c. 2 e) d.lgs. 504/1995) -/
  | depositoFiscaleAccisa
  /-- b) customs warehouses (art. 237 reg. 952/2013), incl. wool warehouses, for
  goods that may enter them -/
  | depositoDoganale
  /-- c. 2: other trusted persons authorised by the regional director -/
  | autorizzatoC2 (autorizzato : Bool)
  | altro
  deriving DecidableEq, Repr

/-- @fonte tu_iva 53 1
IVA warehouses hold national and Union goods not for retail on the premises;
run by authorised general warehouses and free-zone operators; excise
warehouses and customs warehouses also count. -/
def depositoIva (g : GestoreDeposito) (venditaAlMinutoNeiLocali : Bool) : Bool :=
  !venditaAlMinutoNeiLocali &&
    match g with
    | .magazzinoGeneraleAutorizzato | .depositoFiscaleAccisa | .depositoDoganale => true
    | .autorizzatoC2 a => a
    | .altro => false

/-- Kinds of company for the third-party condition of art. 53 c. 2. -/
inductive FormaGiuridica | spa | sapa | srl | cooperativa | ente | altra
  deriving DecidableEq, Repr

/-- @fonte tu_iva 53 2
Authorisation of other trusted operators; for third-party custody only spa,
sapa, srl, cooperatives or entities with capital or endowment «non inferiore a
euro 516.456,90», except warehouses holding goods sent by an EU-identified
supplier to be sold to the depositary (whose intra-EU acquisition happens at
extraction). Revocation is optional on irregularities and mandatory when the
conditions fail; goods in stock are then deemed extracted (c. 7), save c. 5 h). -/
def autorizzazioneC2Ammessa (forma : FormaGiuridica) (capitale : Euro) (contoTerzi beniDaCedereAlDepositario : Bool) : Bool :=
  !contoTerzi || beniDaCedereAlDepositario ||
    (forma != .altra && capitale ≥ 51645690)

/-- Outcome on revocation. -/
inductive EsitoRevoca | nessuno | revocaFacoltativa | revocaObbligatoriaEstrazione
  deriving DecidableEq, Repr

def revocaAutorizzazione (irregolarita condizioniVenuteMeno : Bool) : EsitoRevoca :=
  if condizioniVenuteMeno then .revocaObbligatoriaEstrazione
  else if irregolarita then .revocaFacoltativa else .nessuno

/-- @fonte tu_iva 53 3
Before starting as IVA warehouses, c. 1 operators notify the customs and
revenue offices, also so that (when c. 2 fourth period does not apply) the
adequacy of the guarantee for total movements is assessed. -/
def comunicazionePreventivaDovuta (operatoreC1 avvioOperativita : Bool) : Bool :=
  operatoreC1 && avvioOperativita

/-- @fonte tu_iva 53 4
A register of movements (d.P.R. 441/1997) is kept and preserved under art. 95,
with copies of entry and extraction documents (incl. the c. 7 tenth-period data)
and of exchanges during storage; details by ministerial decree.
@parziale register format left to the decree -/
def obblighiRegistroDeposito : List String :=
  ["registro movimentazione (d.P.R. 441/1997)", "conservazione art. 95",
   "documenti di introduzione ed estrazione", "documenti degli scambi durante la giacenza"]

/-- Operations of art. 53 c. 5 made without payment of tax. -/
inductive OperazioneDeposito
  | a_acquistoIntraConIntroduzione
  /-- b) release into free circulation of non-Union goods to be placed in an IVA
  warehouse, with a guarantee (not for AEO or exempted persons) -/
  | b_liberaPratica (garanziaPrestataOEsonero : Bool)
  | c_cessioneConIntroduzione
  | d_cessioneBeniCustoditi
  /-- e) intra-EU supply of goods extracted, unless taxable in Italy -/
  | e_cessioneIntraEstratti (soggettaInItalia : Bool)
  | f_esportazioneEstratti
  /-- g) services on stored goods, also in adjacent premises if «non superiore a
  sessanta giorni» -/
  | g_servizi (neiLocaliLimitrofi : Bool) (durataGiorni : Nat)
  | h_trasferimentoAltroDeposito

/-- @fonte tu_iva 53 5
«Sono effettuate senza pagamento dell'imposta» a)–h), with their conditions. -/
def senzaPagamento : OperazioneDeposito → Bool
  | .b_liberaPratica g => g
  | .e_cessioneIntraEstratti s => !s
  | .g_servizi limitrofi d => !limitrofi || d ≤ 60
  | _ => true

/-- @fonte tu_iva 53 6
Control lies with the customs office supervising the site, or (c. 2) the revenue
office named in the authorisation; revenue offices and the Guardia di finanza
may also check, after agreement. -/
def ufficioControllo (g : GestoreDeposito) : String :=
  match g with
  | .autorizzatoC2 _ => "ufficio dell'Agenzia delle entrate indicato nell'autorizzazione"
  | _ => "ufficio delle dogane che vigila sull'impianto"

/-- Facts on an extraction from an IVA warehouse. -/
structure Estrazione where
  /-- the extractor is a VAT taxable person -/
  soggettoPassivo : Bool
  /-- consideration or value of the operation not taxed on entry -/
  valoreIntroduzione : Euro
  /-- consideration of the last supply during storage, if any -/
  ultimaCessione : Option Euro
  /-- services on the goods during storage, not already included -/
  serviziGiacenza : Euro
  /-- the goods entered via c. 5 b) (free circulation) -/
  daLiberaPratica : Bool
  /-- the goods entered via an intra-EU acquisition -/
  daAcquistoIntra : Bool
  /-- the extractor uses the plafond (art. 45 c. 1 d), c. 2) with a declaration
  of intent sent electronically -/
  conPlafond : Bool

/-- @fonte tu_iva 53 7
Extraction for use or sale in Italy only by taxable persons; tax is due on the
entry value, or on the last supply during storage, plus services during
storage. The extractor owes it (for c. 5 b) goods under art. 64 c. 2 with a
guarantee); otherwise the warehouse keeper pays it in the extractor's name,
jointly liable, with F24 (no set-off) by the art. 8 TU versamenti deadline of
the month after extraction; for intra-EU goods by integrating the invoice and
recording it in the art. 86 register within fifteen days and the art. 88
register by the following month. No tax for plafond users. Returns the tax due
(or `none` if extraction not allowed). -/
def impostaEstrazione (e : Estrazione) (aliquotaPct : Int) : Option Euro :=
  if !e.soggettoPassivo then none
  else if e.conPlafond then some 0
  else some (imposta (e.ultimaCessione.getD e.valoreIntroduzione + e.serviziGiacenza) aliquotaPct)

/-- Who pays the extraction tax and whether the keeper is jointly liable. -/
def versanteEstrazione (e : Estrazione) (decretoGaranziaAdottato : Bool) : String × Bool :=
  if e.daLiberaPratica && decretoGaranziaAdottato then ("estrattore (art. 64 c. 2)", false)
  else ("gestore in nome e per conto dell'estrattore", true)

/-- Days for the art. 86 register entry after an extraction of intra-EU goods. -/
def giorniAnnotazioneArt86 : Nat := 15

/-- @fonte tu_iva 53 8
Within art. 66 c. 3 second period, warehouse keepers act as fiscal
representatives of non-residents party to c. 5 operations who have neither
appointed one nor identified directly (art. 70); they may ask for a single VAT
number for all represented non-residents. -/
def gestoreRappresentanteFiscale (nonResidente haRappresentante identificatoArt70 : Bool) : Bool :=
  nonResidente && !haRappresentante && !identificatoArt70

/-- @fonte tu_iva 53 9
The keeper is jointly liable for missing or irregular extraction tax if the
c. 4 decree's rules were not observed; breaches of c. 7 count towards revoking
the authorisation or excluding the warehouse. -/
def gestoreSolidale (prescrizioniDecretoOsservate : Bool) : Bool := !prescrizioniDecretoOsservate

/-! ## Art. 54 — Benzina e gasolio nei depositi -/

/-- Facts on fuel released from an excise warehouse. -/
structure EstrazioneCarburante where
  valoreIntroduzione : Euro
  ultimaCessione : Option Euro
  accisa : Euro
  serviziGiacenza : Euro
  /-- amount on which IVA was paid at import -/
  basePagataInDogana : Euro
  /-- c. 5: products owned by the keeper of a warehouse of ≥ 3000 m³, or
  released for a reliable owner of another qualifying warehouse, or for a person
  giving a guarantee -/
  esoneroC5 : Bool
  /-- c. 4: released for a reliable person giving a guarantee (intra-EU goods in
  an excise warehouse used as IVA warehouse) -/
  esoneroC4 : Bool
  ricevutaF24Consegnata : Bool

/-- @fonte tu_iva 54 1
Release of petrol, diesel and decreed fuels from a tax warehouse or registered
consignee requires prior payment of IVA by F24 (no set-off), by the person for
whom the keeper releases them; base = entry value or last supply in storage,
including excise, plus services in storage, minus any amount already taxed at
import. -/
def baseCarburante (e : EstrazioneCarburante) : Euro :=
  e.ultimaCessione.getD e.valoreIntroduzione + e.accisa + e.serviziGiacenza - e.basePagataInDogana

def versamentoPreventivoDovuto (e : EstrazioneCarburante) : Bool := !e.esoneroC4 && !e.esoneroC5

/-- @fonte tu_iva 54 2
The original payment receipt goes to the keeper before release; without it the
keeper is jointly liable for the unpaid IVA. -/
def gestoreSolidaleCarburante (e : EstrazioneCarburante) : Bool :=
  versamentoPreventivoDovuto e && !e.ricevutaF24Consegnata

/-- @fonte tu_iva 54 3
Supplies of those products during their storage are made without payment of
tax. -/
def cessioneInDepositoCarburantiSenzaImposta : Bool := true

/-- @fonte tu_iva 54 4
cc. 1–2 also apply to intra-EU products in an excise warehouse used as IVA
warehouse, except release for a reliable person (decree criteria) with a
guarantee sent electronically (attestation instead of the receipt). -/
def art54c4 (acquistoIntraInDepositoIva affidabileConGaranzia : Bool) : Bool :=
  acquistoIntraInDepositoIva && !affidabileConGaranzia

/-- @fonte tu_iva 54 5
cc. 1–2 do not apply to products owned by the keeper of a warehouse of «non
inferiore a 3000 metri cubi», nor to releases for a reliable owner of another
warehouse of the art. 23 c. 3 TUA capacity, nor for guarantors from such a
warehouse. The 3000 m³ may be changed by decree (parameter). -/
def esenteC5 (proprietaGestore : Bool) (capacitaMc soglia : Nat)
    (perTitolareAltroDepositoAffidabile perGarante : Bool) (capacitaArt23OK : Bool) : Bool :=
  (proprietaGestore && capacitaMc ≥ soglia) ||
    (capacitaArt23OK && (perTitolareAltroDepositoAffidabile || perGarante))

/-- @fonte tu_iva 54 6
Save c. 7, the declaration of intent (art. 46 c. 1 b)) cannot be used for
supplies and final imports of c. 1 products. -/
def dichiarazioneIntentoCarburantiAmmessa (casoC7 : Bool) : Bool := casoC7

/-- @fonte tu_iva 54 7
Allowed only for road hauliers (art. 24-ter TUA) buying diesel for transport at
a commercial depot (art. 25 TUA) from persons other than authorised
warehousekeepers, registered consignees, and the persons of art. 1 c. 945 l.
205/2017; further limits by decree. -/
def casoC7 (autotrasportatore24ter gasolio depositoCommerciale25 venditoreNonEscluso : Bool) : Bool :=
  autotrasportatore24ter && gasolio && depositoCommerciale25 && venditoreNonEscluso

/-!
@nonnormativo tu_iva 54 8 pure delegation to a ministerial decree of the implementing rules of cc. 1–5 and of the electronic data flow to keepers
-/

/-! ## Art. 55 — Rivalsa -/

/-- @fonte tu_iva 55 1
The supplier «deve addebitare la relativa imposta, a titolo di rivalsa» to the
customer. -/
def rivalsa (base : Euro) (aliquotaPct : Int) : Euro := imposta base aliquotaPct

/-- @fonte tu_iva 55 2
Without a required invoice, prices include the tax; if the customer asks for an
invoice, the price is reduced by the art. 109 c. 2 percentage (an input, as
a fraction num/den). Returns the base. -/
def scorporo (prezzo : Euro) (percentualeArt109 : Int × Int) : Euro :=
  prezzo - prezzo * percentualeArt109.1 / percentualeArt109.2

/-- @fonte tu_iva 55 3
Rivalsa is not mandatory for free supplies and self-supply (art. 5 c. 2 d), e))
and art. 10 c. 3 first-period services. -/
def rivalsaObbligatoria (autoconsumoOGratuita : Bool) : Bool := !autoconsumoOGratuita

/-- @fonte tu_iva 55 4
«È nullo ogni patto contrario» to cc. 1–3. -/
def pattoContrarioValido : Bool := false

/-- Ranking of the rivalsa credit (art. 55 c. 5). -/
inductive Privilegio
  /-- special privilege on the immovable (artt. 2758, 2772 c.c.) -/
  | specialeImmobile
  /-- general privilege on movables, same rank as 2751-bis n. 2 and 2752 c.c.,
  but after them -/
  | generaleMobiliPosposto
  deriving DecidableEq, Repr

/-- @fonte tu_iva 55 5
The rivalsa credit has a special privilege on the immovable sold or serviced;
for movables, a general privilege on all movables ranking after those of
artt. 2751-bis n. 2 and 2752 c.c. -/
def privilegioRivalsa (immobile : Bool) : Privilegio :=
  if immobile then .specialeImmobile else .generaleMobiliPosposto

end LeanLeggi.Codice.Iva
