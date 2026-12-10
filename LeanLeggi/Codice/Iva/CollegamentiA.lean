import LeanLeggi.Codice.Iva.AliquoteTabelle
/-!
# TU IVA (D.Lgs. 10/2026): links between articles 1–85

The encodings of artt. 1–85 often take the outcome of another article as a
parameter (`esercizioImpresa`, `mezzoTrasportoNuovo`, `aliquotaPct`,
`percentualeDetraibile`, `casoArt64c2`, …). This file computes those inputs
from the target article's own encoding. Each wired definition carries the
`@fonte` of the declaration it wires and a line `@collega <act> <art> <comma>`
naming the provision the input now comes from. Existing signatures are kept;
each wired variant is proved equal (`rfl`) to the original applied to the
target's result.

Inventory: `data/collegamenti/iva.tsv`.
-/
namespace LeanLeggi.Codice.Iva.Collegamenti
open LeanLeggi.Codice LeanLeggi.Codice.Iva

/-! ## Art. 1 — scope, from artt. 3, 4 and 8 -/

/-- @fonte tu_iva 1 1
@collega tu_iva 3 1
@collega tu_iva 3 4
@collega tu_iva 4 1
The scope test with «nell'esercizio di imprese» computed by art. 3 (cc. 1–4,
`operazioneDiImpresa`) and «nell'esercizio di arti e professioni» by art. 4
c. 1. Territoriality (artt. 15–23) stays an input: it depends on the kind of
operation (see the wired art. 15–20 rules below). -/
def nelCampoArt1C (tipo : TipoOperazione) (nelTerritorio : Bool) (fi : FattiImpresa) (fs : FattiSoci)
    (s4 : SoggettoArt4) (abituale4 lavoroAutonomo : Bool) : Bool :=
  nelCampoArt1 { tipo, nelTerritorio, esercizioImpresa := operazioneDiImpresa fi fs,
                 esercizioArtiProfessioni := esercizioArtiProfessioni s4 abituale4 lavoroAutonomo }

theorem nelCampoArt1C_eq (tipo : TipoOperazione) (t : Bool) (fi : FattiImpresa) (fs : FattiSoci)
    (s4 : SoggettoArt4) (a l : Bool) :
    nelCampoArt1C tipo t fi fs s4 a l =
      nelCampoArt1 ⟨tipo, t, operazioneDiImpresa fi fs, esercizioArtiProfessioni s4 a l, false⟩ := rfl

/-- A professional (art. 4) supplying in Italy is in scope; a non-commercial
entity's occasional supply to non-members is not. -/
theorem nelCampoArt1C_es :
    nelCampoArt1C .prestazioneServizi true
      ⟨.personaFisica, false, false, false, false, false, false⟩ ⟨false, false, false, false, false, false⟩
      .personaFisica true true = true ∧
    nelCampoArt1C .cessioneBeni true
      ⟨.altroEnte, true, true, false, false, false, false⟩ ⟨false, false, false, false, false, false⟩
      .altro false false = false := by decide

/-- @fonte tu_iva 1 2
@collega tu_iva 8 1
@collega tu_iva 8 6
The intra-EU acquisition is relevant when art. 8 c. 1 (with cc. 2–3) taxes
it and it is not excluded by art. 8 c. 6. -/
def acquistoIntraRilevanteC (fa : FattiAcquistoIntra) (fe : FattiEsclusioneIntra) : Bool :=
  acquistoIntraTassato fa && !nonAcquistoIntra fe

def nelCampoC (regimeDefinitivo : Bool) (f : FattiOperazione) (fa : FattiAcquistoIntra)
    (fe : FattiEsclusioneIntra) : Bool :=
  nelCampo regimeDefinitivo { f with acquistoIntraRilevante := acquistoIntraRilevanteC fa fe }

theorem nelCampoC_eq (r : Bool) (f : FattiOperazione) (fa : FattiAcquistoIntra) (fe : FattiEsclusioneIntra) :
    nelCampoC r f fa fe = nelCampo r { f with acquistoIntraRilevante := acquistoIntraRilevanteC fa fe } := rfl

/-! ## Art. 8 cc. 4–6 feeding artt. 6, 8, 39, 98, 143 -/

/-- @fonte tu_iva 8 6
@collega tu_iva 8 4
@collega tu_iva 8 5
The exclusion of c. 6 c) does not cover «mezzi di trasporto nuovi» (c. 4) and
goods «soggetti ad accisa» (c. 5): the flag computed from those commi. -/
def mezzoNuovoOAccisaC (m : Option Mezzo) (p : Prodotto) : Bool :=
  (m.map mezzoNuovo).getD false || soggettoAccisa p

/-- @fonte tu_iva 8 6
@collega tu_iva 8 4
@collega tu_iva 8 5
Art. 8 c. 6 with the vehicle and excise tests computed. -/
def nonAcquistoIntraC (fe : FattiEsclusioneIntra) (m : Option Mezzo) (p : Prodotto) : Bool :=
  nonAcquistoIntra { fe with mezzoNuovoOAccisa := mezzoNuovoOAccisaC m p }

theorem nonAcquistoIntraC_eq (fe : FattiEsclusioneIntra) (m : Option Mezzo) (p : Prodotto) :
    nonAcquistoIntraC fe m p = nonAcquistoIntra { fe with mezzoNuovoOAccisa := mezzoNuovoOAccisaC m p } := rfl

/-- A sub-threshold non-taxable entity buying wine (excise good) still makes an
intra-EU acquisition; buying furniture it does not. -/
theorem nonAcquistoIntraC_es :
    nonAcquistoIntraC { soggettoSottosoglia := true } none .bevandaAlcolica = false ∧
    nonAcquistoIntraC { soggettoSottosoglia := true } none .altro = true := by decide

/-- @fonte tu_iva 8 1
@collega tu_iva 8 4
Art. 8 c. 1 with the c. 3 e) / c. 4 new-means-of-transport test computed. -/
def acquistoIntraTassatoC (fa : FattiAcquistoIntra) (m : Option Mezzo) : Bool :=
  acquistoIntraTassato { fa with mezzoTrasportoNuovo := (m.map mezzoNuovo).getD false }

theorem acquistoIntraTassatoC_eq (fa : FattiAcquistoIntra) (m : Option Mezzo) :
    acquistoIntraTassatoC fa m = acquistoIntraTassato { fa with mezzoTrasportoNuovo := (m.map mezzoNuovo).getD false } :=
  rfl

/-- @fonte tu_iva 6 1
@collega tu_iva 8 4
@collega tu_iva 8 5
Distance sales with the c. 3 a) («mezzi di trasporto nuovi», art. 8 c. 4) and
the excise test of the recipient (art. 8 c. 5) computed. -/
def fattiVenditaDistanzaC (trasportoACuraFornitore : Bool) (partenza : Option Nat) (arrivo : Nat)
    (d : DestinatarioVD) (p : Prodotto) (m : Option Mezzo) (installazione : Bool) : FattiVenditaDistanza :=
  { trasportoACuraFornitore, partenza, arrivo, destinatario := d, beniAccisa := soggettoAccisa p,
    mezzoTrasportoNuovo := (m.map mezzoNuovo).getD false, installazione }

def venditaDistanzaIntraUEC (trasporto : Bool) (partenza : Option Nat) (arrivo : Nat)
    (d : DestinatarioVD) (p : Prodotto) (m : Option Mezzo) (installazione : Bool) : Bool :=
  venditaDistanzaIntraUE (fattiVenditaDistanzaC trasporto partenza arrivo d p m installazione)

/-- A new scooter sold at distance is not a distance sale (art. 6 c. 3 a)); a
used one is. -/
theorem venditaDistanzaC_mezzo :
    venditaDistanzaIntraUEC true (some 1) 2 .privato .altro
      (some { tipo := .veicolo, cilindrataCc := 125, mesiDaImmatricolazione := 1 }) false = false ∧
    venditaDistanzaIntraUEC true (some 1) 2 .privato .altro
      (some { tipo := .veicolo, cilindrataCc := 125, kmPercorsi := 9000, mesiDaImmatricolazione := 9 }) false = true := by
  decide

/-- @fonte tu_iva 39 2
@collega tu_iva 8 4
c. 2 a): onerous supply of a «mezzo di trasporto nuovo» of art. 8 c. 4. -/
def assimilataCessioneIntraC (oneroso : Bool) (m : Option Mezzo) (invio : Option InvioBeniPropri) : Bool :=
  assimilataCessioneIntra (oneroso && (m.map mezzoNuovo).getD false) invio

theorem assimilataCessioneIntraC_eq (o : Bool) (m : Option Mezzo) (i : Option InvioBeniPropri) :
    assimilataCessioneIntraC o m i = assimilataCessioneIntra (o && (m.map mezzoNuovo).getD false) i := rfl

/-! ## Art. 7 — platforms, from art. 6; feeding artt. 6 c. 4, 37 c. 3, 41 c. 4 -/

/-- @fonte tu_iva 7 1 a
@collega tu_iva 6 1
Lettera a) with «vendite a distanza intraunionali» decided by art. 6 c. 1. -/
def piattaformaLetteraAC (f : FattiVenditaDistanza) (cessioneInternaANonSoggetto fornitoreNonStabilitoUE : Bool) :
    Bool :=
  piattaformaLetteraA (venditaDistanzaIntraUE f) cessioneInternaANonSoggetto fornitoreNonStabilitoUE

/-- @fonte tu_iva 7 1 b
@collega tu_iva 6 2
Lettera b) with «vendite a distanza di beni importati» decided by art. 6 c. 2. -/
def piattaformaLetteraBC (f : FattiVenditaDistanza) (valoreIntrinseco : Euro) : Bool :=
  piattaformaLetteraB (venditaDistanzaImportati f) valoreIntrinseco

/-- @fonte tu_iva 7 1
@collega tu_iva 6 1
@collega tu_iva 6 2
Who is deemed to supply, with a) and b) computed from art. 6. -/
def cedenteEffettivoC (facilitata : Bool) (f : FattiVenditaDistanza)
    (cessioneInternaANonSoggetto fornitoreNonStabilitoUE : Bool) (valoreIntrinseco : Euro) : Cedente :=
  cedenteEffettivo facilitata (piattaformaLetteraAC f cessioneInternaANonSoggetto fornitoreNonStabilitoUE)
    (piattaformaLetteraBC f valoreIntrinseco)

/-- @fonte tu_iva 6 4
@collega tu_iva 7 1
«Per le cessioni di cui all'articolo 7» the transport goes to the platform's
supply: the art. 7 case is the one where the platform is the deemed supplier. -/
def trasportoImputatoAllaPiattaformaC (facilitata : Bool) (f : FattiVenditaDistanza)
    (cessioneInterna fornitoreNonUE : Bool) (valore : Euro) : Bool :=
  trasportoImputatoAllaPiattaforma (cedenteEffettivoC facilitata f cessioneInterna fornitoreNonUE valore == .piattaforma)

/-- @fonte tu_iva 37 3
@collega tu_iva 7 1 a
Supplies to a platform «che si considera cessionario e rivenditore … ai
sensi dell'articolo 7, comma 1, lettera a)». -/
def esenteVersoPiattaformaC (facilitata : Bool) (f : FattiVenditaDistanza)
    (cessioneInterna fornitoreNonUE : Bool) : Bool :=
  esenteVersoPiattaforma (facilitata && piattaformaLetteraAC f cessioneInterna fornitoreNonUE)

/-- @fonte tu_iva 41 4
@collega tu_iva 7 1
Chain rules do not apply to distance sales through a deemed-reseller
platform (art. 7). -/
def catenaApplicabileC (facilitata : Bool) (f : FattiVenditaDistanza) (cessioneInterna fornitoreNonUE : Bool)
    (valore : Euro) : Bool :=
  catenaApplicabile (cedenteEffettivoC facilitata f cessioneInterna fornitoreNonUE valore == .piattaforma)

/-- Goods shipped from Germany (1) to an Italian consumer (2) by a non-EU seller
through a platform: the platform is the deemed supplier, the transport is
imputed to it, the seller's supply to it is exempt and art. 41 is off. -/
theorem piattaforma_catena :
    let f : FattiVenditaDistanza := ⟨true, some 1, 2, .privato, false, false, false⟩
    cedenteEffettivoC true f false true 0 = .piattaforma ∧
    trasportoImputatoAllaPiattaformaC true f false true 0 = true ∧
    esenteVersoPiattaformaC true f false true = true ∧
    catenaApplicabileC true f false true 0 = false := by decide

/-! ## Art. 10 cc. 3, 6 — free services, from art. 58 c. 1 c) -/

/-- @fonte tu_iva 10 6
@collega tu_iva 58 1 c
a) vehicles «per il cui acquisto … la detrazione dell'imposta e' stata
operata in funzione della percentuale di cui all'articolo 58, comma 1,
lettera c)»: the vehicle is a c) good whose percentage was the limited 40 %
(full deduction under c) for exclusive business use is not «in funzione
della percentuale»). -/
def veicoloDetrazioneArt58c1cC (veicolo : Bool) (f : FattiAcquirente58) : Bool :=
  veicolo && percentualeDetraibileArt58 .c_veicolo f == 40

def esclusoC6C (veicolo : Bool) (f : FattiAcquirente58) (cellulare : Bool) (quotaDetratta quotaUso : Nat) : Bool :=
  esclusoC6 (veicoloDetrazioneArt58c1cC veicolo f) cellulare quotaDetratta quotaUso

/-- @fonte tu_iva 10 3
@collega tu_iva 10 6
The c. 6 exclusion computed rather than taken as a flag. -/
def servizioGratuitoImponibileC (s : ServizioGratuito) (veicolo : Bool) (f : FattiAcquirente58)
    (cellulare : Bool) (quotaDetratta quotaUso : Nat) : Bool :=
  servizioGratuitoImponibile { s with esclusoC6 := esclusoC6C veicolo f cellulare quotaDetratta quotaUso }

theorem servizioGratuitoImponibileC_eq (s : ServizioGratuito) (v : Bool) (f : FattiAcquirente58) (c : Bool) (a b : Nat) :
    servizioGratuitoImponibileC s v f c a b =
      servizioGratuitoImponibile { s with esclusoC6 := esclusoC6 (veicoloDetrazioneArt58c1cC v f) c a b } := rfl

/-- A company car (40 % deduction) lent to an employee is not a taxable free
service; an agent's car (100 %) is. -/
theorem auto_dipendente :
    servizioGratuitoImponibileC ⟨true, 100000, true, false, false, false⟩ true {attivitaPropria := false} false 0 0 = false ∧
    servizioGratuitoImponibileC ⟨true, 100000, true, false, false, false⟩ true
      {attivitaPropria := false, agenteRappresentante := true} false 0 0 = true := by decide

/-! ## Artt. 15–20 — territoriality, from art. 2 -/

/-- @fonte tu_iva 15 2
@collega tu_iva 2 1 e
The «parte di un trasporto di passeggeri effettuata all'interno della Unione
europea» decided by art. 2 c. 1 e) from the stops. -/
def cessioneABordoInItaliaC (scali : List Scalo) (partenzaInItalia : Bool) : Bool :=
  cessioneABordoInItalia (parteInUE scali) partenzaInItalia

/-- @fonte tu_iva 18 1
@collega tu_iva 2 1 e
d) restaurant services on board, with the EU part decided by art. 2 c. 1 e). -/
def ristorazioneABordoC (scali : List Scalo) (partenzaInItalia : Bool) : ServizioArt18 :=
  .d_ristorazioneABordo (parteInUE scali) partenzaInItalia

/-- @fonte tu_iva 17 1
@collega tu_iva 17 2
@collega tu_iva 2 1 d
The general rule with the B2B/B2C status from c. 2 and «stabilito nel
territorio dello Stato» from art. 2 c. 1 d) for both parties. -/
def servizioInItaliaGeneraleC (c : FattiCommittente) (committente prestatore : FattiStabilimento) : Bool :=
  servizioInItaliaGenerale (committenteSoggettoPassivo c) (stabilitoInItalia committente) (stabilitoInItalia prestatore)

theorem servizioInItaliaGeneraleC_eq (c : FattiCommittente) (a b : FattiStabilimento) :
    servizioInItaliaGeneraleC c a b =
      servizioInItaliaGenerale (committenteSoggettoPassivo c) (stabilitoInItalia a) (stabilitoInItalia b) := rfl

/-- Facts on the hire of a means of transport. -/
structure NoleggioMezzo where
  natante : Bool
  giorni : Nat
  messoADisposizioneInItalia : Bool
  utilizzatoInUE : Bool
  messoADisposizioneExtraUE : Bool
  utilizzatoInItalia : Bool
  committenteDomiciliatoInItalia : Bool
  committenteExtraUE : Bool

/-- @fonte tu_iva 18 1
@fonte tu_iva 20 1
@collega tu_iva 2 1 g
Hire of means of transport: «a breve termine» (art. 2 c. 1 g), 30 days, 90
for boats) goes to art. 18 c. 1 e) whoever the customer; otherwise, for non-
taxable customers, art. 20 c. 1 e) (pleasure boats: f), not modelled here);
long-term B2B hire falls back on art. 17 (`none`). -/
def quotaNoleggioMezzo (c : Committente) (n : NoleggioMezzo) : Option (Int × Int) :=
  if breveTermine n.natante n.giorni then
    some (quotaInItaliaArt18 (.e_noleggioBreve n.messoADisposizioneInItalia n.utilizzatoInUE
      n.messoADisposizioneExtraUE n.utilizzatoInItalia))
  else match c with
    | .nonSoggettoPassivo =>
        if n.natante then none
        else some (quotaInItaliaArt20 (.e_noleggioLungo n.committenteDomiciliatoInItalia n.utilizzatoInUE
          n.committenteExtraUE n.utilizzatoInItalia))
    | .soggettoPassivo => none

/-- A car hired in Italy for 20 days by a French consumer is taxed in Italy
(art. 18); for 40 days it is taxed where the consumer lives (art. 20 e)). -/
theorem noleggio_breve_lungo :
    quotaNoleggioMezzo .nonSoggettoPassivo ⟨false, 20, true, true, false, false, false, false⟩ = some (1, 1) ∧
    quotaNoleggioMezzo .nonSoggettoPassivo ⟨false, 40, true, true, false, false, false, false⟩ = some (0, 1) := by decide

/-- @fonte tu_iva 16 3
@collega tu_iva 16 4
The c. 4 exclusion computed from the 10,000 euro test. -/
def venditaDistanzaInItaliaC (arrivoInItalia cedenteAltroStato : Bool) (s : SogliaDiecimila) : Bool :=
  venditaDistanzaInItalia arrivoInItalia (soglia16c4 cedenteAltroStato s)

theorem venditaDistanzaInItaliaC_eq (a c : Bool) (s : SogliaDiecimila) :
    venditaDistanzaInItaliaC a c s = venditaDistanzaInItalia a (soglia16c4 c s) := rfl

/-! ## Art. 21 c. 3 — boat-hire declaration, rate from art. 34 c. 3 -/

/-- @fonte tu_iva 21 3
@collega tu_iva 34 3
The hire of a boat takes «l'aliquota … applicabile alla cessione dei beni»
locati (art. 34 c. 3): the rate is computed from the boat's table entry. -/
def esitoDichiarazioneDiportoC (d : DichiarazioneDiporto) (corrispettivo : Euro)
    (voceBarca : Option Allegati.VoceTabellaA) : Euro × Euro × Bool :=
  esitoDichiarazioneDiporto d corrispettivo (Allegati.aliquotaServizioSuBeniVoce voceBarca)

theorem esitoDichiarazioneDiportoC_es :
    esitoDichiarazioneDiportoC ⟨50, 80, false, true, true, true⟩ 1000000 none = (0, 66000, false) := by decide

/-! ## Art. 24 — moment of the operation -/

/-- @fonte tu_iva 24 3
@collega tu_iva 10 3
Self-supplied services are those of «articolo 10, comma 3, primo periodo»:
the flag computed from art. 10 c. 3. -/
def effettuazioneServizioC (pagamento : Option Giorno) (s : ServizioGratuito) (periodico : Bool)
    (giornoResa : Giorno) (meseResa : Mese) : Option (Giorno ⊕ Mese) :=
  effettuazioneServizio pagamento (servizioGratuitoImponibile s) periodico giornoResa meseResa

/-- @fonte tu_iva 24 5
@collega tu_iva 72 4 b
The deferred chargeability «per le cessioni di beni di cui all'articolo 72,
comma 4, lettera b)»: an invoice under the triangular regime of art. 72 c. 4
b). -/
def esigibilitaDifferitaFattura (t : TempoFattura) (altra : EsigibilitaDifferita) : EsigibilitaDifferita :=
  if t == .b_triangolare then .art72c4b else altra

/-! ## Artt. 27–33 — taxable amount -/

/-- @fonte tu_iva 27 3
@collega tu_iva 28 1
@collega tu_iva 28 2
@collega tu_iva 56 5
@collega tu_iva 57 1
The normal value of art. 28 (comparable price, else purchase price or cost,
else costs), and «detrazione limitata» of the customer and supplier read as a
pro-rata percentage below 100 under art. 57 (`none` = no exempt operations). -/
def baseConValoreNormaleC (corrispettivo : Euro) (prezzoComparabile : Option Euro) (beni : Bool)
    (prezzoAcquisto : Option Euro) (costo spese : Euro) (gruppo : Bool)
    (opsCessionario opsCedente : Option OperazioniAnno) (esente beniAiDipendenti : Bool) : Euro :=
  let limitata := fun (o : Option OperazioniAnno) => (o.map fun o => decide (percentualeDetrazione o < 100)).getD false
  baseConValoreNormale
    { corrispettivo, valoreNormale := valoreNormale prezzoComparabile beni prezzoAcquisto costo spese, gruppo,
      cessionarioDetrazioneLimitata := limitata opsCessionario, cedenteDetrazioneLimitata := limitata opsCedente,
      esente, beniAiDipendenti }

/-- A bank (pro rata 20 %) buying from its group at 60 for a normal value of
100 is taxed on 100. -/
theorem valoreNormale_banca :
    baseConValoreNormaleC 6000 (some 10000) true none 0 0 true (some ⟨2000, 8000, 0, 0⟩) none false false = 10000 ∧
    baseConValoreNormaleC 6000 (some 10000) true none 0 0 true (some ⟨10000, 0, 0, 0⟩) none false false = 6000 := by
  decide

/-- @fonte tu_iva 27 5
@collega tu_iva 58 1
The «percentuale di detrazione» of a good bought under art. 58. -/
def baseBeniDetrazioneRidottaC (base : Euro) (b : BeneArt58) (f : FattiAcquirente58) : Euro :=
  baseBeniDetrazioneRidotta base (percentualeDetraibileArt58 b f)

/-- Resale of a car bought with 40 % deduction: base 40 % of the price. -/
theorem auto_rivenduta : baseBeniDetrazioneRidottaC 1000000 .c_veicolo {attivitaPropria := false} = 400000 := by decide

/-- @fonte tu_iva 27 6
@collega tu_iva 34 2
Multi-purpose vouchers: the VAT netted out at the rate of the goods (art. 34). -/
def baseBuonoMultiusoC (corrispettivoBuono : Option Euro) (valoreMonetario : Euro)
    (voce : Option Allegati.VoceTabellaA) (usato totale : Int) : Euro :=
  baseBuonoMultiuso corrispettivoBuono valoreMonetario (Allegati.aliquotaIva voce) usato totale

/-- @fonte tu_iva 30 2
@collega tu_iva 28 1
@collega tu_iva 28 2
The residues' «valore normale» computed by art. 28. -/
def residuiTassatiSeparatamenteC (prezzoComparabile prezzoAcquisto : Option Euro) (costo : Euro)
    (corrispettivoDenaro : Euro) : Bool :=
  residuiTassatiSeparatamente (valoreNormale prezzoComparabile true prezzoAcquisto costo 0) corrispettivoDenaro

/-- @fonte tu_iva 32 1
@collega tu_iva 27 1
@collega tu_iva 29 1
@collega tu_iva 8 5
Base of intra-EU acquisitions: artt. 27–29 computed, plus excise on the goods
of art. 8 c. 5. -/
def baseAcquistoIntraC (corrispettivo oneriSpese debitiAccollati integrazioniTerzi : Euro)
    (esclusioni : ComponentiCorrispettivo) (p : Prodotto) (accisa : Euro) : Euro :=
  let base27 := baseImponibile corrispettivo oneriSpese debitiAccollati integrazioniTerzi
  baseAcquistoIntra (baseNetta { esclusioni with lordo := base27 }) accisa (soggettoAccisa p)

theorem baseAcquistoIntraC_es :
    baseAcquistoIntraC 100000 5000 0 0 { lordo := 0, interessiMoratoriPenali := 1000 } .alcole 20000 = 124000 := by
  decide

/-- @fonte tu_iva 33 1
@collega tu_iva 34 1
@collega tu_iva 34 2
Import tax at the rate of art. 34 for the goods' table entry. -/
def impostaImportazioneC (f : FattiImport) (voce : Option Allegati.VoceTabellaA)
    (beneTabellaB : Option Allegati.BeneTabellaB := none) : Euro :=
  impostaImportazione f (Allegati.aliquotaIva voce beneTabellaB)

theorem impostaImportazioneC_es :
    impostaImportazioneC ⟨100000, 5000, 1000, 0, none⟩ (some (.parteII .n12_margarina)) = 4240 ∧
    impostaImportazioneC ⟨100000, 5000, 1000, 0, none⟩ none = 23320 := by decide

/-! ## Artt. 37–38 — exemptions -/

/-- @fonte tu_iva 37 1 t
@collega tu_iva 38 1
Cosmetic surgery is exempt under t) only as art. 38 c. 1 allows (after l.
191/2023: therapeutic purpose and medical certificate). -/
def esenteTC (p : PrestazioneSanitaria) (dopoL191 finalitaTerapeutica : Bool) : Bool :=
  esenteT { p with attestazioneTerapeutica := chirurgiaEsteticaEsente dopoL191 p.attestazioneTerapeutica finalitaTerapeutica }

theorem esenteTC_es :
    esenteTC ⟨true, true, true⟩ true false = false ∧ esenteTC ⟨true, true, true⟩ true true = true := by decide

/-- @fonte tu_iva 37 1 gg
@collega tu_iva 56 2
@collega tu_iva 58 1
«beni acquistati o importati senza il diritto alla detrazione totale … ai
sensi degli articoli 56, 58 e 59»: full deduction = deductible use (art. 56
c. 2) at 100 % under art. 58 c. 1 (art. 59 adjustments aside). -/
def detrazioneTotaleSpettataC (u : Utilizzo) (b : BeneArt58) (f : FattiAcquirente58) : Bool :=
  detraibileUtilizzo u && percentualeDetraibileArt58 b f == 100

def esenteGGC (u : Utilizzo) (b : BeneArt58) (f : FattiAcquirente58) : Bool :=
  esenteGG (detrazioneTotaleSpettataC u b f)

/-- Resale of a business car bought at 40 %: exempt under gg); of a lorry used
for taxable operations: not. -/
theorem esenteGG_auto :
    esenteGGC .imponibili .c_veicolo {attivitaPropria := false} = true ∧
    esenteGGC .imponibili .altro {attivitaPropria := false} = false := by decide

/-- @fonte tu_iva 37 2
@collega tu_iva 57 1
@collega tu_iva 57 2
The members' «percentuale di detrazione di cui all'articolo 57» computed from
each member's operations in the three previous years. -/
def consorzioEsenteC (opsTriennioSoci : List (List OperazioniAnno)) (corrispettivi costi : Euro) : Bool :=
  consorzioEsente (opsTriennioSoci.map fun l => l.map fun o => (percentualeDetrazione o).toNat) corrispettivi costi

theorem consorzioEsenteC_es :
    consorzioEsenteC [[⟨5, 95, 0, 0⟩, ⟨10, 90, 0, 0⟩, ⟨0, 100, 0, 0⟩]] 100 100 = true ∧
    consorzioEsenteC [[⟨5, 95, 0, 0⟩, ⟨11, 89, 0, 0⟩, ⟨0, 100, 0, 0⟩]] 100 100 = false := by decide

/-! ## Artt. 42–47 — non-taxable operations and plafond -/

/-- @fonte tu_iva 42 1
@collega tu_iva 45 1
@collega tu_iva 48 1
@collega tu_iva 49 1
«non imponibile ai sensi degli articoli 45, 48 e 49» computed from those
articles' encodings (`none` = the operation is not of that kind). -/
def nonImponibileArt45_48_49C (e : Option Esportazione) (o48 : Option OperazioneArt48)
    (s49 : Option (ServizioInternazionale × Bool × Bool)) : Bool :=
  (e.map esportazioneNonImponibile).getD false || (o48.map assimilataEsportazione).getD false ||
    (s49.map fun (s, i, b) => servizioInternazionaleNonImponibile s i b).getD false

def regimeAcquistoIntraC (regimeCessioneInterna : Regime) (e : Option Esportazione)
    (o48 : Option OperazioneArt48) (s49 : Option (ServizioInternazionale × Bool × Bool)) : Regime :=
  regimeAcquistoIntra regimeCessioneInterna (nonImponibileArt45_48_49C e o48 s49)

/-- @fonte tu_iva 44 1
@collega tu_iva 45 1 d
@collega tu_iva 48 1
@collega tu_iva 37 1 n
a): imports by a habitual exporter within the plafond (art. 45 c. 1 d)) or of
art. 48 goods «sempreche' ricorrano le condizioni»; c): «oro da investimento di
cui all'articolo 37, comma 1, lettera n)». -/
def importazioneLetteraAC (e : Option Esportazione) (o48 : Option OperazioneArt48) : ImportazioneNonSoggetta :=
  .a_plafondEAssimilate ((e.map esportazioneNonImponibile).getD false || (o48.map assimilataEsportazione).getD false)

def importazioneLetteraCC (oro : Option FormaOro) (attestazione : Bool) : ImportazioneNonSoggetta :=
  .c_esenteOArt52 ((oro.map oroDaInvestimento).getD false) attestazione

/-- An investment-gold bar imported without the customs attestation is taxed;
silver is not investment gold and needs none. -/
theorem import_oro :
    importazioneNonSoggetta (importazioneLetteraCC (some (.lingotto 1000000 999 true)) false) = false ∧
    importazioneNonSoggetta (importazioneLetteraCC none false) = true := by decide

/-- @fonte tu_iva 39 6
@fonte tu_iva 45 2
@fonte tu_iva 45 6
@collega tu_iva 39 6
@collega tu_iva 45 6
The plafond of art. 45 c. 2 with its base from art. 39 c. 6 (exports plus
intra-EU supplies plus artt. 48–49 operations) and the art. 133 bar of art.
45 c. 6. (The three bases of artt. 39 c. 6, 45 c. 2 and 47 c. 1 diverge:
`AnomalieA.plafond_basi_divergenti`.) -/
def plafondC (esportazioni cessioniIntra altre48_49 riesportati altriAcquisti ricevuteA : Euro)
    (dichiarazione regimeArt133 : Bool) (data : Nat) : Plafond :=
  { esportazioniAnnoPrecedente := ammontarePlafond esportazioni cessioniIntra altre48_49,
    acquistiRiesportatiTalQuali := riesportati, altriAcquisti, cessioniRicevuteLetteraA := ricevuteA,
    dichiarazioneIntento := dichiarazione, regimeAgricolo := plafondPrecluso regimeArt133 data }

/-- @fonte tu_iva 45 1
@collega tu_iva 45 2
d) supplies to a habitual exporter «nei limiti» of the c. 2 plafond. -/
def esportatoreAbitualeC (fabbricato : Bool) (p : Plafond) : Esportazione :=
  .d_esportatoreAbituale fabbricato (entroPlafond p)

theorem plafond_agricolo :
    esportazioneNonImponibile (esportatoreAbitualeC false (plafondC 1000 0 0 0 500 0 true false 20270101)) = true ∧
    esportazioneNonImponibile (esportatoreAbitualeC false (plafondC 1000 0 0 0 500 0 true true 20270101)) = false := by
  decide

/-- @fonte tu_iva 46 1 a
@collega tu_iva 62 1
@collega tu_iva 62 2
The «volume d'affari» of art. 62 (with the art. 109 c. 2 reduction at the
given rate for retail takings), minus the operations c. 1 a) leaves out. -/
def volumeAffariRettificatoC (ops esclusi : List OperazioneVA) (aliquotaCorrispettivi : Int) : Euro :=
  volumeAffari ops (aliquotaCorrispettivi, 100 + aliquotaCorrispettivi) -
    volumeAffari esclusi (aliquotaCorrispettivi, 100 + aliquotaCorrispettivi)

/-- @fonte tu_iva 47 1
@collega tu_iva 47 1
@collega tu_iva 46 1 a
Purchase without tax with the plafond computed by art. 47 from the year's
operations. -/
def acquistoInSospensioneC (f : FattiEsportatoreAbituale) (d : DichiarazioneIntento)
    (esportazioniAC art48 art49 cessioniIntra giaUtilizzato importo : Euro) : Bool :=
  acquistoInSospensione f d (plafondArt47 esportazioniAC art48 art49 cessioniIntra) giaUtilizzato importo

/-- @fonte tu_iva 49 1
@collega tu_iva 49 3
b) goods transport is non-taxable only for the customers of c. 3. -/
def trasportoBeniC (c : CommittenteTrasporto) : ServizioInternazionale :=
  .b_trasportoBeni (committenteQualificato c)

theorem trasportoBeniC_es :
    servizioInternazionaleNonImponibile (trasportoBeniC .esportatore) false false = true ∧
    servizioInternazionaleNonImponibile (trasportoBeniC .altro) false false = false := by decide

/-! ## Artt. 53–55 — warehouses, rivalsa -/

/-- @fonte tu_iva 53 7
@collega tu_iva 34 2
@collega tu_iva 47 1
Extraction tax at the art. 34 rate of the goods; «conPlafond» from the art.
46–47 test. -/
def impostaEstrazioneC (e : Estrazione) (voce : Option Allegati.VoceTabellaA)
    (fa : FattiEsportatoreAbituale) (d : DichiarazioneIntento) (plafond giaUtilizzato : Euro) : Option Euro :=
  let importo := e.ultimaCessione.getD e.valoreIntroduzione + e.serviziGiacenza
  impostaEstrazione { e with conPlafond := acquistoInSospensione fa d plafond giaUtilizzato importo }
    (Allegati.aliquotaIva voce)

/-- @fonte tu_iva 54 6
@collega tu_iva 54 7
The «caso C7» computed by c. 7. -/
def dichiarazioneIntentoCarburantiAmmessaC (autotrasportatore gasolio deposito venditoreNonEscluso : Bool) : Bool :=
  dichiarazioneIntentoCarburantiAmmessa (casoC7 autotrasportatore gasolio deposito venditoreNonEscluso)

/-- @fonte tu_iva 55 1
@collega tu_iva 34 2
Rivalsa at the rate of art. 34. -/
def rivalsaC (base : Euro) (voce : Option Allegati.VoceTabellaA) (beneTabellaB : Option Allegati.BeneTabellaB := none) : Euro :=
  rivalsa base (Allegati.aliquotaIva voce beneTabellaB)

/-- @fonte tu_iva 55 2
@collega tu_iva 109 2
«diminuito della percentuale indicata nell'articolo 109, comma 2»: art. 109
c. 2 divides the takings by 100 + rate, multiplies by 100 and rounds «per
difetto o per eccesso, al centesimo di euro». For the four rates it lists
(4, 5, 10, 22) the base is that of `ParteB.scorporo`; for any other rate
art. 109 c. 2 gives no divisor and the same fraction rate/(100 + rate) is
applied with the rounding of `scorporo` (art. 55). -/
def scorporoC (prezzo : Euro) (aliquota : Int) : Euro :=
  match ParteB.scorporo prezzo aliquota with
  | some (imponibile, _) => imponibile
  | none => scorporo prezzo (aliquota, 100 + aliquota)

/-- For the rates of art. 109 c. 2 the art. 55 c. 2 base is the art. 109 c. 2
taxable share, rounding included: 3 cents at 22 % give a base of 2 cents
(3 / 1.22 = 2.46). The anomaly once stated here (a one-cent gap between
artt. 55 and 109) came from the truncation chosen by the encoding, not from
the text, which sends art. 55 to the art. 109 c. 2 computation. -/
theorem scorporoC_art109 (p : Euro) (a : Int) (h : [4, 5, 10, 22].contains a = true) :
    some (scorporoC p a) = (ParteB.scorporo p a).map (·.1) := by
  unfold scorporoC ParteB.scorporo
  rw [if_pos h]
  rfl

theorem scorporoC_esempio : scorporoC 12200 22 = 10000 ∧ scorporoC 3 22 = 2 ∧ scorporoC 1 22 = 1 := by
  decide

/-- @fonte tu_iva 55 3
@collega tu_iva 5 2 d
@collega tu_iva 5 2 e
@collega tu_iva 10 3
Rivalsa is optional for the free supplies and self-supply of art. 5 c. 2 d), e)
and the services of art. 10 c. 3 first period, computed from those commi. -/
def rivalsaObbligatoriaC (gratuita : Option CessioneGratuita) (autoconsumo : Option (Bool × Bool))
    (servizio : Option ServizioGratuito) : Bool :=
  rivalsaObbligatoria ((gratuita.map cessioneGratuitaImponibile).getD false ||
    (autoconsumo.map fun (d, o) => autoconsumoImponibile d o).getD false ||
    (servizio.map servizioGratuitoImponibile).getD false)

/-! ## Artt. 56–63 — deduction -/

/-- @fonte tu_iva 56 5
@collega tu_iva 57 1
@collega tu_iva 57 2
Provisional deduction at the previous year's art. 57 percentage, adjusted to
the current year's. -/
def detrazioneProRataC (impostaAcquisti : Euro) (annoPrecedente annoCorrente : OperazioniAnno) : Euro × Euro :=
  detrazioneProRata impostaAcquisti (percentualeDetrazione annoPrecedente) (percentualeDetrazione annoCorrente)

theorem detrazioneProRataC_es :
    detrazioneProRataC 10000 ⟨80, 20, 0, 0⟩ ⟨70, 30, 0, 0⟩ = (8000, -1000) := by decide

/-- @fonte tu_iva 58 1
@collega tu_iva 58 1 c
d) fuel and running costs of a vehicle «nella stessa misura» as the vehicle:
the percentage computed for the vehicle's own letter. -/
def carburantiC (mezzo : BeneArt58) (f : FattiAcquirente58) (pagamentoTracciato : Bool) : BeneArt58 :=
  .d_carburantiGestione (percentualeDetraibileArt58 mezzo f) pagamentoTracciato

theorem carburanti_auto :
    percentualeDetraibileArt58 (carburantiC .c_veicolo {attivitaPropria := false} true) {attivitaPropria := false} = 40 ∧
    percentualeDetraibileArt58 (carburantiC .a_aeromobile {attivitaPropria := false, professionista := true} true)
      {attivitaPropria := false} = 0 := by decide

/-- @fonte tu_iva 58 1
@collega tu_iva 37 1 h
h) residential buildings: deductible for those who let them under the exempt
regime of art. 37 c. 1 h) affecting their pro rata. -/
def abitativoC (costruttrice : Bool) (locazione : FattiImmobile) (proRata : Bool) : BeneArt58 :=
  .h_abitativo costruttrice (locazioneEsente locazione && proRata)

/-- @fonte tu_iva 59 3
@collega tu_iva 57 1
The year's percentage computed by art. 57. -/
def rettificaProRataC (imposta : Euro) (percentualeOperata : Int) (anno : OperazioniAnno) (opzione : Bool) : Euro :=
  rettificaProRata imposta percentualeOperata (percentualeDetrazione anno) opzione

/-- @fonte tu_iva 62 2
@collega tu_iva 109 2
Retail takings net of the art. 109 c. 2 reduction for their rate, computed
as art. 109 c. 2 does («arrotondando … al centesimo», via `scorporoC`) for
each recorded amount, not by truncating the fraction. -/
def volumeAffariC (ops : List OperazioneVA) (aliquotaCorrispettivi : Int) : Euro :=
  somma ((ops.filter fun o => !o.beneAmmortizzabile && !o.passaggioInterno).map fun o =>
    if o.corrispettivoLordo then scorporoC o.importo aliquotaCorrispettivi else o.importo)

/-- With no retail takings recorded gross, the wired volume equals the
original encoding for any reduction fraction. -/
theorem volumeAffariC_senza_corrispettivi (ops : List OperazioneVA) (a : Int)
    (h : ∀ o ∈ ops, o.corrispettivoLordo = false) :
    volumeAffariC ops a = volumeAffari ops (a, 100 + a) := by
  unfold volumeAffariC volumeAffari
  congr 1
  apply List.map_congr_left
  intro o ho
  have := h o (List.mem_filter.mp ho).1
  simp [this]

/-- @fonte tu_iva 63 4
@collega tu_iva 133 2
The art. 133 activity is separate «fermo restando il disposto del comma 2»:
the producer test of art. 133 c. 2. -/
def agricoltura133C (p : ParteB.ProduttoreAgricolo) : AttivitaSeparataObbligatoria :=
  .agricoltura133 (ParteB.eProduttoreAgricolo p)

/-! ## Artt. 64–67 — debtor -/

/-- @fonte tu_iva 64 2
@collega tu_iva 17 2
@collega tu_iva 2 1 d
Reverse charge for non-residents: the customer is a taxable person (art. 17
c. 2, including b), c) entities) established in Italy (art. 2 c. 1 d)). -/
def debitoreNonResidenteC (cedenteNonResidente : Bool) (c : FattiCommittente) (s : FattiStabilimento) : Debitore :=
  debitoreNonResidente cedenteNonResidente (committenteSoggettoPassivo c == .soggettoPassivo && stabilitoInItalia s)

/-- @fonte tu_iva 64 5
@collega tu_iva 37 1 n
c. 5 «oro da investimento» per art. 37 c. 1 n). -/
def operazioneOroC (purezza : Nat) (oro : FormaOro) : OperazioneReverseCharge :=
  .oro purezza (oroDaInvestimento oro)

/-- @fonte tu_iva 64 6
@collega tu_iva 65 1
d) logistics services, except to the art. 65 bodies (split payment). -/
def logisticaC (f : FattiSplit) : OperazioneReverseCharge :=
  .d_logistica (f.soggetto == .pa || soggettoSplitC2 f.soggetto)

/-- @fonte tu_iva 64 11
@collega tu_iva 64 10
The option applies «nelle more» of c. 6 d): effectiveness from c. 10. -/
def debitoreLogisticaC (o : OpzioneLogistica) (autorizzazioneConsiglioUE : Bool) : Debitore :=
  debitoreLogistica o (efficaciaLogistica autorizzazioneConsiglioUE)

/-- @fonte tu_iva 65 3
@fonte tu_iva 65 1
@collega tu_iva 65 3
Split payment with the derogation's validity computed by c. 3. -/
def splitPaymentC (f : FattiSplit) (scadenzaDeroga giorno : Giorno) : Bool :=
  splitPayment { f with derogaUEVigente := art65Vigente scadenzaDeroga giorno }

/-! ## Artt. 72–73 — invoices -/

/-- @fonte tu_iva 72 5
@collega tu_iva 64 2
The self-invoice case is the art. 64 c. 2 reverse charge. -/
def autofatturaNonResidenteC (cedenteNonResidente : Bool) (c : FattiCommittente) (s : FattiStabilimento) :
    String × Nat :=
  autofatturaNonResidente (debitoreNonResidenteC cedenteNonResidente c s == .cessionario)

/-- @fonte tu_iva 73 1
@collega tu_iva 73 2
@collega tu_iva 73 3
@collega tu_iva 72 7
@collega tu_iva 39 1 a
Simplified invoice with the c. 3 limit computed and the c. 2 exclusions read
from art. 39 (intra-EU supply) and art. 72 c. 7 a) («inversione contabile»). -/
def semplificataAmmessaC (totale : Euro) (rettificativa : Bool) (limiteDecreto : Option Euro)
    (settoreSenzaLimite : Bool) (cessioneIntra : Option FattiCessioneIntra)
    (debitoreAltroStatoUE fuoriUE finanziariaEsclusa : Bool) : Bool :=
  let esclusa : Option EsclusaSemplificata :=
    if (cessioneIntra.map cessioneIntraNonImponibile).getD false then some .a_cessioneIntra
    else if annotazioneC7 debitoreAltroStatoUE fuoriUE finanziariaEsclusa == some .inversioneContabile then
      some .b_inversioneContabileUE
    else none
  semplificataAmmessa totale rettificativa (limiteSemplificata limiteDecreto settoreSenzaLimite) esclusa

theorem semplificataC_es :
    semplificataAmmessaC 9000 false none false none false false false = true ∧
    semplificataAmmessaC 9000 false none false none true false false = false ∧
    semplificataAmmessaC 30000 false (some 40000) false none false false false = true := by decide

/-! ## Artt. 82–84 — takings -/

/-- @fonte tu_iva 82 1
@collega tu_iva 81 1
@collega tu_iva 62 1
The retailer's art. 81 status and «volume d'affari» (art. 62) computed. -/
def esercenteC (attivita : Option AttivitaMinuto) (ops : List OperazioneVA) (aliquota : Int)
    (carburanti distributori esoneratoDM opzione2018 : Bool) : Esercente :=
  { attivitaArt81 := attivita.isSome, volumeAffari := volumeAffariC ops aliquota, carburanti,
    distributoriAutomatici := distributori, esoneratoDM, opzioneEntro2018 := opzione2018 }

/-- @fonte tu_iva 84 1
@collega tu_iva 82 1
Certification by the art. 82 transmission when that obligation runs. -/
def certificazioneRichiestaC (e : Esercente) (data : Nat) (esonero trasportoCollettivo : Bool) : Certificazione :=
  certificazioneRichiesta (obbligoCorrispettiviTelematici e data) esonero trasportoCollettivo

/-- @fonte tu_iva 84 2
@collega tu_iva 81 2
Those exempted from invoicing by the art. 81 c. 2 decree. -/
def esoneroCertificazioneC (esoneratoDecretoC2 categoriaIndividuataArt81c2 : Bool) : Bool :=
  esoneroCertificazione esoneratoDecretoC2 (estensioneDecreto categoriaIndividuataArt81c2).isSome

theorem certificazione_es :
    certificazioneRichiestaC (esercenteC (some .a_commercioMinuto) [] 22 false false false false) 20270101 false false
      = .trasmissioneTelematica := by decide

end LeanLeggi.Codice.Iva.Collegamenti
