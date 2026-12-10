import LeanLeggi.Codice.Dpr435Dl3.Dpr435Art01_16
import LeanLeggi.Codice.Dpr435Dl3.Dpr435Art17_19
import LeanLeggi.Codice.Dpr435Dl3.Dl3Art01_05
import LeanLeggi.Codice.ImposteRedditi.Art01_10
import LeanLeggi.Codice.ImposteRedditi.Art011_018
import LeanLeggi.Codice.ImposteRedditi.Art064_075
import LeanLeggi.Codice.ImposteRedditi.Art111
import LeanLeggi.Codice.ImposteRedditi.Art269_280
import LeanLeggi.Codice.Versamenti.Art001_010
import LeanLeggi.Codice.Versamenti.Art033_047
import LeanLeggi.Codice.Versamenti.Art072_088
import LeanLeggi.Codice.Adempimenti.Art019_031
import LeanLeggi.Codice.Adempimenti.Art078_090
import LeanLeggi.Codice.Adempimenti.Art091_108
import LeanLeggi.Sistema.IrpefTeoremi
/-!
# Collegamenti: D.P.R. 435/2001 and D.L. 3/2020 ↔ testi unici

Both acts stay outside the testi unici and are cited by them:

* TU versamenti art. 72 c. 4 («ai sensi dell'articolo 17 del decreto del
  Presidente della Repubblica 7 dicembre 2001, n. 435»), TU adempimenti
  art. 84 c. 2 («entro i termini di cui all'articolo 17»), art. 104 c. 5
  («Al versamento si applica l'articolo 17, comma 2»), TU imposte sui redditi
  artt. 74 c. 1, 75 c. 2, 111 c. 13 («secondo le modalita' di cui
  all'articolo 13 del decreto del Presidente della Repubblica 7 dicembre 2001,
  n. 435») and art. 280 c. 7 («senza l'applicazione dell'articolo 17, comma 2»);
* D.P.R. 435 art. 17 c. 3 cites the acconti of L. 97/1977, whose artt. 1–2 are
  repealed by TU versamenti art. 241 c. 1 e) and whose rule is TU versamenti
  art. 72; art. 17 c. 1 cites TUIR art. 5 (TU redditi art. 5);
* D.L. 3/2020 art. 1 cites TUIR artt. 13, 49, 50 (TU redditi artt. 13, 51, 52)
  and the withholding agents of D.P.R. 600/1973 artt. 23 and 29 (TU versamenti
  artt. 33 and 44); art. 3 c. 2 restates TU redditi art. 13 c. 9.

Each wired variant below carries the `@fonte` of the citing comma and
`@collega` of the target, with an `_eq` theorem to the original where the
original had a free parameter, and a `decide` example. The last section
compares the codified trattamento integrativo with the earlier hand model
`LeanLeggi.Irpef.trattIntegrativo` (`Sistema/Irpef.lean`).
-/
namespace LeanLeggi.Codice.Collegamenti.Dpr435Dl3
open LeanLeggi.Codice

/-- Dates of this act as dates of TU adempimenti. -/
def aAdempimenti (d : Dpr435Dl3.Data) : Adempimenti.Data := ⟨d.anno, d.mese, d.giorno⟩
/-- Dates of TU adempimenti as dates of this act. -/
def daAdempimenti (d : Adempimenti.Data) : Dpr435Dl3.Data := ⟨d.anno, d.mese, d.giorno⟩

/-! ## D.P.R. 435 art. 17 c. 3 ↔ TU versamenti artt. 72 and 74 (acconti) -/

/-- @fonte dpr_435_2001 17 3
@collega tu_versamenti 72 1
@collega tu_versamenti 72 4
The acconti of «legge 23 marzo 1977, n. 97» are, after TU versamenti art. 241
c. 1 e) and c. 2, those of TU versamenti art. 72: the amount is the 100 %
historical acconto of art. 72 c. 1, split 40/60 by art. 17 c. 3; for ISA
taxpayers within the decree's revenue limit art. 72 c. 4 makes it «in due rate
ciascuna nella misura del 50 per cento» («ai sensi dell'articolo 17»). -/
def rateAccontoTU (impostaNettaDichiarata : Option Euro) (impostaNettaDovutaSeOmessa : Euro)
    (soggettoISA : Bool) : Euro × Euro :=
  let a := Versamenti.accontoStorico impostaNettaDichiarata impostaNettaDovutaSeOmessa
  match Versamenti.rateAccontoISA a soggettoISA with
  | some r => r
  | none => Dpr435Dl3.Dpr435.rateAcconto a

theorem rateAccontoTU_eq (d : Option Euro) (o : Euro) :
    rateAccontoTU d o false = Dpr435Dl3.Dpr435.rateAcconto (Versamenti.accontoStorico d o) := rfl

example : rateAccontoTU (some 100000) 0 false = (40000, 60000) := by decide
example : rateAccontoTU (some 100000) 0 true = (50000, 50000) := by decide
example : rateAccontoTU none 20000 false = (0, 20000) := by decide

/-- @fonte tu_versamenti 74 4
@collega dpr_435_2001 17 3
Excess tax from the return reduces «la prima rata dell'acconto … e, per il
residuo, … la seconda rata»: the instalments are those of art. 17 c. 3. -/
def accontoNettoEccedenze (acconto eccedenza : Euro) : Euro × Euro :=
  let r := Dpr435Dl3.Dpr435.rateAcconto acconto
  Versamenti.accontoAlNettoEccedenze r.1 r.2 eccedenza

theorem accontoNettoEccedenze_eq (a e : Euro) :
    accontoNettoEccedenze a e =
      Versamenti.accontoAlNettoEccedenze (Dpr435Dl3.Dpr435.rateAcconto a).1
        (Dpr435Dl3.Dpr435.rateAcconto a).2 e := rfl

example : accontoNettoEccedenze 100000 50000 = (0, 50000) := by decide

/-! ## D.P.R. 435 art. 17 cc. 1–2 ↔ TU provisions that pay «entro il termine del saldo» -/

/-- @fonte dpr_435_2001 17 1
@collega tu_imposte_redditi 5 3
«le societa' o associazioni di cui all'articolo 5 del testo unico»: the class of
the payer read off TU redditi art. 5 (with the c. 3 assimilations of
società di armamento, società di fatto and associazioni professionali). -/
def soggettoSaldoTU (t : TipoSoggetto) (unanimita oggettoCommerciale : Bool) : Dpr435Dl3.Dpr435.SoggettoSaldo :=
  match ImposteRedditi.equiparazione t unanimita oggettoCommerciale with
  | .personaFisica => .personaFisica
  | .societaSemplice | .snc | .sas => .societaArt5
  | _ => .soggettoIres

example : soggettoSaldoTU .societaDiFatto false true = .societaArt5 := by decide
example : soggettoSaldoTU .associazioneProfessionale false false = .societaArt5 := by decide
example : soggettoSaldoTU .enteNonCommerciale false false = .soggettoIres := by decide

/-- @fonte tu_adempimenti 84 2
@collega dpr_435_2001 17 1
@collega dpr_435_2001 17 2
«Se dalla dichiarazione presentata emerge un debito, il versamento deve essere
effettuato entro i termini di cui all'articolo 17 del decreto del Presidente
della Repubblica 7 dicembre 2001, n. 435»: a natural person's precompiled
return filed in `annoPresentazione`; returns the amount due on the payment
day (30 June, or within thirty days with 0.40 %), `none` if later. -/
def debitoPrecompilata (annoPresentazione : Nat) (pagamento : Adempimenti.Data) (importo : Euro) : Option Euro :=
  Dpr435Dl3.Dpr435.importoSaldo (Dpr435Dl3.Dpr435.termineSaldoPersone annoPresentazione)
    (daAdempimenti pagamento) importo

example : debitoPrecompilata 2027 ⟨2027, 6, 30⟩ 50000 = some 50000 := by decide
example : debitoPrecompilata 2027 ⟨2027, 7, 15⟩ 50000 = some 50200 := by decide

/-- @fonte tu_adempimenti 104 5
@collega dpr_435_2001 17 1
@collega dpr_435_2001 17 2
The CPB substitute tax «e' corrisposta entro il termine di versamento del saldo
… Al versamento si applica l'articolo 17, comma 2»: the `scadenzaSaldo`
parameter of `sostitutivaTempestiva` is the art. 17 c. 1 term extended by the
thirty days of c. 2. -/
def sostitutivaCpbTempestiva (f : Dpr435Dl3.Dpr435.FattiSaldo) (versamento : Adempimenti.Data) : Bool :=
  Adempimenti.sostitutivaTempestiva versamento
    (aAdempimenti (Dpr435Dl3.Dpr435.termineDifferito (Dpr435Dl3.Dpr435.termineSaldo f)))

theorem sostitutivaCpbTempestiva_eq (f : Dpr435Dl3.Dpr435.FattiSaldo) (v : Adempimenti.Data) :
    sostitutivaCpbTempestiva f v =
      Adempimenti.sostitutivaTempestiva v (aAdempimenti (Dpr435Dl3.Dpr435.termineDifferito (Dpr435Dl3.Dpr435.termineSaldo f))) :=
  rfl

/-- @fonte tu_adempimenti 104 5
@collega dpr_435_2001 17 2
The amount of the CPB substitute tax paid on `versamento`: with the 0.40 %
increase when paid in the thirty days after the balance term. -/
def importoSostitutivaCpb (f : Dpr435Dl3.Dpr435.FattiSaldo) (versamento : Adempimenti.Data) (importo : Euro) : Option Euro :=
  Dpr435Dl3.Dpr435.importoSaldo (Dpr435Dl3.Dpr435.termineSaldo f) (daAdempimenti versamento) importo

example :
    sostitutivaCpbTempestiva { soggetto := .personaFisica, annoPresentazione := 2027,
                               chiusuraPeriodo := ⟨2026, 12, 31⟩ } ⟨2027, 7, 30⟩ = true ∧
    importoSostitutivaCpb { soggetto := .personaFisica, annoPresentazione := 2027,
                            chiusuraPeriodo := ⟨2026, 12, 31⟩ } ⟨2027, 7, 30⟩ 100000 = some 100400 := by
  decide

/-- @fonte tu_versamenti 73 1
@collega dpr_435_2001 17 1
The 20 % acconto on separately taxed income «e' effettuato nei termini … previsti
per quello a saldo delle imposte sui redditi». -/
def termineAccontoTassazioneSeparata (f : Dpr435Dl3.Dpr435.FattiSaldo) : Dpr435Dl3.Data := Dpr435Dl3.Dpr435.termineSaldo f

example :
    termineAccontoTassazioneSeparata { soggetto := .personaFisica, annoPresentazione := 2027,
                                       chiusuraPeriodo := ⟨2026, 12, 31⟩ } = ⟨2027, 6, 30⟩ := by decide

/-- @fonte tu_imposte_redditi 280 7
@collega dpr_435_2001 17 1
@collega dpr_435_2001 17 2
The art. 280 DTA fee is paid «entro il termine per il versamento a saldo delle
imposte sui redditi relativo al periodo d'imposta precedente»; for the first
period «entro il 31 luglio 2016 senza l'applicazione dell'articolo 17, comma
2». `termineTU` maps the TU redditi deadline kinds to dates (`none` for
withholding at payment). -/
def termineTU (t : ImposteRedditi.VocC.Termine) (f : Dpr435Dl3.Dpr435.FattiSaldo) : Option Dpr435Dl3.Data :=
  match t with
  | .comeIRPEF | .saldoImposteRedditi => some (Dpr435Dl3.Dpr435.termineSaldo f)
  | .allaErogazione => none

def importoCanoneDta (annoVersamento : Nat) (f : Dpr435Dl3.Dpr435.FattiSaldo) (pagamento : Dpr435Dl3.Data) (canone : Euro) :
    Option Euro :=
  if annoVersamento = 2016 then
    if Dpr435Dl3.entro pagamento ⟨2016, 7, 31⟩ then some canone else none
  else
    match termineTU ImposteRedditi.ParteC.A280.termine f with
    | some t => Dpr435Dl3.Dpr435.importoSaldo t pagamento canone
    | none => none

example :
    importoCanoneDta 2027 { soggetto := .soggettoIres, annoPresentazione := 2027,
                            chiusuraPeriodo := ⟨2026, 12, 31⟩ } ⟨2027, 7, 20⟩ 100000 = some 100400 := by
  decide

/-! ## D.P.R. 435 artt. 12–13 ↔ registers in TU adempimenti and TU redditi -/

/-- @fonte dpr_435_2001 12 1 a
@collega tu_adempimenti 22 1
The libro giornale entry replacing the register of depreciable assets is due
«nel termine stabilito per la presentazione della dichiarazione», the term of
TU adempimenti art. 22 c. 1 for the register itself. -/
def beniLibroGiornaleTempestivo (annotazione termineDichiarazione : Dpr435Dl3.Data) : Bool :=
  Adempimenti.registroBeniTempestivo (aAdempimenti annotazione) (aAdempimenti termineDichiarazione)

theorem beniLibroGiornaleTempestivo_eq (a t : Dpr435Dl3.Data) :
    beniLibroGiornaleTempestivo a t =
      Dpr435Dl3.Dpr435.registrazioniTempestive [⟨.beniAmmortizzabili, a, t⟩] := by
  simp [beniLibroGiornaleTempestivo, Adempimenti.registroBeniTempestivo, Adempimenti.entro,
    Adempimenti.Data.leB, Adempimenti.Data.chiave, aAdempimenti,
    Dpr435Dl3.Dpr435.registrazioniTempestive, Dpr435Dl3.entro, Dpr435Dl3.Data.leB,
    Dpr435Dl3.Data.chiave]

example : beniLibroGiornaleTempestivo ⟨2027, 10, 30⟩ ⟨2027, 10, 31⟩ = true := by decide

/-- @fonte dpr_435_2001 12 1
@collega tu_adempimenti 19 1
«I soggetti di cui all'articolo 13, comma primo» of D.P.R. 600/1973 (repealed
by TU adempimenti art. 367 c. 1 h)) are, by the renvoi of art. 367 c. 3, the
subjects bound to keep business books under TU adempimenti art. 19 c. 1. -/
def esoneroRegistriLibroGiornaleTU (s : Adempimenti.SoggettoContabile) (tieneLibriArt2214 : Bool)
    (annotazioni : List Dpr435Dl3.Dpr435.Annotazione) (richiesta forniti : Bool) : Bool :=
  Dpr435Dl3.Dpr435.esoneroRegistriLibroGiornale (Adempimenti.obbligatoScrittureImpresa s)
    tieneLibriArt2214 annotazioni richiesta forniti

theorem esoneroRegistriLibroGiornaleTU_eq (s : Adempimenti.SoggettoContabile) (t : Bool)
    (a : List Dpr435Dl3.Dpr435.Annotazione) (r f : Bool) :
    esoneroRegistriLibroGiornaleTU s t a r f =
      Dpr435Dl3.Dpr435.esoneroRegistriLibroGiornale (Adempimenti.obbligatoScrittureImpresa s) t a r f := rfl

example : esoneroRegistriLibroGiornaleTU .societaIres true [] false false = true ∧
    esoneroRegistriLibroGiornaleTU .professionista true [] false false = false := by decide

/-- @fonte dpr_435_2001 13 1
@collega tu_adempimenti 23 1
@collega tu_adempimenti 23 8
«I soggetti di cui all'articolo 18» of D.P.R. 600/1973 are those in
simplified accounts under TU adempimenti art. 23: snc, sas and sole traders
within the revenue threshold of c. 1, unless they opted for ordinary accounts
(c. 8). -/
def esoneroRegistroBeniSemplificataTU (s : Adempimenti.SoggettoContabile) (ricavi : Euro)
    (t : Adempimenti.TipoAttivita) (opzioneOrdinaria richiesta forniti : Bool) : Bool :=
  Dpr435Dl3.Dpr435.esoneroRegistroBeniSemplificata
    (Adempimenti.esoneroOrdinaria s ricavi t && !opzioneOrdinaria) richiesta forniti

theorem esoneroRegistroBeniSemplificataTU_eq (s : Adempimenti.SoggettoContabile) (x : Euro)
    (t : Adempimenti.TipoAttivita) (o r f : Bool) :
    esoneroRegistroBeniSemplificataTU s x t o r f =
      Dpr435Dl3.Dpr435.esoneroRegistroBeniSemplificata (Adempimenti.esoneroOrdinaria s x t && !o) r f := rfl

example : esoneroRegistroBeniSemplificataTU .imprenditoreIndividuale 30000000 .servizi false true true = true ∧
    esoneroRegistroBeniSemplificataTU .imprenditoreIndividuale 60000000 .servizi false true true = false := by
  decide

/-- @fonte dpr_435_2001 14 1
@collega tu_adempimenti 19 2
«I soggetti di cui all'articolo 19» of D.P.R. 600/1973 (arts and professions)
are those of TU adempimenti art. 19 c. 2 a) and b), whose books are those of
art. 26. -/
def esoneroRegistroBeniProfessionistiTU (s : Adempimenti.SoggettoContabile) (richiesta forniti : Bool) : Bool :=
  Dpr435Dl3.Dpr435.esoneroRegistroBeniProfessionisti
    (Adempimenti.obbligato19_2a s || Adempimenti.obbligato19_2b s) richiesta forniti

theorem esoneroRegistroBeniProfessionistiTU_eq (s : Adempimenti.SoggettoContabile) (r f : Bool) :
    esoneroRegistroBeniProfessionistiTU s r f =
      Dpr435Dl3.Dpr435.esoneroRegistroBeniProfessionisti
        (Adempimenti.obbligato19_2a s || Adempimenti.obbligato19_2b s) r f := rfl

example : esoneroRegistroBeniProfessionistiTU .associazioneProfessionale true true = true := by decide

/-- @fonte tu_imposte_redditi 75 2
@collega dpr_435_2001 13 1
@collega dpr_435_2001 13 2
Minor businesses deduct depreciation only if the register is kept, «L'indicazione
di tali quote puo' essere effettuata anche secondo le modalita'
dell'articolo 13» of D.P.R. 435: supplying the data on request counts as the
entry. -/
def ammortamentoImpresaMinoreArt13 (quota : Euro) (registroTenuto datiFornitiSuRichiesta : Bool) : Euro :=
  ImposteRedditi.ParteA.ammortamentoImpresaMinore quota
    (Dpr435Dl3.Dpr435.registroBeniTenutoSemplificata registroTenuto true datiFornitiSuRichiesta)

theorem ammortamentoImpresaMinoreArt13_eq (q : Euro) (r : Bool) :
    ammortamentoImpresaMinoreArt13 q r false = ImposteRedditi.ParteA.ammortamentoImpresaMinore q r := by
  cases r <;> rfl

example : ammortamentoImpresaMinoreArt13 50000 false true = 50000 := by decide
example : ammortamentoImpresaMinoreArt13 50000 false false = 0 := by decide

/-- @fonte tu_imposte_redditi 111 13
@collega dpr_435_2001 13 2
The grantor of a leased business who kept the register «o altro libro o
registro secondo le modalita' di cui all'articolo 13» of D.P.R. 435: the
`registroTenuto` flag of `residuoAffittuario` with art. 13 c. 2. -/
def residuoAffittuarioArt13 (costo ammortamento quoteTeoriche : Euro)
    (registroTenuto datiFornitiSuRichiesta derogaArt2561 : Bool) : Option Euro :=
  ImposteRedditi.ParteB.A111.residuoAffittuario costo ammortamento quoteTeoriche
    (Dpr435Dl3.Dpr435.registroBeniTenutoSemplificata registroTenuto true datiFornitiSuRichiesta) derogaArt2561

theorem residuoAffittuarioArt13_eq (c a q : Euro) (r d : Bool) :
    residuoAffittuarioArt13 c a q r false d = ImposteRedditi.ParteB.A111.residuoAffittuario c a q r d := by
  cases r <;> rfl

example : residuoAffittuarioArt13 100000 40000 60000 false true false = some 60000 := by decide

/-- @fonte tu_imposte_redditi 74 1
@collega dpr_435_2001 13 2
For art. 75 firms the property of art. 45 c. 2 is a business asset if
indicated in the register of depreciable assets «ovvero secondo le modalita' di
cui all'articolo 13» of D.P.R. 435: the `inInventario` flag with art. 13 c. 2. -/
def beneRelativoImpresaMinoreArt13 (merceArt94 strumentale credito indicatoRegistro datiFornitiSuRichiesta
    immobileArt45c2 : Bool) : Bool :=
  ImposteRedditi.ParteA.beneRelativoImpresaIndividuale merceArt94 strumentale credito
    (Dpr435Dl3.Dpr435.registroBeniTenutoSemplificata indicatoRegistro true datiFornitiSuRichiesta) immobileArt45c2

theorem beneRelativoImpresaMinoreArt13_eq (m s c i im : Bool) :
    beneRelativoImpresaMinoreArt13 m s c i false im =
      ImposteRedditi.ParteA.beneRelativoImpresaIndividuale m s c i im := by
  cases i <;> rfl

example : beneRelativoImpresaMinoreArt13 false false false false true true = true := by decide

/-! ## D.L. 3/2020 art. 1 ↔ TU imposte sui redditi artt. 11, 13 and TU versamenti -/

/-- @fonte dl_3_2020 1 1
@collega tu_imposte_redditi 13 1
@collega tu_imposte_redditi 51 1
@collega tu_imposte_redditi 52 1
«redditi di cui agli articoli 49, con esclusione di quelli indicati nel comma 2,
lettera a), e 50, comma 1, lettere a), b), c), c-bis), d), h-bis) e l)» of the
TUIR: after TU redditi art. 376 c. 2 these are TU art. 51 except c. 2 a) and
art. 52 c. 1 a), b), c), d), e), m), o) — exactly the list of TU art. 13 c. 1,
encoded as `fonteDetrazioneLavoro`. -/
def redditoLavoroAmmessoTU (fonti : List ImposteRedditi.ParteA.FonteLavoro) : Bool :=
  fonti.any ImposteRedditi.ParteA.fonteDetrazioneLavoro

example : redditoLavoroAmmessoTU [.pensione] = false := by decide
example : redditoLavoroAmmessoTU [.pensione, .assimilato .a] = true := by decide

/-- @fonte dl_3_2020 3 2
@collega tu_imposte_redditi 13 9
The reddito complessivo of the trattamento integrativo is that of TU redditi
art. 13 c. 9 (net of the main home) plus the exempt share of the incentivised
incomes. -/
theorem redditoComplessivoTI_eq (c q ab : Euro) :
    Dpr435Dl3.Dl3.redditoComplessivoTI c q ab = ImposteRedditi.ParteA.redditoPerDetrazioniLavoro c ab + q := by
  unfold Dpr435Dl3.Dl3.redditoComplessivoTI ImposteRedditi.ParteA.redditoPerDetrazioniLavoro
  simp only [Euro] at *
  omega

/-- Facts from which the TU encodings compute the inputs of art. 1. -/
structure FattiTrattamentoTU where
  anno : Nat
  fonti : List ImposteRedditi.ParteA.FonteLavoro
  /-- employment income of the admitted sources -/
  redditoLavoro : Euro
  complessivo : Euro
  oneriDeducibili : Euro := 0
  abitazionePrincipale : Euro := 0
  quotaEsenteAgevolati : Euro := 0
  giorniLavoro : Int
  giorniAnno : Int
  tempoDeterminato : Bool := false
  /-- the other detrazioni of the second period (art. 12, loans and
  instalments up to 2021) -/
  altreDetrazioniElencate : Euro := 0

/-- @fonte dl_3_2020 1 1
@collega tu_imposte_redditi 11 1
@collega tu_imposte_redditi 13 1
@collega tu_imposte_redditi 13 9
The inputs of art. 1 c. 1 computed by the TU encodings: gross tax on the
admitted employment income alone and on the reddito complessivo (art. 11
c. 1), the art. 13 c. 1 detrazione pro rata of the working period on the art.
13 c. 9 income, the reddito complessivo of art. 3 c. 2. -/
def fattiDaTU (g : FattiTrattamentoTU) : Dpr435Dl3.Dl3.FattiTrattamento :=
  let rDetr := ImposteRedditi.ParteA.redditoPerDetrazioniLavoro g.complessivo g.abitazionePrincipale
  let detr := ImposteRedditi.ParteA.detrazioneLavoro rDetr g.giorniLavoro g.giorniAnno g.tempoDeterminato
  { anno := g.anno
    redditoLavoroAmmesso := redditoLavoroAmmessoTU g.fonti
    impostaLordaRedditiLavoro := ImposteRedditi.ParteA.impostaLorda g.redditoLavoro 0
    detrazioneArt13c1 := detr
    giorniLavoro := g.giorniLavoro
    giorniAnno := g.giorniAnno
    redditoComplessivo :=
      Dpr435Dl3.Dl3.redditoComplessivoTI g.complessivo g.quotaEsenteAgevolati g.abitazionePrincipale
    impostaLorda := ImposteRedditi.ParteA.impostaLorda g.complessivo g.oneriDeducibili
    sommaDetrazioniElencate := detr + g.altreDetrazioniElencate }

/-- @fonte dl_3_2020 1 2
@collega tu_imposte_redditi 13 1
The trattamento integrativo with every input computed by the TU encodings. -/
def trattamentoIntegrativoTU (g : FattiTrattamentoTU) : Euro :=
  Dpr435Dl3.Dl3.trattamentoIntegrativo (fattiDaTU g)

theorem trattamentoIntegrativoTU_eq (g : FattiTrattamentoTU) :
    trattamentoIntegrativoTU g = Dpr435Dl3.Dl3.trattamentoIntegrativo (fattiDaTU g) := rfl

/-- 10,000 euro, full year: gross tax 2,300 > 1,955 − 75, full 1,200 euro. -/
example : trattamentoIntegrativoTU
    { anno := 2027, fonti := [.dipendente], redditoLavoro := 1000000, complessivo := 1000000,
      giorniLavoro := 365, giorniAnno := 365 } = 120000 := by decide

/-- 20,000 euro with 1,200 euro of other listed detrazioni (e.g. dependants):
the art. 13 c. 1 detrazione is 2,642.20 (1,910 + 1,190 × 0.6153), the gross
tax 4,600, the listed detrazioni 3,842.20 < 4,600: nothing. -/
example : trattamentoIntegrativoTU
    { anno := 2027, fonti := [.dipendente], redditoLavoro := 2000000, complessivo := 2000000,
      giorniLavoro := 365, giorniAnno := 365, altreDetrazioniElencate := 120000 } = 0 := by decide

/-- 16,000 euro with 2,000 euro of mortgage interest and family detrazioni:
art. 13 c. 1 gives 3,008.37, the listed detrazioni 5,008.37 exceed the gross
tax 3,680 by 1,328.37: capped at 1,200 euro. -/
example : trattamentoIntegrativoTU
    { anno := 2027, fonti := [.dipendente], redditoLavoro := 1600000, complessivo := 1600000,
      giorniLavoro := 365, giorniAnno := 365, altreDetrazioniElencate := 200000 } = 120000 := by decide

/-- A pensioner (TU art. 51 c. 2 a)) gets nothing. -/
example : trattamentoIntegrativoTU
    { anno := 2027, fonti := [.pensione], redditoLavoro := 1000000, complessivo := 1000000,
      giorniLavoro := 365, giorniAnno := 365 } = 0 := by decide

/-- @fonte dl_3_2020 1 3
@collega tu_versamenti 33 1
@collega tu_versamenti 44 1
@collega tu_versamenti 44 3
«I sostituti d'imposta di cui agli articoli 23 e 29» of D.P.R. 600/1973 are,
after TU versamenti art. 241 c. 1 b) and c. 2, the agents of TU versamenti
art. 33 c. 1 (from art. 23) and the State administrations and constitutional
bodies of art. 44 cc. 1 and 3 (from art. 29). -/
def sostitutoTrattamento (s : Versamenti.Sostituto) : Bool :=
  Versamenti.sostitutoArt33 s || s == .amministrazioneStato || s == .organoCostituzionale

example : sostitutoTrattamento .amministrazioneStato = true ∧ sostitutoTrattamento .altro = false := by
  decide

/-- @fonte dl_3_2020 1 3
@collega tu_versamenti 33 4
The agent «verifica in sede di conguaglio la spettanza» of the trattamento: the
year-end adjustment of TU versamenti art. 33 c. 4 (by 28 February or at the end
of the employment) together with the recovery of art. 1 c. 3. The trattamento is
not part of the tax, so the two results are separate. -/
def conguaglioConTrattamento (c : Versamenti.Conguaglio) (erogato spettante : Euro) :
    (Euro × Euro × Euro) × List Euro :=
  (Versamenti.conguaglioFineAnno c, Dpr435Dl3.Dl3.rateRecupero erogato spettante)

example :
    (conguaglioConTrattamento ⟨100000, 120000, 500000, []⟩ 120000 100000).2 =
      List.replicate 8 2500 := by decide

/-- @fonte dl_3_2020 1 4
@collega tu_versamenti 3 5
The agent's credit for the trattamento is set off «mediante l'istituto della
compensazione di cui all'articolo 17 del decreto legislativo 9 luglio 1997, n.
241», now TU versamenti art. 3 (art. 241 c. 1 t)): it is offset in the F24
section of income taxes and withholdings, letter a) of art. 3 c. 5. -/
def voceCreditoTrattamento : Versamenti.VoceF24 := .a_impostRedditiAddizionaliRitenute

example : voceCreditoTrattamento ∈ Versamenti.vociVersamentoUnitario := by decide

/-! ## The hand model `LeanLeggi.Irpef.trattIntegrativo` against the codified rule

`Sistema/Irpef.lean` models D.L. 3/2020 art. 1 c. 1 for one taxpayer: resident
employee, whole year, open-ended contract, only employment income `r`, no main
home, no dependants, no other detrazioni, year 2027. The same taxpayer through
the codified rule is `trattamentoDipendente`. They agree on every income except
four cent values, 8,173.92–8,173.95 euro: there the hand model compares the
exact gross tax (in 1/100 of a cent, `lordaX100`) with the detrazione, while TU
redditi art. 11 c. 1 as encoded (`impostaLorda`) gives the gross tax in whole
cents, truncated. 23 % of 8,173.93 is 1,880.0039 euro: «superiore» to
1,955 − 75 = 1,880 exactly, but not once truncated to 1,880.00.

Everything else the hand model leaves out matches the scenario: the working
period (c. 2 and the 75 euro «rapportato al periodo di lavoro») is the whole
year; art. 3 c. 2 adds and removes nothing; in the 15,000–28,000 band the
listed detrazioni reduce to the art. 13 c. 1 one, and both models give 0 there
(`IrpefTeoremi.ti_zero_sopra_15000`). -/

theorem impostaLorda_eq_irpef (r : Int) (h : 0 ≤ r) :
    ImposteRedditi.ParteA.impostaLorda r 0 = LeanLeggi.Irpef.lorda r := by
  unfold ImposteRedditi.ParteA.impostaLorda ImposteRedditi.ParteA.scaglioniIrpef LeanLeggi.Irpef.lorda
    LeanLeggi.Irpef.lordaX100 pct
  simp only [Euro, Int.sub_zero, Int.max_eq_right h] at *
  split
  · rfl
  · split <;> omega

/-- The art. 13 c. 1 detrazione of TU redditi for a whole year, open-ended
contract, is the hand model's `detrDip`, for every income. -/
theorem detrazioneLavoro_eq_irpef (r : Int) :
    ImposteRedditi.ParteA.detrazioneLavoro r 365 365 false = LeanLeggi.Irpef.detrDip r := by
  unfold ImposteRedditi.ParteA.detrazioneLavoro LeanLeggi.Irpef.detrDip ImposteRedditi.ParteA.proRata
    ImposteRedditi.ParteA.applica4 ImposteRedditi.ParteA.rapporto4 LeanLeggi.Irpef.rapp4
  simp only [Euro, Bool.false_eq_true, if_false] at *
  split
  · omega
  · split
    · simp
    · split <;> simp <;> omega

/-- @fonte dl_3_2020 1 1
@collega tu_imposte_redditi 11 1
@collega tu_imposte_redditi 13 1
The hand model's taxpayer through the codified rule. -/
def trattamentoDipendente (r : Euro) : Euro :=
  trattamentoIntegrativoTU
    { anno := 2027, fonti := [.dipendente], redditoLavoro := r, complessivo := r,
      giorniLavoro := 365, giorniAnno := 365 }

private theorem trattamentoDipendente_annuo (r : Euro) :
    trattamentoDipendente r =
      Dpr435Dl3.Dl3.trattamentoIntegrativoAnnuo
        (fattiDaTU { anno := 2027, fonti := [.dipendente], redditoLavoro := r, complessivo := r,
                     giorniLavoro := 365, giorniAnno := 365 }) := by
  unfold trattamentoDipendente trattamentoIntegrativoTU Dpr435Dl3.Dl3.trattamentoIntegrativo
  simp [fattiDaTU, Dpr435Dl3.proRata]

/-- Agreement: outside 8,173.92–8,173.95 euro the codified trattamento
integrativo of the hand model's taxpayer is the hand model's. -/
theorem trattamento_coincide (r : Int) (h : ¬ (817392 ≤ r ∧ r ≤ 817395)) :
    trattamentoDipendente r = LeanLeggi.Irpef.trattIntegrativo r := by
  rw [trattamentoDipendente_annuo]
  have hf : ImposteRedditi.ParteA.fonteDetrazioneLavoro .dipendente = true := rfl
  have hp : Dpr435Dl3.proRata (75 * 100) 365 365 = 7500 := by decide
  have hi : Dpr435Dl3.Dl3.importoTrattamento 2027 = 120000 := by decide
  have hm : ImposteRedditi.ParteA.redditoPerDetrazioniLavoro r 0 = r := by
    simp [ImposteRedditi.ParteA.redditoPerDetrazioniLavoro]
  by_cases hneg : r < 0
  · have d : LeanLeggi.Irpef.detrDip r = 195500 := by
      unfold LeanLeggi.Irpef.detrDip; rw [if_pos (by omega)]
    have l : LeanLeggi.Irpef.lordaX100 r = r * 23 := by
      unfold LeanLeggi.Irpef.lordaX100; rw [if_pos (by omega)]
    have z : ImposteRedditi.ParteA.impostaLorda r 0 = 0 := by
      unfold ImposteRedditi.ParteA.impostaLorda ImposteRedditi.ParteA.scaglioniIrpef pct
      simp only [Euro, Int.sub_zero] at *
      rw [Int.max_eq_left (by omega)]; decide
    unfold Dpr435Dl3.Dl3.trattamentoIntegrativoAnnuo Dpr435Dl3.Dl3.capienza fattiDaTU
      LeanLeggi.Irpef.trattIntegrativo
    simp only [hm, z, detrazioneLavoro_eq_irpef r, d, l]
    simp [Dpr435Dl3.proRata, Dpr435Dl3.euro, redditoLavoroAmmessoTU]
    (repeat' split) <;> omega
  · have h0 : 0 ≤ r := by omega
    unfold Dpr435Dl3.Dl3.trattamentoIntegrativoAnnuo Dpr435Dl3.Dl3.capienza fattiDaTU
    simp only [hm, impostaLorda_eq_irpef r h0, detrazioneLavoro_eq_irpef r,
      Dpr435Dl3.Dl3.redditoComplessivoTI, redditoLavoroAmmessoTU]
    simp only [List.any_cons, List.any_nil, Bool.or_false, hf, hp, hi, Dpr435Dl3.euro, Bool.true_and,
      Int.add_zero, Int.sub_zero]
    simp only [Euro] at *
    unfold LeanLeggi.Irpef.trattIntegrativo
    by_cases h1 : r ≤ 1500000
    · have d : LeanLeggi.Irpef.detrDip r = 195500 := by
        unfold LeanLeggi.Irpef.detrDip; rw [if_pos h1]
      have l : LeanLeggi.Irpef.lordaX100 r = r * 23 := by
        unfold LeanLeggi.Irpef.lordaX100; rw [if_pos (by omega)]
      simp only [LeanLeggi.Irpef.lorda, d, l]
      by_cases c : r * 23 / 100 > 195500 - 7500
      · have c2 : r * 23 > (195500 - 7500) * 100 := by omega
        simp only [c, c2, h1, decide_true, Bool.not_true, Bool.false_eq_true, if_false, if_true]
        rw [if_pos (by omega)]
      · have c2 : ¬ r * 23 > (195500 - 7500) * 100 := by omega
        simp only [c, c2, decide_false, Bool.not_false, if_false, if_true]
    · by_cases h2 : r ≤ 2800000
      · have z := LeanLeggi.Irpef.ti_zero_sopra_15000 r (by omega) h2
        have lt := LeanLeggi.Irpef.ti_irraggiungibile r (by omega) h2
        unfold LeanLeggi.Irpef.trattIntegrativo at z
        rw [z]
        have : ¬ LeanLeggi.Irpef.detrDip r > LeanLeggi.Irpef.lorda r := by omega
        simp [h1, h2, this]
      · simp [h1, h2]

/-- Disagreement: from 8,173.92 to 8,173.95 euro the hand model grants the
1,200 euro, the codified rule (gross tax in whole cents) does not. -/
theorem trattamento_differisce (r : Int) (h : 817392 ≤ r ∧ r ≤ 817395) :
    trattamentoDipendente r = 0 ∧ LeanLeggi.Irpef.trattIntegrativo r = 120000 := by
  have : r = 817392 ∨ r = 817393 ∨ r = 817394 ∨ r = 817395 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

example : trattamentoDipendente 817396 = 120000 ∧ LeanLeggi.Irpef.trattIntegrativo 817396 = 120000 := by
  decide

end LeanLeggi.Codice.Collegamenti.Dpr435Dl3
