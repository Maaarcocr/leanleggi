import LeanLeggi.Codice.Adempimenti.Art001_018
import LeanLeggi.Codice.Adempimenti.Art019_031
import LeanLeggi.Codice.Adempimenti.Art032_048
import LeanLeggi.Codice.Adempimenti.Art061_077
import LeanLeggi.Codice.Adempimenti.Art109_119
import LeanLeggi.Codice.Adempimenti.Art049_060
import LeanLeggi.Codice.Adempimenti.Art091_108
import LeanLeggi.Codice.Adempimenti.Art193_200
import LeanLeggi.Codice.Adempimenti.Art253_258
import LeanLeggi.Codice.Adempimenti.Art364_368
import LeanLeggi.Codice.Adempimenti.Art348_363
import LeanLeggi.Codice.Adempimenti.Art259_263
import LeanLeggi.Codice.ImposteRedditi.Art01_10
import LeanLeggi.Codice.ImposteRedditi.Art011_018
import LeanLeggi.Codice.ImposteRedditi.Art027_045
import LeanLeggi.Codice.ImposteRedditi.Art076_080
import LeanLeggi.Codice.ImposteRedditi.Art081_093
import LeanLeggi.Codice.ImposteRedditi.Art149_156
/-!
# TU adempimenti → TU imposte sui redditi

Declarations of the TU adempimenti that take a TU redditi result as input
(a rate, an income, a regime, a class of subjects) wired to the TU redditi
encoding. Wired variants end in `C`; each has a theorem that it is the
original applied to the target's result.
-/
namespace LeanLeggi.Codice.Collegamenti.AdempimentiRedditi
open LeanLeggi.Codice
open LeanLeggi.Codice.Adempimenti
open LeanLeggi.Codice.ImposteRedditi.ParteA (scaglioniIrpef entroLimitiAgrari AttivitaAgricola
  redditoProfessionale impresaComma2 soggettoArt66 redditoImpresaMinore Lettera76)

/-! ## Art. 104 c. 2: rates of the substitute tax above 85,000 euro -/

/-- Marginal IRPEF rate, in percent, at `base`: the tax of art. 11 c. 1 on
one more euro. -/
def aliquotaMarginaleIrpef (base : Euro) : Nat := (scaglioniIrpef (base + 100) - scaglioniIrpef base).toNat

/-- «l'aliquota di cui all'articolo 11, comma 1, lettera c)» (over 50,000
euro), read off the art. 11 brackets. -/
def aliquotaArt11c1c : Nat := aliquotaMarginaleIrpef 5000000

/-- «l'aliquota di cui all'articolo 86», read off the art. 86 c. 1 tax on one
euro. -/
def aliquotaArt86 : Nat := (ImposteRedditi.ParteB.A86.imposta 100).toNat

theorem aliquoteTUIR : aliquotaArt11c1c = 43 ∧ aliquotaArt86 = 24 := by decide

/-- @fonte tu_adempimenti 104 2 a
@collega tu_imposte_redditi 11 1 c -/
def aliquotaOltreSogliaIrpefC : Nat := aliquotaOltreSogliaIrpef aliquotaArt11c1c

/-- @fonte tu_adempimenti 104 2 b
@collega tu_imposte_redditi 86 1 -/
def aliquotaOltreSogliaIresC : Nat := aliquotaOltreSogliaIres aliquotaArt86

theorem aliquotaOltreSogliaIrpefC_eq : aliquotaOltreSogliaIrpefC = aliquotaOltreSogliaIrpef aliquotaArt11c1c := rfl
theorem aliquotaOltreSogliaIresC_eq : aliquotaOltreSogliaIresC = aliquotaOltreSogliaIres aliquotaArt86 := rfl

/-- @fonte tu_adempimenti 104 2
@collega tu_imposte_redditi 11 1 c
@collega tu_imposte_redditi 86 1
Substitute tax on the agreed excess, with the rate above 85,000 euro taken
from TU redditi art. 11 c. 1 c) for IRPEF payers and art. 86 for IRES
payers. -/
def impostaSostitutivaC (eccedenza : Euro) (p : Nat) (soggettoIres sogliaApplicabile : Bool) : Euro :=
  impostaSostitutiva eccedenza p (if soggettoIres then aliquotaOltreSogliaIresC else aliquotaOltreSogliaIrpefC)
    sogliaApplicabile

theorem impostaSostitutivaC_eq (e : Euro) (p : Nat) (i s : Bool) :
    impostaSostitutivaC e p i s =
      impostaSostitutiva e p (if i then aliquotaArt86 else aliquotaArt11c1c) s := by
  cases i <;> rfl

/-- 100,000 euro of excess, prior score 8.5: 8,500 + 6,450 (IRPEF) or
8,500 + 3,600 (IRES). -/
example : impostaSostitutivaC 10000000 85 false true = 850000 + 645000 := by decide
example : impostaSostitutivaC 10000000 85 true true = 850000 + 360000 := by decide

/-! ## Artt. 98–99: the base incomes of the concordato -/

/-- @fonte tu_adempimenti 98 1
@collega tu_imposte_redditi 56 1
Proposed self-employment income: the income of TU redditi art. 56 c. 1
(fees received less expenses paid) without the items a)–d). -/
def redditoAutonomoBaseC (compensi spese : Euro) (c : ComponentiEscluseAutonomo) : Euro :=
  redditoAutonomoBase (redditoProfessionale compensi spese) c

theorem redditoAutonomoBaseC_eq (r s : Euro) (c : ComponentiEscluseAutonomo) :
    redditoAutonomoBaseC r s c = redditoAutonomoBase (redditoProfessionale r s) c := rfl

example : redditoAutonomoBaseC 10000000 3000000 ⟨500000, 0, 0, 0⟩ = 6500000 := by decide

/-- @fonte tu_adempimenti 99 1
@collega tu_imposte_redditi 75 1
For minor businesses («relativamente alle imprese minori, all'articolo 75»)
the business income is that of TU redditi art. 75 c. 1 (cash-basis
difference plus the listed items); for the others art. 65 refers to the IRES
rules, whose result stays an input. -/
def redditoImpresaMinoreBaseC (ricavi proventi spese autoconsumo proventiArt99 plusvalenze sopravvenienze
    minusvalenze : Euro) (c : ComponentiEscluseImpresa) : Euro :=
  redditoImpresaBase
    (redditoImpresaMinore ricavi proventi spese autoconsumo proventiArt99 plusvalenze sopravvenienze minusvalenze) c

theorem redditoImpresaMinoreBaseC_eq (a b c d e f g h : Euro) (x : ComponentiEscluseImpresa) :
    redditoImpresaMinoreBaseC a b c d e f g h x = redditoImpresaBase (redditoImpresaMinore a b c d e f g h) x := rfl

/-- Art. 99 c. 1 a) excludes the realised gains, contingent gains and losses
that art. 75 c. 1 adds in: a minor business's proposed income is its cash
result. -/
example : redditoImpresaMinoreBaseC 20000000 0 12000000 0 0 1000000 0 0 ⟨1000000, 0, 0⟩ = 8000000 := by decide

/-! ## Art. 253 c. 8: deductions from synthetic income -/

/-- @fonte tu_adempimenti 253 8
@fonte tu_adempimenti 258 4
@collega tu_imposte_redditi 10 1
«sono deducibili i soli oneri previsti dall'articolo 10»: each charge
deductible under TU redditi art. 10 c. 1 (with its caps, the 2 % cap of m)
computed on the synthetic income). -/
def imponibileSinteticoC (sintetico contributiSanitariArt53 : Euro) (oneri : List ImposteRedditi.OnereSostenuto) :
    Euro :=
  ParteB.imponibileSintetico sintetico
    (oneri.foldl (fun s o => s + ImposteRedditi.deducibile sintetico contributiSanitariArt53 o) 0)

theorem imponibileSinteticoC_eq (x c : Euro) (l : List ImposteRedditi.OnereSostenuto) :
    imponibileSinteticoC x c l =
      ParteB.imponibileSintetico x (l.foldl (fun s o => s + ImposteRedditi.deducibile x c o) 0) := rfl

/-- 60,000 euro synthetic income, 2,000 euro of NGO gifts: only 1,200 (2 %)
deductible. -/
example : imponibileSinteticoC 6000000 0 [{ tipo := .m_ong, importo := 200000 }] = 5880000 := by decide

/-! ## Art. 27 c. 3 ← art. 154 TU redditi -/

/-- @fonte tu_adempimenti 27 3
@collega tu_imposte_redditi 154 1
@collega tu_imposte_redditi 154 3
Entities «soggetti alla determinazione forfetaria del reddito ai sensi del
comma 1 dell'articolo 154»: the option is active and the art. 154 limits are
met (a coefficient exists for their revenues). -/
def contabilitaSuperSemplificataC (opzione154 : Bool) (ricaviAnnoPrecedente : Euro) (t : TipoAttivita) : Bool :=
  contabilitaSuperSemplificata
    (ImposteRedditi.ParteB.A154.regimeApplicabile opzione154
      (ImposteRedditi.ParteB.A154.coefficiente (t == .servizi) ricaviAnnoPrecedente).isSome)
    ricaviAnnoPrecedente t

theorem contabilitaSuperSemplificataC_eq (o : Bool) (r : Euro) (t : TipoAttivita) :
    contabilitaSuperSemplificataC o r t = contabilitaSuperSemplificata
      (ImposteRedditi.ParteB.A154.regimeApplicabile o
        (ImposteRedditi.ParteB.A154.coefficiente (t == .servizi) r).isSome) r t := rfl

/-- The thresholds of art. 27 c. 3 («15.493,71 … prestazione di servizi …
25.822,84 negli altri casi») are exactly the first bands of art. 154 c. 1 a)
and b): the super-simplified books are for entities in the lowest
coefficient band (15 % services, 10 % other). -/
theorem art27c3_prima_fascia_art154 (r : Euro) (t : TipoAttivita)
    (h : contabilitaSuperSemplificataC true r t = true) :
    ImposteRedditi.ParteB.A154.coefficiente (t == .servizi) r = some (if t == .servizi then 15 else 10) := by
  cases t <;>
    simp_all [contabilitaSuperSemplificataC, contabilitaSuperSemplificata,
      ImposteRedditi.ParteB.A154.regimeApplicabile, ImposteRedditi.ParteB.A154.coefficiente] <;> omega

/-- Two opposite presumptions for the same fact. TU adempimenti art. 23 c. 1
(applied to non-commercial entities by art. 27 c. 1): «In mancanza della
distinta annotazione dei ricavi, si considerano prevalenti le attivita'
diverse dalle prestazioni di servizi». TU redditi art. 154 c. 2 (the forfait
regime of the same entities, which art. 27 c. 3 builds on): «In mancanza
della distinta annotazione dei ricavi si considerano prevalenti le attivita'
di prestazioni di servizi». A non-commercial entity with mixed activities
and no separate recording is a non-service business for its accounting
regime and a service business for its forfait coefficient; art. 27 c. 3,
which needs one of the two kinds to pick its threshold, says neither. -/
theorem prevalenza_opposta (ricavi : Euro) :
    attivitaPrevalente none none = .altre ∧
    ImposteRedditi.ParteB.A154.prevalenteServizi ricavi 0 false = true := by
  constructor <;> rfl

/-! ## Art. 19 c. 4 ← art. 34 c. 2 b) TU redditi -/

/-- @fonte tu_adempimenti 19 4
@collega tu_imposte_redditi 34 2 b
Breeders «fuori dell'ipotesi di cui all'articolo 34, comma 2, lettera b)»:
the art. 34 test (feed at least one quarter from the land) is computed. -/
def obbligoScrittureAllevamentoC (allevatore : Bool) (quotaMangimiDalTerreno : ImposteRedditi.ParteA.Quota) : Bool :=
  obbligoScrittureAllevamento allevatore (entroLimitiAgrari (.allevamento quotaMangimiDalTerreno))

theorem obbligoScrittureAllevamentoC_eq (a : Bool) (q : ImposteRedditi.ParteA.Quota) :
    obbligoScrittureAllevamentoC a q = obbligoScrittureAllevamento a (entroLimitiAgrari (.allevamento q)) := rfl

example : obbligoScrittureAllevamentoC true (1, 5) = true ∧ obbligoScrittureAllevamentoC true (1, 4) = false := by
  decide

/-! ## Art. 24 c. 2 ← art. 64 c. 2 c) TU redditi -/

/-- @fonte tu_adempimenti 24 2
@collega tu_imposte_redditi 64 2 c
«I soggetti indicati nell'articolo 64, comma 2, lettera c)»: snc, sas and
permanent establishments of non-resident individuals with land income from
agricultural activities (art. 64 c. 2 c) alone, a) and b) set to false). -/
def obbligoRegistroAnimaliC (t : TipoSoggetto) (stabileOrgNonResidentePF redditoTerreniAgricolo allevatore : Bool) :
    Bool :=
  obbligoRegistroAnimaliArt64 (impresaComma2 false false t stabileOrgNonResidentePF redditoTerreniAgricolo) allevatore

theorem obbligoRegistroAnimaliC_eq (t : TipoSoggetto) (s r a : Bool) :
    obbligoRegistroAnimaliC t s r a = obbligoRegistroAnimaliArt64 (impresaComma2 false false t s r) a := rfl

example : obbligoRegistroAnimaliC .snc false true true = true ∧
    obbligoRegistroAnimaliC .personaFisica false true true = false := by decide

/-! ## Art. 25 c. 1 ← art. 66 TU redditi -/

/-- @fonte tu_adempimenti 25 1
@collega tu_imposte_redditi 66 6
@collega tu_imposte_redditi 66 7
Those «che si avvalgono dei regimi di cui all'articolo 66»: a subject of art.
66 c. 6 that did not opt out under c. 7; the L. 413/1991 limb stays an input. -/
def registriAgricoltoriC (t : TipoSoggetto) (opzioneArt287 opzioneOrdinaria regimeL413 : Bool) :
    Option (List String) :=
  registriAgricoltori ((soggettoArt66 t opzioneArt287 && !opzioneOrdinaria) || regimeL413)

theorem registriAgricoltoriC_eq (t : TipoSoggetto) (a b c : Bool) :
    registriAgricoltoriC t a b c = registriAgricoltori ((soggettoArt66 t a && !b) || c) := rfl

example : registriAgricoltoriC .snc false false false = none := by decide

/-! ## Art. 57 c. 1 ← art. 5 TU redditi -/

/-- The partnerships of TU redditi art. 5, after its c. 3 assimilations. -/
def soggettoArt5 (t : TipoSoggetto) (costituitaAllUnanimita oggettoCommerciale : Bool) : Bool :=
  match ImposteRedditi.equiparazione t costituitaAllUnanimita oggettoCommerciale with
  | .societaSemplice | .snc | .sas => true
  | _ => false

/-- @fonte tu_adempimenti 57 1
@collega tu_imposte_redditi 5 3
Partnerships «indicate nell'articolo 5 … le societa' e le associazioni ad esse
equiparate a norma dello stesso articolo» file a return: shipping companies,
de facto companies and professional associations are assimilated by art. 5
c. 3. -/
def obbligoDichiarazioneSocietaPersoneC (t : TipoSoggetto) (unanimita oggettoCommerciale : Bool) : Bool :=
  obbligoDichiarazioneSocietaPersone (soggettoArt5 t unanimita oggettoCommerciale)

theorem obbligoDichiarazioneSocietaPersoneC_eq (t : TipoSoggetto) (u o : Bool) :
    obbligoDichiarazioneSocietaPersoneC t u o = obbligoDichiarazioneSocietaPersone (soggettoArt5 t u o) := rfl

example : obbligoDichiarazioneSocietaPersoneC .associazioneProfessionale false false = true ∧
    obbligoDichiarazioneSocietaPersoneC .societaDiCapitali false false = false := by decide

/-! ## Art. 364 c. 11 ← artt. 5, 82, 124, 125 TU redditi -/

/-- @fonte tu_adempimenti 364 11
@fonte tu_adempimenti 365 11
@fonte tu_adempimenti 365-bis 11
@collega tu_imposte_redditi 5 3
@collega tu_imposte_redditi 82 1 a
The entity may pay for its members when it is an art. 5 partnership, or an
art. 82 c. 1 a) company whose income is attributed to members under artt.
124–125 (the option is an input). -/
def puoVersareEnteC (t : TipoSoggetto) (unanimita oggettoCommerciale : Bool)
    (e : ImposteRedditi.ParteB.A82.Ente) (opzione124o125 : Bool) : Bool :=
  ParteB.puoVersareEnte
    (soggettoArt5 t unanimita oggettoCommerciale || (ImposteRedditi.ParteB.A82.letteraA e && opzione124o125))

theorem puoVersareEnteC_eq (t : TipoSoggetto) (u o : Bool) (e : ImposteRedditi.ParteB.A82.Ente) (p : Bool) :
    puoVersareEnteC t u o e p =
      ParteB.puoVersareEnte (soggettoArt5 t u o || (ImposteRedditi.ParteB.A82.letteraA e && p)) := rfl

example : puoVersareEnteC .societaDiCapitali false false ⟨.srl, true, true⟩ true = true := by decide

/-! ## Art. 200 c. 1 ← art. 82 TU redditi -/

/-- @fonte tu_adempimenti 200 1
@collega tu_imposte_redditi 82 3
Parent companies «residenti nel territorio dello Stato ai sensi dell'articolo
82»: residence computed by art. 82 c. 3. -/
def obbligoCbCControllanteC (f : ImposteRedditi.ParteB.A82.FattiResidenzaEnte) (s : ParteB.SocietaGruppo) : Bool :=
  ParteB.obbligoCbCControllante { s with residenteArt82 := ImposteRedditi.ParteB.A82.residente f }

theorem obbligoCbCControllanteC_eq (f : ImposteRedditi.ParteB.A82.FattiResidenzaEnte) (s : ParteB.SocietaGruppo) :
    obbligoCbCControllanteC f s =
      ParteB.obbligoCbCControllante { s with residenteArt82 := ImposteRedditi.ParteB.A82.residente f } := rfl

/-! ## Artt. 11 c. 1, 18 c. 1 ← art. 76 c. 1 TU redditi -/

/-- «redditi di cui alle lettere da d) a i) dell'articolo 76, comma 1». -/
def letteraDaDaI : Lettera76 → Bool
  | .d | .e | .f | .g | .h | .i => true
  | _ => false

/-- @fonte tu_adempimenti 11 1
@collega tu_imposte_redditi 76 1 d
@collega tu_imposte_redditi 76 1 i
Certificates by notaries and intermediaries for operations that «possono
generare redditi di cui alle lettere da d) a i) dell'articolo 76, comma 1»:
the letter of art. 76 under which the operation falls is the input. -/
def obbligoCertificazioneIntermediarioC (opzione306o307 : Bool) (lettere : List Lettera76)
    (nonImponibileNonResidente : Bool) : Bool :=
  obbligoCertificazioneIntermediario opzione306o307 (lettere.any letteraDaDaI) nonImponibileNonResidente

theorem obbligoCertificazioneIntermediarioC_eq (o : Bool) (l : List Lettera76) (n : Bool) :
    obbligoCertificazioneIntermediarioC o l n = obbligoCertificazioneIntermediario o (l.any letteraDaDaI) n := rfl

/-- Crypto-asset gains (art. 76 c. 1 i)) are within the range; lottery
prizes (l)) are not. -/
example : obbligoCertificazioneIntermediarioC false [.i] false = true ∧
    obbligoCertificazioneIntermediarioC false [.l] false = false := by decide

/-- @fonte tu_adempimenti 18 1
@collega tu_imposte_redditi 76 1 i
Transfers «effettuate in cripto-attivita' di cui all'articolo 76, comma 1,
lettera i)»: the operation is a crypto operation when it falls under letter i). -/
def trasferimentoDaTrasmettereC (versoODallEstero : Bool) (lettera : Option Lettera76) (importo : Euro)
    (o : OrdinanteArt18) (esonero : Bool) : Bool :=
  trasferimentoDaTrasmettere versoODallEstero (lettera == some .i) importo o esonero

theorem trasferimentoDaTrasmettereC_eq (v : Bool) (l : Option Lettera76) (i : Euro) (o : OrdinanteArt18) (e : Bool) :
    trasferimentoDaTrasmettereC v l i o e = trasferimentoDaTrasmettere v (l == some .i) i o e := rfl

/-- Art. 11 c. 1 and art. 18 c. 1 meet: every transfer art. 18 must report
is a crypto operation that, under art. 11 c. 1, also triggers the
certificate of the intermediaries involved (art. 76 c. 1 i) is within d)–i)). -/
theorem art18_implica_art11 (v : Bool) (l : Option Lettera76) (i : Euro) (o : OrdinanteArt18) (e : Bool)
    (h : trasferimentoDaTrasmettereC v l i o e = true) :
    obbligoCertificazioneIntermediarioC false l.toList false = true := by
  cases l with
  | none => simp [trasferimentoDaTrasmettereC, trasferimentoDaTrasmettere] at h
  | some x =>
    cases x <;> simp_all [trasferimentoDaTrasmettereC, trasferimentoDaTrasmettere,
      obbligoCertificazioneIntermediarioC, obbligoCertificazioneIntermediario, letteraDaDaI]

/-! ## Art. 64 c. 1 ← art. 57 ← TU redditi art. 5 -/

/-- @fonte tu_adempimenti 64 1
@collega tu_adempimenti 57 1
@collega tu_imposte_redditi 5 3
«Le persone fisiche nonche' le societa' o le associazioni di cui all'articolo
57»: natural persons, or the partnerships of TU redditi art. 5 (as computed
for art. 57). -/
def obbligoTelematicoC (t : TipoSoggetto) (unanimita oggettoCommerciale senzaSostitutoPer730 : Bool) : Bool :=
  obbligoTelematico (t == .personaFisica || soggettoArt5 t unanimita oggettoCommerciale) senzaSostitutoPer730

theorem obbligoTelematicoC_eq (t : TipoSoggetto) (u o s : Bool) :
    obbligoTelematicoC t u o s = obbligoTelematico (t == .personaFisica || soggettoArt5 t u o) s := rfl

example : obbligoTelematicoC .societaDiFatto false true false = true := by decide

/-! ## Art. 111 ← TU redditi artt. 5, 124, 125 -/

/-- Entity whose income goes to its members: an art. 5 partnership, or an
art. 82 c. 1 a) company under the art. 124/125 option (the option is an
input). -/
def entitaTrasparente (t : TipoSoggetto) (unanimita oggettoCommerciale : Bool)
    (e : ImposteRedditi.ParteB.A82.Ente) (opzione124o125 : Bool) : Bool :=
  soggettoArt5 t unanimita oggettoCommerciale || (ImposteRedditi.ParteB.A82.letteraA e && opzione124o125)

/-- @fonte tu_adempimenti 111 1
@collega tu_imposte_redditi 5 3
@collega tu_imposte_redditi 82 1 a
Art. 110 extends to partners «di soggetti di cui agli articoli 5, 124 e 125»:
the entity's class is computed. -/
def ammessoArt111C (isaOCausaEsclusione regimeArt27 forfetario socio : Bool) (t : TipoSoggetto)
    (unanimita oggettoCommerciale : Bool) (e : ImposteRedditi.ParteB.A82.Ente) (opzione124o125 : Bool) : Bool :=
  ammessoArt111 isaOCausaEsclusione regimeArt27 forfetario
    (socio && entitaTrasparente t unanimita oggettoCommerciale e opzione124o125)

theorem ammessoArt111C_eq (a b c s : Bool) (t : TipoSoggetto) (u o : Bool) (e : ImposteRedditi.ParteB.A82.Ente)
    (p : Bool) :
    ammessoArt111C a b c s t u o e p = ammessoArt111 a b c (s && entitaTrasparente t u o e p) := rfl

/-! ## Art. 44 c. 1 a) ← TU redditi art. 75 ← art. 23 -/

/-- @fonte tu_adempimenti 44 1 a
@collega tu_imposte_redditi 75 1
@collega tu_adempimenti 23 1
«i soggetti indicati nell'articolo 75, commi da 1 a 3» TU redditi are those
that «secondo le disposizioni del testo unico … in materia di adempimenti e
accertamento, applicano il regime di contabilita' semplificata» (art. 75 c. 1):
the renvoi goes back to this act, art. 23 c. 1 (partnerships and sole
traders within 500,000 / 800,000 euro of revenues). -/
def puoOptareOrdinariaC (s : SoggettoContabile) (ricavi : Euro) (t : TipoAttivita) : Bool :=
  puoOptareOrdinaria (esoneroOrdinaria s ricavi t)

theorem puoOptareOrdinariaC_eq (s : SoggettoContabile) (r : Euro) (t : TipoAttivita) :
    puoOptareOrdinariaC s r t = puoOptareOrdinaria (esoneroOrdinaria s r t) := rfl

example : puoOptareOrdinariaC .imprenditoreIndividuale 40000000 .servizi = true ∧
    puoOptareOrdinariaC .societaIres 40000000 .servizi = false := by decide

/-- @fonte tu_adempimenti 11 1
@collega tu_imposte_redditi 76 1 d
@collega tu_imposte_redditi 76 1 i
Second period of c. 1 (yearly communication of the operations), with the
d)–i) range of art. 76 c. 1 computed from the letter of the operation. -/
def obbligoComunicazioneOperazioniArt11C (opzione306o307 : Bool) (lettere : List Lettera76)
    (nonImponibileNonResidente emittente annotazioneTrasferimento : Bool) : Bool :=
  obbligoComunicazioneOperazioniArt11 opzione306o307 (lettere.any letteraDaDaI) nonImponibileNonResidente
    emittente annotazioneTrasferimento

theorem obbligoComunicazioneOperazioniArt11C_eq (o : Bool) (l : List Lettera76) (n e a : Bool) :
    obbligoComunicazioneOperazioniArt11C o l n e a =
      obbligoComunicazioneOperazioniArt11 o (l.any letteraDaDaI) n e a := rfl

/-! ## Art. 362 ← TU redditi art. 5 -/

/-- @fonte tu_adempimenti 362 1
@collega tu_imposte_redditi 5 3
A copy of the return must be kept by those keeping accounts and by the
members of the entities of TU redditi art. 5 (computed) or of spousal
businesses. -/
def obbligoCopiaDichiarazioneC (scrittureContabili socio : Bool) (t : TipoSoggetto)
    (unanimita oggettoCommerciale coniugeAziendaConiugale : Bool) : Bool :=
  ParteB.obbligoCopiaDichiarazione scrittureContabili
    ((socio && soggettoArt5 t unanimita oggettoCommerciale) || coniugeAziendaConiugale)

theorem obbligoCopiaDichiarazioneC_eq (s p : Bool) (t : TipoSoggetto) (u o c : Bool) :
    obbligoCopiaDichiarazioneC s p t u o c =
      ParteB.obbligoCopiaDichiarazione s ((p && soggettoArt5 t u o) || c) := rfl

/-! ## Art. 262 c. 4 ← TU redditi art. 93: earlier losses usable against the assessment -/

/-- Earlier losses of an IRES subject at the end of the assessed period. -/
structure PerditeAccertamento where
  /-- reddito imponibile declared for the period, before losses -/
  redditoDichiarato : Euro
  /-- earlier losses already used in the return -/
  usateInDichiarazione : Euro
  /-- earlier losses left unused at the end of the period -/
  residue : Euro
  /-- art. 93 c. 2: period number from incorporation (1 = first) -/
  periodo : Nat := 100
  nuovaAttivita : Bool := false

/-- @fonte tu_adempimenti 262 4
@collega tu_imposte_redditi 93 1
@collega tu_imposte_redditi 93 2
«per perdite pregresse devono intendersi quelle che erano utilizzabili alla
data di chiusura del periodo d'imposta oggetto di accertamento ai sensi degli
articoli 8 e 93»: under art. 93 c. 1 a loss is usable «in misura non
superiore all'80 per cento del reddito imponibile» of the period (in full in
the first three periods, c. 2). With the higher income the period's income is
the declared one plus the assessed increase; the usable amount is what art. 93
then allows, less what the return already used, within the unused stock. -/
def perditePregresseUtilizzabili (p : PerditeAccertamento) (maggiore : Euro) : Euro :=
  let consentite := (ImposteRedditi.ParteB.A93.utilizzoStartUp p.periodo p.nuovaAttivita
    (p.usateInDichiarazione + p.residue) (p.redditoDichiarato + maggiore)).1
  max 0 (min p.residue (consentite - p.usateInDichiarazione))

/-- @fonte tu_adempimenti 262 4
@collega tu_imposte_redditi 93 1
Art. 262 c. 4 with the earlier losses computed by art. 93. -/
def computoPerditeC (maggiore perditePeriodo : Euro) (p : PerditeAccertamento) (istanza : Bool) :
    Euro × Euro × Euro × Nat :=
  Adempimenti.ParteB.computoPerdite maggiore perditePeriodo
    (perditePregresseUtilizzabili p (maggiore - min maggiore perditePeriodo)) istanza

theorem computoPerditeC_eq (m pp : Euro) (p : PerditeAccertamento) (i : Bool) :
    computoPerditeC m pp p i = Adempimenti.ParteB.computoPerdite m pp
      (perditePregresseUtilizzabili p (m - min m pp)) i := rfl

/-- Declared 1,000, losses used 800 (the 80 % cap), 500 left; +100 assessed:
art. 93 allows 80 % of 1,100 = 880, so only 80 more can be offset and 20 of
the increase stays taxable. Passing the whole 500 to the unwired encoding
would wipe out the increase. -/
theorem computoPerditeC_tetto80 :
    computoPerditeC 100 0 ⟨1000, 800, 500, 100, false⟩ true = (20, 0, 80, 60) ∧
    Adempimenti.ParteB.computoPerdite 100 0 500 true = (0, 0, 100, 60) := by decide

/-- @fonte tu_adempimenti 262 4
@collega tu_imposte_redditi 8 3
The same rule for IRPEF taxpayers: «ai sensi degli articoli 8 e 93» also
reaches business losses of individuals and partnerships, carried forward
under art. 8 c. 3 (80 % of the income, in full for the first three periods
of a new activity; none for an snc/sas after a change of control and of
activity, art. 93 c. 3 recalled there). -/
def perditePregresseUtilizzabiliIrpef (p : PerditeAccertamento) (maggiore : Euro)
    (snc_sasCambio : Bool := false) : Euro :=
  let consentite := (ImposteRedditi.riportoPerdite (p.usateInDichiarazione + p.residue)
    (p.redditoDichiarato + maggiore) (p.nuovaAttivita && 1 ≤ p.periodo && p.periodo ≤ 3) snc_sasCambio).1
  max 0 (min p.residue (consentite - p.usateInDichiarazione))

/-- @fonte tu_adempimenti 262 4
@collega tu_imposte_redditi 8 3
Art. 262 c. 4 for an IRPEF business taxpayer. -/
def computoPerditeIrpefC (maggiore perditePeriodo : Euro) (p : PerditeAccertamento) (istanza : Bool)
    (snc_sasCambio : Bool := false) : Euro × Euro × Euro × Nat :=
  Adempimenti.ParteB.computoPerdite maggiore perditePeriodo
    (perditePregresseUtilizzabiliIrpef p (maggiore - min maggiore perditePeriodo) snc_sasCambio) istanza

/-- The same figures as the IRES example: art. 8 c. 3 and art. 93 give the
same 80 % cap; after an snc change of control nothing can be offset. -/
theorem computoPerditeIrpefC_tetto80 :
    computoPerditeIrpefC 100 0 ⟨1000, 800, 500, 100, false⟩ true =
      computoPerditeC 100 0 ⟨1000, 800, 500, 100, false⟩ true ∧
    perditePregresseUtilizzabiliIrpef ⟨1000, 800, 500, 100, false⟩ 100 true = 0 := by decide

end LeanLeggi.Codice.Collegamenti.AdempimentiRedditi
