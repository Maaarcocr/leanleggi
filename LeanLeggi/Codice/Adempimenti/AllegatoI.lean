import LeanLeggi.Codice.Adempimenti.Art001_018
/-!
# TU adempimenti — Allegato I (art. 6 c. 1 b))
«Tabella degli atti per i quali non vi e' l'obbligo di indicare nella
richiesta di registrazione il numero di codice fiscale dei destinatari degli
effetti giuridici immediati dell'atto». Art. 6 c. 1 b) calls it «la tabella
di cui all'allegato 1»; the annex is headed «Allegato I».

Item numbering: `A.<art>` and `B.<art>` for the articles of parts I and II of
the registro tariff (allegato 1 to D.Lgs. 123/2025) named in sections A and B;
`A.4.1.c` and `B.1.a` where the annex names a comma or lettera.

The acts are classified by the tariff article under which they fall (and,
where the annex distinguishes, by kind); the tariff itself belongs to the TU
registro.
-/
namespace LeanLeggi.Codice.Adempimenti.Allegati
open LeanLeggi.Codice LeanLeggi.Codice.Adempimenti

/-- Acts under tariff part I art. 1 that the annex names. -/
inductive TipoArt1
  /-- «Atti o negozi relativi alla costituzione o trasferimento di servitu'
  prediali, compresi i vincoli di inedificabilita'» -/
  | servituPrediali
  /-- «Atti di concessione perpetua o a tempo indeterminato di aree, celle,
  loculi o colombari cimiteriali» -/
  | concessioneCimiterialePerpetua
  /-- «Concessioni di uso eccezionale di beni demaniali» -/
  | usoEccezionaleDemanio
  | altro
  deriving DecidableEq, Repr

/-- Exceptions to the part I art. 12 entry. -/
inductive EccezioneArt12
  /-- «atti di consenso a cancellazione di ipoteca» -/
  | consensoCancellazioneIpoteca
  /-- «atti di comodato di beni immobili o aziende» -/
  | comodatoImmobiliOAziende
  /-- «atti aventi per oggetto la negoziazione dei titoli indicati nell'art.
  8 della tabella» -/
  | negoziazioneTitoliArt8Tabella
  deriving DecidableEq, Repr

/-- The tariff article (registro, allegato 1) under which an act falls. -/
inductive AttoTariffa
  | p1_art1 (t : TipoArt1)
  | p1_art2
  /-- part I art. 4 c. 1; `letteraC` = «c) altre modifiche statutarie,
  comprese le trasformazioni e le proroghe» -/
  | p1_art4 (letteraC : Bool)
  /-- part I art. 5; `concessioneCimiterialeTempoDeterminato` = «Atti di
  concessione a tempo determinato di aree, celle, loculi, colombari
  cimiteriali» -/
  | p1_art5 (concessioneCimiterialeTempoDeterminato : Bool)
  | p1_art6
  | p1_art10
  /-- part I art. 12; `nonPatrimonialeOAttoTabella` = public deed or
  authenticated private deed «non aventi contenuto patrimoniale o aventi per
  oggetto gli atti previsti nella tabella» -/
  | p1_art12 (nonPatrimonialeOAttoTabella : Bool) (eccezione : Option EccezioneArt12)
  /-- part II art. 1; `letteraA` = lettera a) -/
  | p2_art1 (letteraA : Bool)
  | p2_art2
  | p2_art3
  | p2_art5 | p2_art6 | p2_art7 | p2_art8 | p2_art9 | p2_art10 | p2_art11 | p2_art12
  /-- any other tariff article (part I artt. 3, 7, 8, 9, 11, 13, 14; part II
  art. 4) -/
  | altro
  deriving DecidableEq, Repr

/-- A registration request: the act, its taxable base, the tax due, and the
annual (or annualised) consideration. -/
structure AttoDaRegistrare where
  atto : AttoTariffa
  baseImponibile : Euro := 0
  imposta : Euro := 0
  corrispettivoAnnuo : Euro := 0
  deriving DecidableEq, Repr

/-- «euro 774,69», in cents. -/
def soglia774 : Euro := 77469

/-- @fonte tu_adempimenti all.I A.1
«Art. 1 della tariffa: Atti o negozi relativi alla costituzione o
trasferimento di servitu' prediali, compresi i vincoli di inedificabilita'.
Atti di concessione perpetua o a tempo indeterminato di aree, celle, loculi
o colombari cimiteriali. Concessioni di uso eccezionale di beni demaniali,
quando la base imponibile non supera euro 774,69.»
@fonte tu_adempimenti all.I A.2
«Art. 2 della tariffa: Atti o negozi ivi indicati, quando la base imponibile
non supera euro 774,69.»
@fonte tu_adempimenti all.I A.4.1.c
«Art. 4, comma 1, lettera c) della tariffa: tutti gli atti ivi indicati.»
@fonte tu_adempimenti all.I A.5
«Art. 5 della tariffa: Atti di concessione a tempo determinato di aree,
celle, loculi, colombari cimiteriali. Altri atti o negozi ivi indicati,
quando la base imponibile non supera euro 774,69.»
@fonte tu_adempimenti all.I A.6
«Art. 6 della tariffa: Atti o negozi ivi indicati, quando la base imponibile
non supera euro 774,69.»
@fonte tu_adempimenti all.I A.10
«Art. 10 della tariffa: Atti o negozi ivi indicati, quando la base
imponibile non supera euro 774,69.»
@fonte tu_adempimenti all.I A.12
«Art. 12 della tariffa: Atti pubblici o scritture private autenticate non
aventi contenuto patrimoniale o aventi per oggetto gli atti previsti nella
tabella …, ad eccezione: degli atti di consenso a cancellazione di ipoteca;
degli atti di comodato di beni immobili o aziende; degli atti aventi per
oggetto la negoziazione dei titoli indicati nell'art. 8 della tabella».
@fonte tu_adempimenti all.I B.1.a
«Art. 1, lettera a), della tariffa: Atti o negozi ivi indicati, quando la
base imponibile non supera euro 774,69.»
@fonte tu_adempimenti all.I B.2
«Art. 2 della tariffa: Scritture private quando l'ammontare dell'imposta
risulti inferiore a euro 2,58.»
@fonte tu_adempimenti all.I B.3
«Art. 3 della tariffa: tutti gli atti o negozi ivi indicati quando il
corrispettivo annuo o rapportato ad anno non supera euro 774,69.»
@fonte tu_adempimenti all.I B.5
«Art. 5 della tariffa: tutti gli atti o negozi ivi indicati.»
@fonte tu_adempimenti all.I B.6
«Art. 6 della tariffa: Atti o negozi ivi indicati, quando la base imponibile
non supera euro 774,69.»
@fonte tu_adempimenti all.I B.7
«Art. 7 della tariffa: tutti gli atti o negozi ivi indicati.»
@fonte tu_adempimenti all.I B.8
«Art. 8 della tariffa: tutti gli atti o negozi ivi indicati.»
@fonte tu_adempimenti all.I B.9
«Art. 9 della tariffa: Atti o negozi ivi indicati quando la base imponibile
non supera euro 774,69.»
@fonte tu_adempimenti all.I B.10
«Art. 10 della tariffa: Atti ivi indicati, quando la base imponibile non
supera euro 774,69.»
@fonte tu_adempimenti all.I B.11
«Art. 11 della tariffa: tutti gli atti o negozi ivi indicati.»
@fonte tu_adempimenti all.I B.12
«Art. 12 della tariffa: Atti ivi indicati, quando la base imponibile non
supera euro 774,69.»
Whether an act is listed in the annex. In A.1 the threshold is read as
attached to the third sentence only (each sentence of A.1 is a separate
entry); in A.5 the first sentence carries none. -/
def inAllegatoI (a : AttoDaRegistrare) : Bool :=
  let entroSoglia := a.baseImponibile ≤ soglia774
  match a.atto with
  | .p1_art1 .servituPrediali | .p1_art1 .concessioneCimiterialePerpetua => true
  | .p1_art1 .usoEccezionaleDemanio => entroSoglia
  | .p1_art1 .altro => false
  | .p1_art2 => entroSoglia
  | .p1_art4 letteraC => letteraC
  | .p1_art5 cimiteriale => cimiteriale || entroSoglia
  | .p1_art6 | .p1_art10 => entroSoglia
  | .p1_art12 ok eccezione => ok && eccezione.isNone
  | .p2_art1 letteraA => letteraA && entroSoglia
  | .p2_art2 => a.imposta < 258
  | .p2_art3 => a.corrispettivoAnnuo ≤ soglia774
  | .p2_art5 | .p2_art7 | .p2_art8 | .p2_art11 => true
  | .p2_art6 | .p2_art9 | .p2_art10 | .p2_art12 => entroSoglia
  | .altro => false

/-- @fonte tu_adempimenti 6 1 b
The tax code of the persons receiving the immediate legal effects must be
stated in registration requests, «esclusi gli atti elencati nella tabella di
cui all'allegato 1 del presente testo unico»; the MEF may by decree add acts
to the list or remove them (`modificaDecreto`: `some true` = added, `some
false` = removed); not compulsory for deeds formed or filed before 1 Jan 1978
(and PRA notes up to 28 Feb 1978). Art. 6 c. 1 b) with the annex test
computed on the act. -/
def obbligoCodiceRegistrazioneAllegato (a : AttoDaRegistrare) (modificaDecreto : Option Bool)
    (anteriore1978 : Bool) : Bool :=
  obbligoCodiceRegistrazione (modificaDecreto.getD (inAllegatoI a)) anteriore1978

/-- A servitude deed is listed whatever its base; a credit assignment (part
I art. 6) only up to 774,69 euro: one cent more and the tax code is
required. -/
theorem servitu_e_soglie :
    obbligoCodiceRegistrazioneAllegato { atto := .p1_art1 .servituPrediali, baseImponibile := 10000000 } none false = false ∧
    obbligoCodiceRegistrazioneAllegato { atto := .p1_art6, baseImponibile := 77469 } none false = false ∧
    obbligoCodiceRegistrazioneAllegato { atto := .p1_art6, baseImponibile := 77470 } none false = true := by decide

/-- A notarial deed of consent to the cancellation of a mortgage (part I art.
12, no patrimonial content) is excepted from the annex: the tax code is
required. -/
theorem consenso_cancellazione_ipoteca :
    obbligoCodiceRegistrazioneAllegato { atto := .p1_art12 true (some .consensoCancellazioneIpoteca) } none false = true ∧
    obbligoCodiceRegistrazioneAllegato { atto := .p1_art12 true none } none false = false := by decide

end LeanLeggi.Codice.Adempimenti.Allegati
