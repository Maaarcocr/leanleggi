import LeanLeggi.Codice.TributiMinori.Art024_037
import LeanLeggi.Codice.TributiMinori.Art038_050
import LeanLeggi.Codice.TributiMinori.Art051_061
import LeanLeggi.Codice.TributiMinori.Art062_082
import LeanLeggi.Codice.TributiMinori.Allegato1
import LeanLeggi.Codice.TributiMinori.Allegato2
/-!
# TU tributi erariali minori: links between its own provisions

Several article encodings of `Codice/TributiMinori/` take as a parameter a
figure that another article of the same testo unico fixes: the canone of
art. 52, the annual aircraft tax of art. 39 c. 1, the art. 74 tax and the
art. 27 rate. Here that parameter is computed from the provision it stands
for. The original declarations are unchanged. Every wired variant ends in `C`
and comes with a theorem that it equals the original applied to the target's
result (`rfl`), and with a `decide` example where one is cheap.

The tariff links (allegati 1, 2, 4, 5) were already made in the allegati files
(`impostaAllegato1`, `aliquotaArt27`, `soggettoAllegato2`, …). Links to other
testi unici are in `Codice/Collegamenti/RegistroMinoriA.lean`.
-/
namespace LeanLeggi.Codice.TributiMinori.Collegamenti
open LeanLeggi.Codice LeanLeggi.Codice.TributiMinori

/-! ## Art. 28 c. 4 ← art. 27 (allegato 2) -/

/-- @fonte tu_tributi_minori 28 4
The charity-event tax with the rate taken from art. 27 c. 1 and its tariff
(allegato 2), the rate in force at the start of the activity. `none` means
the activity is not in the tariff, so there is no tax to reduce or waive.
@collega tu_tributi_minori 27 1 -/
def impostaBeneficenzaC (b : Beneficenza) (base : Euro) (i : Allegati.Intrattenimento) (inizio : Nat) :
    Option Euro :=
  (Allegati.aliquotaArt27 i inizio).map (impostaBeneficenza b base)

theorem impostaBeneficenzaC_eq (b : Beneficenza) (base : Euro) (i : Allegati.Intrattenimento) (n : Nat)
    (a : PuntiBase) (h : Allegati.aliquotaArt27 i n = some a) :
    impostaBeneficenzaC b base i n = some (impostaBeneficenza b base a) := by
  simp [impostaBeneficenzaC, h]

/-- A private charity dance night meeting the conditions: base halved, 16 %. -/
example : impostaBeneficenzaC
    { destinatarioQualificato := true, giornateAnno := 3, incassi := 1000000, imposte := 0,
      spese := 100000, versatoAlBeneficiario := 900000, dichiarazionePreventiva := true,
      rendicontoTenuto := true, organizzatoreEntePubblico := false }
    1000000 (.trattenimentoDanzante 0 360) 0 = some 80000 := by decide

/-! ## Art. 54-quater c. 1 ← art. 52 c. 1, titolo II and allegato 2 -/

/-- @fonte tu_tributi_minori 54-quater 1
The canone the senior citizens' centre owes: nothing if exempt, otherwise the
annual canone of art. 52 c. 1.
@collega tu_tributi_minori 52 1 -/
def canoneCentroAnzianiC (c : CentroAnziani) : Euro :=
  if (esenzioniCentroAnziani c).1 then 0 else canoneAnnuo

/-- @fonte tu_tributi_minori 54-quater 1
The entertainment tax «di cui al titolo II» for an activity «indicat[a] nella
tariffa di cui all'allegato 2». It is nothing if the centre is exempt,
otherwise the base at the art. 27 rate. `none` means the activity is not in
the tariff.
@collega tu_tributi_minori 27 1 -/
def impostaIntrattenimentoCentroC (c : CentroAnziani) (i : Allegati.Intrattenimento) (inizio : Nat)
    (base : Euro) : Option Euro :=
  (Allegati.aliquotaArt27 i inizio).map fun a =>
    if (esenzioniCentroAnziani c).2 then 0 else applicaPB base a

theorem canoneCentroAnzianiC_eq (c : CentroAnziani) :
    canoneCentroAnzianiC c = if (esenzioniCentroAnziani c).1 then 0 else canoneAnnuo := rfl

private def centroEs : CentroAnziani :=
  { gestore := .volontariato, finalitaL328 := true, finalitaSocializzazioneAnziani := true,
    apparecchiAscoltoCollettivo := true, attivitaOccasionaleInAttuazioneFinalita := true,
    richiestaCanonePresentata := true, richiestaIntrattenimentoPrimaDellaManifestazione := false }

/-- The centre made its canone request but no request before the dance night:
no canone, but the 16 % entertainment tax is due. -/
example : canoneCentroAnzianiC centroEs = 0
    ∧ impostaIntrattenimentoCentroC centroEs (.trattenimentoDanzante 0 240) 0 100000 = some 16000 := by
  decide

/-! ## Artt. 53 and 59 ← art. 52 c. 1 -/

/-- @fonte tu_tributi_minori 53 1
The ten bill instalments of the art. 52 c. 1 canone.
@collega tu_tributi_minori 52 1 -/
def rateBollettaC (anno : Nat) : List (Data × Euro) := rateBolletta anno canoneAnnuo

theorem rateBollettaC_eq (anno : Nat) : rateBollettaC anno = rateBolletta anno canoneAnnuo := rfl

example : (rateBollettaC 2027).map (·.2) = List.replicate 10 900 := by decide

/-- @fonte tu_tributi_minori 59 1
The pension withholding of the art. 52 c. 1 canone («l'importo del canone di
abbonamento Rai»).
@collega tu_tributi_minori 52 1 -/
def trattenutaPensioneC (anno : Nat) (redditoPensione : Euro) (richiesta : Option Data) :
    Option (List Euro) :=
  trattenutaPensione anno redditoPensione richiesta canoneAnnuo

theorem trattenutaPensioneC_eq (anno : Nat) (r : Euro) (q : Option Data) :
    trattenutaPensioneC anno r q = trattenutaPensione anno r q canoneAnnuo := rfl

example : trattenutaPensioneC 2027 1500000 (some ⟨2026, 11, 15⟩)
    = some [818, 818, 818, 818, 818, 818, 818, 818, 818, 818, 820] := by decide

/-! ## Art. 39 cc. 2 and 4 ← art. 39 c. 1 -/

/-- @fonte tu_tributi_minori 39 2
The tax on issue or renewal of the airworthiness certificate, «un dodicesimo
degli importi di cui al comma 1» per month when validity is under a year,
with the annual amount computed under c. 1.
@collega tu_tributi_minori 39 1 -/
def impostaCertificatoC (t : TipoAeromobile) (kg : Nat) (mesiValidita : Nat) : Euro :=
  impostaCertificato (impostaAnnuaAeromobile t kg) mesiValidita

theorem impostaCertificatoC_eq (t : TipoAeromobile) (kg m : Nat) :
    impostaCertificatoC t kg m = impostaCertificato (impostaAnnuaAeromobile t kg) m := rfl

/-- A 1000 kg aeroplane (750 euro a year), certificate for 6 months: 375 euro. -/
example : impostaCertificatoC .aeroplano 1000 6 = 37500 := by decide

/-- @fonte tu_tributi_minori 39 4
Unregistered aircraft: «un dodicesimo degli importi stabiliti nel comma 1»,
with that amount computed under c. 1.
@collega tu_tributi_minori 39 1 -/
def impostaNonImmatricolatoC (t : TipoAeromobile) (kg : Nat) (mesiPermanenzaIn12 : Nat)
    (meseSuperamento : MeseAss) (partenza : Option MeseAss) (statoEstero : Bool)
    (esenzione : Option EsenzioneAeromobile) : Euro :=
  impostaNonImmatricolato (impostaAnnuaAeromobile t kg) mesiPermanenzaIn12 meseSuperamento partenza
    statoEstero esenzione

theorem impostaNonImmatricolatoC_eq (t : TipoAeromobile) (kg n : Nat) (m : MeseAss)
    (p : Option MeseAss) (s : Bool) (e : Option EsenzioneAeromobile) :
    impostaNonImmatricolatoC t kg n m p s e
      = impostaNonImmatricolato (impostaAnnuaAeromobile t kg) n m p s e := rfl

/-- A glider (450 euro a year) staying 8 months, past the limit in July and
leaving in September: three twelfths. -/
example : impostaNonImmatricolatoC .alianteMotoalianteAerostato 0 8 (meseAss 2027 7)
    (some (meseAss 2027 9)) false none = 11250 := by decide

/-! ## Art. 75 ← artt. 73 and 74 -/

/-- @fonte tu_tributi_minori 74 1
The art. 74 tax on the taxable revenues of a year: the sum of the art. 73
taxable revenues of each service (service, Italian shares, worldwide
revenues from the service).
@collega tu_tributi_minori 73 1 -/
def impostaDSTAnnoC (servizi : List (ServizioDigitale × Proporzioni × Euro)) : Euro :=
  impostaDST ((servizi.map fun (s, p, r) => ricaviTassabiliServizio s p r).foldl (· + ·) 0)

/-- @fonte tu_tributi_minori 75 1
Deadlines and amounts, with the advance on «l'imposta dovuta per l'anno
solare precedente, determinata ai sensi dell'articolo 74» and the balance on
this year's tax, both computed under artt. 73–74.
@collega tu_tributi_minori 74 1
@collega tu_tributi_minori 73 1 -/
def scadenzeDSTC (anno : Nat) (serviziAnnoPrec serviziAnno : List (ServizioDigitale × Proporzioni × Euro)) :
    Data × Euro × Data × Euro × Data :=
  scadenzeDST anno (impostaDSTAnnoC serviziAnnoPrec) (impostaDSTAnnoC serviziAnno)

theorem scadenzeDSTC_eq (anno : Nat) (p q : List (ServizioDigitale × Proporzioni × Euro)) :
    scadenzeDSTC anno p q = scadenzeDST anno (impostaDSTAnnoC p) (impostaDSTAnnoC q) := rfl

private def propEs : Proporzioni :=
  { messaggiItalia := 1, messaggiTotali := 10, operazioniItalia := 0, operazioniTotali := 0,
    utentiContoItalia := 0, utentiTotali := 0, utentiDatiItalia := 0, utentiDatiTotali := 0 }

/-- Targeted ads, 10 % shown in Italy. Worldwide revenues of 1 billion euro
the year before and 2 billion euro this year give taxes of 3 and 6 million
euro. The advance is 900.000 euro and the balance 5.1 million euro. -/
example : scadenzeDSTC 2027 [(.pubblicitaMirata, propEs, 100000000000)]
    [(.pubblicitaMirata, propEs, 200000000000)]
    = (⟨2027, 11, 30⟩, 90000000, ⟨2028, 5, 16⟩, 510000000, ⟨2028, 6, 30⟩) := by decide

/-! ## Art. 2 cc. 4–5, 8 ← art. 2 c. 1 and art. 5 -/

/-- @fonte tu_tributi_minori 2 5
Rate on one payment of a motor-vehicle premium. Art. 2 c. 1 sets «12,5 per
cento» for compulsory RC and for «altri rischi inerenti al veicolo»
(`aliquotaVeicoli`, = tabella A art. 19 of allegato 1). For RC of a motor
vehicle «esclusi i ciclomotori» the tax is a provincial tribute (c. 4), and
the province may vary the rate «in misura non superiore a 3,5 punti
percentuali» from «il primo giorno del secondo mese successivo» to
publication (c. 5, `aliquotaProvinciale`). Cc. 4–7 do not apply in the Regione
Siciliana (c. 8, `commi4_7Applicabili`). Before this link nothing applied
the provincial rate to a premium: `impostaAllegato1` taxes every A.19
contract at 12,5 %. `none` when the risk is not under c. 1 at that date or
the variation exceeds 3,5 points.
@collega tu_tributi_minori 2 1
@collega tu_tributi_minori 2 4
@collega tu_tributi_minori 2 8 -/
def aliquotaPremioVeicoloC (r : RischioVeicolo) (stipulaORinnovo : Data)
    (ciclomotore regioneSiciliana : Bool) (variazione : PuntiBase)
    (mesePubblicazione mesePagamento : MeseAss) : Option PuntiBase :=
  match aliquotaVeicoli r stipulaORinnovo with
  | none => none
  | some base =>
    if tributoProvinciale (r == .rcObbligatoria) ciclomotore && commi4_7Applicabili regioneSiciliana
    then aliquotaProvinciale variazione mesePubblicazione mesePagamento
    else some base

/-- @fonte tu_tributi_minori 5 1
Tax on one premium payment of a motor policy: the art. 5 c. 2 base
(`imponibilePremio`: premium «con l'aggiunta di tutti gli accessori», less
the tax refunded by the contraente) at the rate of `aliquotaPremioVeicoloC`.
@collega tu_tributi_minori 5 2
@collega tu_tributi_minori 2 5 -/
def impostaPremioVeicoloC (r : RischioVeicolo) (stipulaORinnovo : Data)
    (ciclomotore regioneSiciliana : Bool) (variazione : PuntiBase)
    (mesePubblicazione mesePagamento : MeseAss) (premio accessori altri rivalsa : Euro) :
    Option Euro :=
  (aliquotaPremioVeicoloC r stipulaORinnovo ciclomotore regioneSiciliana variazione
    mesePubblicazione mesePagamento).map (applicaPB (imponibilePremio premio accessori altri rivalsa))

theorem impostaPremioVeicoloC_eq (r : RischioVeicolo) (d : Data) (c s : Bool) (v : PuntiBase)
    (mp m : MeseAss) (p a o rv : Euro) (al : PuntiBase)
    (h : aliquotaPremioVeicoloC r d c s v mp m = some al) :
    impostaPremioVeicoloC r d c s v mp m p a o rv = some (applicaPB (imponibilePremio p a o rv) al) := by
  simp [impostaPremioVeicoloC, h]

/-- Risks other than RC, mopeds and Sicily keep the 12,5 % of c. 1 and
tabella A art. 19, whatever the province decides. -/
theorem aliquotaPremioVeicoloC_A19 (v : PuntiBase) (mp m : MeseAss) :
    aliquotaPremioVeicoloC .altroRischioVeicolo ⟨2027, 1, 1⟩ false false v mp m =
      some Allegati.aliquotaA19 ∧
    aliquotaPremioVeicoloC .rcObbligatoria ⟨2027, 1, 1⟩ true false v mp m = some Allegati.aliquotaA19 ∧
    aliquotaPremioVeicoloC .rcObbligatoria ⟨2027, 1, 1⟩ false true v mp m = some Allegati.aliquotaA19 := by
  simp [aliquotaPremioVeicoloC, aliquotaVeicoli, tributoProvinciale, commi4_7Applicabili,
    Allegati.aliquotaA19, Allegati.aliquotaA]

/-- RC premium of 1.000 € in a province at +3,5 points published in
October 2026: 160 € in February 2027. -/
example : impostaPremioVeicoloC .rcObbligatoria ⟨2027, 2, 1⟩ false false 350
    (meseAss 2026 10) (meseAss 2027 2) 100000 0 0 0 = some 16000 := by decide

end LeanLeggi.Codice.TributiMinori.Collegamenti
