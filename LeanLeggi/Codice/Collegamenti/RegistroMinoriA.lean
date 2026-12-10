import LeanLeggi.Codice.Registro.Art191_205
import LeanLeggi.Codice.Registro.Allegato1
import LeanLeggi.Codice.Registro.Allegato2
import LeanLeggi.Codice.Registro.Allegato3Tariffa
import LeanLeggi.Codice.TributiMinori.Art001_023
import LeanLeggi.Codice.TributiMinori.Art038_050
import LeanLeggi.Codice.TributiMinori.Art083_100
import LeanLeggi.Codice.Sanzioni.Art038_057
import LeanLeggi.Codice.Versamenti.Art011_032
import LeanLeggi.Codice.Versamenti.Art072_088
import LeanLeggi.Codice.Versamenti.Art089_104
import LeanLeggi.Codice.Adempimenti.Art049_060
import LeanLeggi.Codice.Adempimenti.Art298_305
import LeanLeggi.Codice.Adempimenti.Art314_338
import LeanLeggi.Codice.GiustiziaTributaria.Art119_131
import LeanLeggi.Codice.Iva.Art034_038
import LeanLeggi.Codice.Collegamenti.VersamentiSanzioni
/-!
# Links from TU registro and TU tributi minori to the other testi unici

Several provisions of the TU imposta di registro (D.Lgs. 123/2025) and of the
TU tributi erariali minori (D.Lgs. 174/2024) say what to do by pointing to
another testo unico. The usual targets are:

- a sanction of the TU sanzioni;
- the interest rules of the TU versamenti;
- an assessment term of the TU adempimenti;
- an IVA exemption of the TU IVA;
- the collection rules of the TU giustizia tributaria.

The article encodings take the result of that provision as a parameter. Here
the parameter is computed from the target's encoding. Every wired variant
ends in `C` and comes with:

- a theorem that it equals the original applied to the target's result
  (usually `rfl`);
- a `decide` example where one is cheap.

The interest rate of TU versamenti art. 28 is the one fixed by ministerial
decree (l. 244/2007 art. 1 c. 150). It stays an input
(`tassoAnnuoDiecimillesimi`), as it is in art. 28 itself.

Anomalies found while wiring are proved at the end.
-/
namespace LeanLeggi.Codice.Collegamenti
open LeanLeggi.Codice

/-- Days of default interest from the day a tax became due (TU versamenti
art. 29: «dal giorno in cui il tributo e' divenuto esigibile») to `pagamento`. -/
def giorniDaEsigibilita (esigibilita pagamento : Giorno) : Int :=
  pagamento - Versamenti.decorrenzaInteressi esigibilita

/-! ## TU registro art. 13 ← TU sanzioni 38 and 41-bis, TU versamenti 28 -/

/-- @fonte tu_registro 13 1
Late payment after the art. 13 avviso by the art. 10 c. 1 b) officials:
- the TU sanzioni art. 41-bis c. 1 sanction (art. 38 c. 1 on the higher tax),
  due only if payment is not made «entro quindici giorni» of the notice; the
  payment is made, late, so art. 38 c. 1 grades it by the days after the
  fifteenth (halved up to ninety, one fifteenth a day up to fifteen);
- default interest at the TU versamenti art. 28 rate for the days of
  `giorniInteressiMora`.

Returns (sanction, interest).

Fixed (review): the full 25 % was charged whatever the delay, ignoring the
reductions of art. 38 c. 1, second and third periods.
@collega tu_sanzioni 41-bis 1
@collega tu_sanzioni 38 1
@collega tu_versamenti 28 1 -/
def dovutoArt13C (maggioreImposta : Euro) (tassoAnnuoDiecimillesimi : Int)
    (notifica pagamento ultimoGiornoRichiesta : Giorno) : Euro × Euro :=
  (if Registro.entro notifica 15 pagamento then 0
   else Sanzioni.sanzioneArt38c1 maggioreImposta (some (pagamento - (notifica + 15)).toNat),
   Versamenti.interessiMoratori maggioreImposta tassoAnnuoDiecimillesimi
     (Registro.giorniInteressiMora notifica pagamento ultimoGiornoRichiesta))

theorem dovutoArt13C_eq (m : Euro) (t : Int) (n p u : Giorno) :
    (dovutoArt13C m t n p u).2
      = Versamenti.interessiMoratori m t (Registro.giorniInteressiMora n p u) := rfl

/-- Paid on day 10 after the notice: nothing. Paid on day 40 (25 days after
the fifteen), 70 days after the last day for requesting registration, at a
2 % rate on 1.000 euro: 125 euro sanction (half of 25 %) and 3,83 euro
interest; paid on day 200, the full 250 euro. -/
example : dovutoArt13C 100000 200 0 10 (-30) = (0, 0)
    ∧ dovutoArt13C 100000 200 0 40 (-30) = (12500, 383)
    ∧ (dovutoArt13C 100000 200 0 200 (-30)).1 = 25000 := by decide

/-- @fonte tu_registro 13 1-bis
The sanction in the art. 13 c. 1-bis avviso: «la sanzione amministrativa di
cui all'articolo 38» of the TU sanzioni on the higher taxes, «ridotto a un
terzo» if paid within sixty days.
@collega tu_sanzioni 38 1 -/
def sanzioneAvvisoPubblicitaC (maggioriTributi : Euro) (notifica pagamento : Giorno) : Euro :=
  Registro.sanzioneAvvisoPubblicita (Sanzioni.sanzioneArt38c1 maggioriTributi) notifica pagamento

theorem sanzioneAvvisoPubblicitaC_eq (m : Euro) (n p : Giorno) :
    sanzioneAvvisoPubblicitaC m n p
      = Registro.sanzioneAvvisoPubblicita (Sanzioni.sanzioneArt38c1 m) n p := rfl

example : sanzioneAvvisoPubblicitaC 100000 0 30 = 8333
    ∧ sanzioneAvvisoPubblicitaC 100000 0 90 = 25000 := by decide

/-! ## TU registro art. 45 c. 3 ← TU sanzioni 41-bis c. 2, TU versamenti 28–29 -/

/-- @fonte tu_registro 45 3
The art. 45 c. 3 avviso, made up of:
- the higher tax;
- the sanction «prevista dall'articolo 41-bis» of the TU sanzioni (c. 2:
  art. 38 c. 1, «ridotto di un terzo» if paid in time);
- default interest «decorrenti dalla data in cui l'imposta medesima avrebbe
  dovuto essere pagata» (TU versamenti artt. 28–29).
@collega tu_sanzioni 41-bis 2
@collega tu_versamenti 28 1
@collega tu_versamenti 29 1 -/
def dovutoAvvisoArt45C (maggioreImposta : Euro) (pagatoNelTermine : Bool) (tassoAnnuoDiecimillesimi : Int)
    (scadenzaOriginaria pagamento : Giorno) : Euro :=
  Registro.dovutoAvvisoArt45 maggioreImposta (Sanzioni.liquidazioneArt45 maggioreImposta pagatoNelTermine)
    (Versamenti.interessiMoratori maggioreImposta tassoAnnuoDiecimillesimi
      (giorniDaEsigibilita scadenzaOriginaria pagamento))

theorem dovutoAvvisoArt45C_eq (m : Euro) (b : Bool) (t : Int) (s p : Giorno) :
    dovutoAvvisoArt45C m b t s p
      = Registro.dovutoAvvisoArt45 m (Sanzioni.liquidazioneArt45 m b)
          (Versamenti.interessiMoratori m t (p - Versamenti.decorrenzaInteressi s)) := rfl

/-- 1.000 euro higher tax, paid in time 365 days after the due date at 2 %:
1.000 + 166,67 + 20 euro. -/
example : dovutoAvvisoArt45C 100000 true 200 0 365 = 118667 := by decide

/-! ## TU registro art. 118 c. 3 ← TU sanzioni 48-bis, TU versamenti 28–29 -/

/-- @fonte tu_registro 118 3
The art. 118 c. 3 avviso, made up of:
- the higher tax;
- the sanction «dovuta ai sensi dell'articolo 48-bis» (art. 38 c. 1,
  «ridotta a un terzo» if paid in time);
- interest from when the tax should have been paid.
@collega tu_sanzioni 48-bis 1
@collega tu_versamenti 28 1
@collega tu_versamenti 29 1 -/
def dovutoAvvisoArt118C (maggioreImposta : Euro) (pagatoNelTermine : Bool) (tassoAnnuoDiecimillesimi : Int)
    (scadenzaOriginaria pagamento : Giorno) : Euro × Nat :=
  Registro.dovutoAvvisoArt118 maggioreImposta (Sanzioni.liquidazioneArt118 maggioreImposta pagatoNelTermine)
    (Versamenti.interessiMoratori maggioreImposta tassoAnnuoDiecimillesimi
      (giorniDaEsigibilita scadenzaOriginaria pagamento))

theorem dovutoAvvisoArt118C_eq (m : Euro) (b : Bool) (t : Int) (s p : Giorno) :
    dovutoAvvisoArt118C m b t s p
      = Registro.dovutoAvvisoArt118 m (Sanzioni.liquidazioneArt118 m b)
          (Versamenti.interessiMoratori m t (p - Versamenti.decorrenzaInteressi s)) := rfl

example : dovutoAvvisoArt118C 100000 true 200 0 365 = (110333, 60) := by decide

/-! ## TU registro art. 55 c. 5 ← TU sanzioni 41 c. 1 -/

/-- @fonte tu_registro 55 5
The avviso for registration d'ufficio: the tax and, if due from the
addressee, «la sanzione irrogata per omessa richiesta di registrazione»
(TU sanzioni art. 41 c. 1).
@collega tu_sanzioni 41 1 -/
def avvisoArt55C (imposta : Euro) (giorniRitardo : Option Nat) (sanzioneACaricoDelDestinatario : Bool) :
    Euro × Nat :=
  Registro.avvisoArt55 imposta (Sanzioni.omessaRegistrazione imposta giorniRitardo) sanzioneACaricoDelDestinatario

theorem avvisoArt55C_eq (i : Euro) (g : Option Nat) (b : Bool) :
    avvisoArt55C i g b = Registro.avvisoArt55 i (Sanzioni.omessaRegistrazione i g) b := rfl

/-- 200 euro of tax, request never made: 200 + 250 (the minimum). -/
example : avvisoArt55C 20000 none true = (45000, 60) := by decide

/-! ## TU registro art. 56 c. 4 ← TU versamenti artt. 28–30 -/

/-- @fonte tu_registro 56 4
Default interest under «parte I, titolo I, capo IV» of the TU versamenti:
- the rate of art. 28;
- the start date of art. 29 (or of art. 30 for omitted formalities, when the
  caller gives that date as `esigibilita`).

Capo IV is read as artt. 28–30 («Interessi moratori», «Computo degli
interessi», «Computo degli interessi in particolari fattispecie»). The data
carry no capo divisions, so this reading rests on the headings: the capo
before ends with art. 27 «Norma di rinvio» (`Versamenti.regolaApplicabile`:
«capo artt. 20-27»), and art. 31 starts the rules on collection by direct
withholding.
@collega tu_versamenti 28 1
@collega tu_versamenti 29 1 -/
def interessiMoraC (tassoAnnuoDiecimillesimi : Int) (dovuto : Euro) (esigibilita pagamento : Giorno) : Euro :=
  Registro.interessiMora (fun s g => Versamenti.interessiMoratori s tassoAnnuoDiecimillesimi g) dovuto
    (giorniDaEsigibilita esigibilita pagamento)

theorem interessiMoraC_eq (t : Int) (d : Euro) (e p : Giorno) :
    interessiMoraC t d e p = Versamenti.interessiMoratori d t (p - e) := rfl

example : interessiMoraC 250 1000000 0 73 = 5000 := by decide

/-! ## TU registro art. 70 c. 4 ← TU versamenti artt. 88, 87 and 28 -/

/-- @fonte tu_registro 70 4
Interest due to the taxpayer on refunds, «le disposizioni di cui all'articolo
88» of the TU versamenti:
- the art. 28 DM rate;
- from the refund claim (taxes) or from payment (withholdings) to the refund
  date;
- on capital only (art. 87).
@collega tu_versamenti 88 1
@collega tu_versamenti 87 1
@collega tu_versamenti 28 1 -/
def interessiSuRimborsoC (tassoAnnuoDiecimillesimi : Int) (ritenuta : Bool) (domanda versamento rimborso : Giorno)
    (capitale : Euro) : Euro :=
  Registro.interessiSuRimborso
    (fun s => Versamenti.interessiMoratori (Versamenti.baseInteressiRimborso s 0) tassoAnnuoDiecimillesimi
      (rimborso - Versamenti.decorrenzaInteressiIndiretti ritenuta domanda versamento))
    capitale

theorem interessiSuRimborsoC_eq (t : Int) (r : Bool) (d v x : Giorno) (c : Euro) :
    interessiSuRimborsoC t r d v x c
      = Versamenti.interessiMoratori c t (x - Versamenti.decorrenzaInteressiIndiretti r d v) := rfl

/-- 10.000 euro of registration tax refunded 365 days after the claim at 2 %. -/
example : interessiSuRimborsoC 200 false 100 0 465 1000000 = 20000 := by decide

/-! ## TU registro art. 121 c. 6 ← TU versamenti art. 96 cc. 5–6, TU sanzioni 38 -/

/-- Days late of an instalment, if paid. -/
def giorniRitardoRata (r : Versamenti.Rata) : Option Nat :=
  r.pagamento.map fun p => (p - r.scadenza).toNat

/-- @fonte tu_registro 121 6
«Si applica l'articolo 96, commi 5 e 6» of the TU versamenti.

Under c. 5, a minor failure or a late non-first instalment leads to roll
entry of:
- the unpaid fraction;
- the sanction «di cui all'articolo 38» of the TU sanzioni, «commisurata
  all'importo non pagato o pagato in ritardo»: full on the part never paid,
  graded by delay under art. 38 c. 1 on the part paid late
  (`VersamentiSanzioni.sanzioneInadempimentoLieve`);
- interest.

Under c. 6 there is no roll entry after a timely ravvedimento. Returns the
sanction put on the roll (0 if the entry is avoided).

Fixed (review): the delay reduction was applied to the whole
`baseSanzioneLieve`, the unpaid fraction included, which art. 38 c. 1
reduces only for amounts actually paid late.
@collega tu_versamenti 96 5
@collega tu_versamenti 96 6
@collega tu_sanzioni 38 1 -/
def sanzioneRataC (r : Versamenti.Rata) (ravvedimento : Option Giorno) (ultimaOUnica : Bool)
    (scadenzaSuccessiva : Giorno) : Euro :=
  Registro.rinvioArt96TUVersamenti
    (fun _ => if Versamenti.iscrizioneEvitata ravvedimento ultimaOUnica r.scadenza scadenzaSuccessiva then 0
              else VersamentiSanzioni.sanzioneInadempimentoLieve r)
    (Versamenti.baseSanzioneLieve r)

theorem sanzioneRataC_eq (r : Versamenti.Rata) (v : Option Giorno) (u : Bool) (s : Giorno) :
    sanzioneRataC r v u s
      = if Versamenti.iscrizioneEvitata v u r.scadenza s then 0
        else VersamentiSanzioni.sanzioneInadempimentoLieve r := rfl

/-- 900 of 1.000 euro paid 20 days late: 25 euro on the 100 never paid and
112,50 euro on the 900 paid late (125 euro before the fix). -/
example : sanzioneRataC ⟨100000, 90000, 0, some 20⟩ none false 90 = 2500 + 11250 := by decide

/-- A 1.000 euro instalment paid 20 days late (before the next one): 12,5 %
of 1.000 euro on the roll; nothing after ravvedimento by the next deadline. -/
example : sanzioneRataC ⟨100000, 100000, 0, some 20⟩ none false 90 = 12500
    ∧ sanzioneRataC ⟨100000, 100000, 0, some 20⟩ (some 30) false 90 = 0 := by decide

/-! ## TU registro art. 47 c. 5 ← TU adempimenti art. 299 c. 10 -/

/-- @fonte tu_registro 47 5
The base for sales of dwellings and appurtenances «determinata ai sensi
dell'articolo 299, comma 10» of the TU adempimenti: the cadastral value
(«prezzo-valore»).

The rule is read restrictively: c. 5 displaces c. 1 only where art. 299
c. 10 applies, that is:
- the buyer is a natural person not acting in business;
- the buyer asked the notary.

Elsewhere c. 1 applies (see `art47c5_lacuna` for the literal reading).
@collega tu_adempimenti 299 10 -/
def baseCessioneC (personaFisicaPrivata abitativo richiesta : Bool)
    (classe : Adempimenti.ParteB.ClasseCatastale) (renditaRivalutata : Euro) (c : Registro.ContrattoBase) : Euro :=
  let applicabile := personaFisicaPrivata && abitativo && richiesta
  Registro.baseCessione applicabile c
    (Adempimenti.ParteB.prezzoValore personaFisicaPrivata abitativo richiesta classe renditaRivalutata
      (Registro.baseImponibile c) 0).1

theorem baseCessioneC_eq (p a r : Bool) (k : Adempimenti.ParteB.ClasseCatastale) (v : Euro)
    (c : Registro.ContrattoBase) :
    baseCessioneC p a r k v c
      = Registro.baseCessione (p && a && r) c
          (Adempimenti.ParteB.prezzoValore p a r k v (Registro.baseImponibile c) 0).1 := rfl

/-- A first home with 1.000 euro revalued rendita, sold for 200.000 euro: base
110.000 euro on request, 200.000 euro without. -/
example : baseCessioneC true true true .primaCasa 100000 (.a_traslativo 20000000) = 11000000
    ∧ baseCessioneC true true false .primaCasa 100000 (.a_traslativo 20000000) = 20000000 := by decide

/-! ## TU registro art. 19 c. 1 e) ← TU adempimenti art. 303 c. 1 -/

/-- @fonte tu_registro 19 1 e
«e' intervenuta la decadenza di cui all'articolo 303, comma 1» of the TU
adempimenti: the five-year term from when registration was due has passed
(`oggi` is after the term).
@collega tu_adempimenti 303 1 -/
def decadenzaArt303C (dovutaRegistrazione oggi : Adempimenti.ParteB.Data) : Bool :=
  (Adempimenti.ParteB.terminePretesa (.attoNonRegistrato dovutaRegistrazione)).lt oggi

/-- @fonte tu_registro 19 1
The art. 19 c. 1 case with the art. 303 decadenza of lettera e) computed.
@collega tu_adempimenti 303 1 -/
def casoUfficioC (f : Registro.FattiUfficio) (dovutaRegistrazione oggi : Adempimenti.ParteB.Data) :
    Option Registro.CasoUfficio :=
  Registro.casoUfficio { f with decadenzaArt303 := decadenzaArt303C dovutaRegistrazione oggi }

theorem casoUfficioC_eq (f : Registro.FattiUfficio) (d o : Adempimenti.ParteB.Data) :
    casoUfficioC f d o = Registro.casoUfficio { f with decadenzaArt303 := decadenzaArt303C d o } := rfl

/-- A fixed-term deed due for registration on 20 March 2020: the term runs to
20 March 2025, so on 21 March 2025 lettera e) applies. -/
example : decadenzaArt303C ⟨2020, 3, 20⟩ ⟨2025, 3, 20⟩ = false
    ∧ casoUfficioC { forma := .scritturaPrivataNonAutenticata, termineFisso := true }
        ⟨2020, 3, 20⟩ ⟨2025, 3, 21⟩ = some .e_decadenzaOCasoDUso := by decide

/-! ## TU registro art. 150 c. 11 ← TU adempimenti art. 316 c. 1 -/

/-- @fonte tu_registro 150 11
The amending stamp-duty declaration is admitted «non oltre i termini di
decadenza dal potere di accertamento di cui all'articolo 316, comma 1»: three
years from the violation.
@collega tu_adempimenti 316 1 -/
def integrativaAmmessaC (presentazione violazione : Adempimenti.ParteB.Data) : Bool :=
  Registro.integrativaAmmessa presentazione.toGiorno
    (Adempimenti.ParteB.termineAccertamentoBollo violazione).toGiorno

theorem integrativaAmmessaC_eq (p v : Adempimenti.ParteB.Data) :
    integrativaAmmessaC p v
      = Registro.integrativaAmmessa p.toGiorno (Adempimenti.ParteB.termineAccertamentoBollo v).toGiorno := rfl

example : integrativaAmmessaC ⟨2030, 2, 28⟩ ⟨2027, 2, 28⟩ = true
    ∧ integrativaAmmessaC ⟨2030, 3, 1⟩ ⟨2027, 2, 28⟩ = false := by decide

/-! ## TU registro art. 152 c. 1 ← TU sanzioni 52-bis, TU versamenti 28 -/

/-- @fonte tu_registro 152 1
The communication on unpaid e-invoice stamp duty, made up of:
- the duty;
- «la sanzione di cui all'articolo 38, comma 1» (TU sanzioni art. 52-bis:
  «ridotta a un terzo» if paid within thirty days of receipt);
- interest at the TU versamenti art. 28 rate.
@collega tu_sanzioni 52-bis 1
@collega tu_versamenti 28 1 -/
def dovutoComunicazioneFEC (imposta : Euro) (giorniDallaComunicazione : Option Nat)
    (tassoAnnuoDiecimillesimi : Int) (giorniInteressi : Int) : Euro :=
  Registro.dovutoComunicazioneFE imposta (Sanzioni.bolloFattureElettroniche imposta giorniDallaComunicazione)
    (Versamenti.interessiMoratori imposta tassoAnnuoDiecimillesimi giorniInteressi)

theorem dovutoComunicazioneFEC_eq (i : Euro) (g : Option Nat) (t d : Int) :
    dovutoComunicazioneFEC i g t d
      = Registro.dovutoComunicazioneFE i (Sanzioni.bolloFattureElettroniche i g)
          (Versamenti.interessiMoratori i t d) := rfl

/-- 600 euro of duty paid on day 20: the 150 euro sanction is cut to 50. -/
example : dovutoComunicazioneFEC 60000 (some 20) 0 0 = 65000 := by decide

/-! ## TU registro art. 168 c. 2 ← TU adempimenti art. 58 c. 1 -/

/-- @fonte tu_registro 168 2
IVAFE taxpayers are «i soggetti indicati all'articolo 58, comma 1» of the TU
adempimenti:
- residents of the listed kinds;
- holding the asset directly or as beneficial owners;
- the asset can produce Italian-taxable income.

The c. 2 exemptions from the RW return are not referred to and do not apply.
@collega tu_adempimenti 58 1 -/
def soggettoPassivoIvafeC (a : Adempimenti.AttivitaEstera) : Bool :=
  Registro.soggettoPassivoIvafe (Adempimenti.obbligoQuadroRW a)

theorem soggettoPassivoIvafeC_eq (a : Adempimenti.AttivitaEstera) :
    soggettoPassivoIvafeC a = Adempimenti.obbligoQuadroRW a := rfl

/-! ## TU registro art. 89 c. 6 ← TU sanzioni 50-bis -/

/-- @fonte tu_registro 89 6
On breach of the five-year conditions the benefit is lost and «la sanzione
amministrativa di cui all'articolo 50-bis» of the TU sanzioni is due, on the
ordinary tax (art. 38 c. 1). Returns the sanction (0 if conditions kept or
no benefit taken).
@collega tu_sanzioni 50-bis 1 -/
def sanzionePassaggioC (p : Registro.PassaggioGenerazionale) (impostaOrdinaria : Euro) : Euro :=
  Sanzioni.condizioniArt89c6 impostaOrdinaria (!(Registro.esenzionePassaggio p).2)

theorem sanzionePassaggioC_eq (p : Registro.PassaggioGenerazionale) (i : Euro) :
    sanzionePassaggioC p i = Sanzioni.condizioniArt89c6 i (!(Registro.esenzionePassaggio p).2) := rfl

/-! ## TU registro allegato 1, nota I c. 4 ← TU sanzioni 44-bis c. 1, TU versamenti 28 -/

/-- @fonte tu_registro all.1 I.1.notaI.4
On loss of the first-home relief the office recovers:
- the difference between ordinary and relieved tax;
- «la sanzione di cui all'articolo 44-bis, comma 1» of the TU sanzioni: 30 %
  of the ordinary registro, ipotecaria and catastale taxes, or of the IVA
  difference for IVA sales;
- default interest under art. 56 c. 4 (TU versamenti art. 28).

Nothing is due if the relief is not lost.
@collega tu_sanzioni 44-bis 1
@collega tu_versamenti 28 1 -/
def recuperoDecadenzaC (mendace trasferitoEntroCinqueAnni riacquistoEntroUnAnno : Bool)
    (impostaOrdinaria impostaAgevolata : Euro) (cessioneIva : Bool) (tassoAnnuoDiecimillesimi : Int)
    (giorniInteressi : Int) : Euro :=
  if Registro.Allegati.decadenzaPrimaCasa mendace trasferitoEntroCinqueAnni riacquistoEntroUnAnno then
    Registro.Allegati.recuperoDecadenza impostaOrdinaria impostaAgevolata
      (Sanzioni.decadenzaPrimaCasa impostaOrdinaria
        (if cessioneIva then some (impostaOrdinaria, impostaAgevolata) else none))
      (Versamenti.interessiMoratori (impostaOrdinaria - impostaAgevolata) tassoAnnuoDiecimillesimi giorniInteressi)
  else 0

/-- A house sold after three years without repurchase: ordinary taxes of
9.000 euro against 2.000 euro paid, no interest. Recovered: 7.000 euro plus
2.700 euro sanction. Repurchase within the year: nothing. -/
example : recuperoDecadenzaC false true false 900000 200000 false 0 0 = 970000
    ∧ recuperoDecadenzaC false true true 900000 200000 false 0 0 = 0 := by decide

/-! ## TU registro art. 57 c. 1 a) ← TU giustizia tributaria art. 126 c. 1 -/

/-- @fonte tu_registro 57 1 a
Complementary tax pending appeal:
- one third first, or nothing if suspended (`riscuotibileInPendenza`);
- «successivamente, secondo quanto previsto dall'articolo 126, comma 1» of
  the TU giustizia tributaria.

Returns what is to be paid now, given the phase and what was already paid.
@collega tu_giustizia_trib 126 1 -/
def complementareDaVersareC (imposta : Euro) (sospesaPerGraviMotivi : Bool) (giaVersato : Euro)
    (f : GiustiziaTributaria.Fase) : Euro :=
  GiustiziaTributaria.importoDaVersare imposta
    (Registro.riscuotibileInPendenza .complementare imposta sospesaPerGraviMotivi) giaVersato f

theorem complementareDaVersareC_eq (i : Euro) (s : Bool) (g : Euro) (f : GiustiziaTributaria.Fase) :
    complementareDaVersareC i s g f
      = GiustiziaTributaria.importoDaVersare i (Registro.riscuotibileInPendenza .complementare i s) g f := rfl

/-- 9.000 euro: 3.000 pending the first degree; after rejection, another
3.000 up to two thirds. -/
example : complementareDaVersareC 900000 false 0 .pendentePrimo = 300000
    ∧ complementareDaVersareC 900000 false 300000 .rigettoPrimo = 300000 := by decide

/-! ## TU registro artt. 5 c. 2 and 44 c. 1 ← TU IVA art. 37 -/

/-- What an operation is, for the art. 37 references of TU registro artt. 5
c. 2 and 44 c. 1. -/
inductive OggettoArt37
  /-- lease of land or buildings (TU IVA art. 37 c. 1 h)) -/
  | locazione (f : Iva.FattiImmobile)
  /-- supply of a building (TU IVA art. 37 c. 1 i) or l)) -/
  | cessione (f : Iva.FattiImmobile)
  /-- supply of goods bought without full deduction (TU IVA art. 37 c. 1 gg)) -/
  | beneSenzaDetrazione (detrazioneTotaleSpettata : Bool)
  /-- lease of a building by a consortium to its members (TU IVA art. 37 c. 2):
  deduction percentages of the members in the previous three years, fees,
  costs -/
  | locazioneConsortile (percentualiTriennioSoci : List (List Nat)) (corrispettivi costi : Euro)
  | altro

/-- @fonte tu_registro 44 1
The art. 44 c. 1 carve-out from the second period: «operazioni esenti ai
sensi dell'articolo 37, comma 1, lettere h), i) e gg)» and «locazioni di
immobili esenti ai sensi del medesimo articolo 37, comma 2».
@collega tu_iva 37 1
@collega tu_iva 37 2 -/
def esenteArt37Art44 : OggettoArt37 → Bool
  | .locazione f => Iva.locazioneEsente f
  | .cessione f => Iva.cessioneAbitativaEsente f
  | .beneSenzaDetrazione d => Iva.esenteGG d
  | .locazioneConsortile p c k => Iva.consorzioEsente p c k
  | .altro => false

/-- @fonte tu_registro 44 1
Art. 44 c. 1 with the art. 37 carve-out computed from the TU IVA.
@collega tu_iva 37 1
@collega tu_iva 37 2 -/
def soggettaIvaArt44C (o : Registro.OperazioneIva) (x : OggettoArt37) : Bool :=
  Registro.soggettaIvaArt44 { o with esenteArt37 := esenteArt37Art44 x }

theorem soggettaIvaArt44C_eq (o : Registro.OperazioneIva) (x : OggettoArt37) :
    soggettaIvaArt44C o x = Registro.soggettaIvaArt44 { o with esenteArt37 := esenteArt37Art44 x } := rfl

/-- @fonte tu_registro 5 2
The art. 5 c. 2 carve-out: «operazioni esenti e imponibili ai sensi
dell'articolo 37, comma 1, lettere h), i), l) e gg)» and «locazioni di
immobili esenti ai sensi del medesimo articolo 37, comma 2».

«Esenti e imponibili ai sensi» of h), i) and l) is read as falling within
those letters, whether exempt or taxed under their own exceptions:
- h): leases other than of parking areas;
- i): supplies of dwellings and social housing;
- l): supplies of instrumental buildings.

gg) only exempts.
@collega tu_iva 37 1
@collega tu_iva 37 2 -/
def art37Art5 : OggettoArt37 → Bool
  | .locazione f => f.tipo != .areaParcheggio
  | .cessione f => f.tipo == .fabbricatoAbitativo || f.tipo == .alloggioSociale
      || f.tipo == .strumentalePerNatura
  | .beneSenzaDetrazione d => Iva.esenteGG d
  | .locazioneConsortile p c k => Iva.consorzioEsente p c k
  | .altro => false

/-- @fonte tu_registro 5 2
Art. 5 c. 2 second–third periods with the art. 37 carve-out computed.
@collega tu_iva 37 1
@collega tu_iva 37 2 -/
def consideraSoggettaIvaC (d : Registro.DisposizioneIva) (x : OggettoArt37) : Bool :=
  Registro.consideraSoggettaIva { d with art37 := art37Art5 x }

theorem consideraSoggettaIvaC_eq (d : Registro.DisposizioneIva) (x : OggettoArt37) :
    consideraSoggettaIvaC d x = Registro.consideraSoggettaIva { d with art37 := art37Art5 x } := rfl

/-- An intra-group lease of a dwelling by a non-builder is exempt under h):
not deemed subject to IVA for art. 44. A consortium's lease to members
meeting art. 37 c. 2 likewise. -/
example : soggettaIvaArt44C { soggettaIva := false, infragruppoIva := true }
      (.locazione ⟨.fabbricatoAbitativo, false, 10, false⟩) = false
    ∧ soggettaIvaArt44C { soggettaIva := false, infragruppoIva := true }
      (.locazioneConsortile [[5, 5, 5], [10, 0, 2]] 1000 1000) = false
    ∧ soggettaIvaArt44C { soggettaIva := false, infragruppoIva := true } .altro = true := by decide

/-! ## TU tributi minori art. 40 c. 2 ← TU sanzioni art. 38 c. 3 -/

/-- @fonte tu_tributi_minori 40 2
Omitted or insufficient payment of the artt. 38 and 39 c. 1 taxes: «si
applicano le disposizioni del testo unico delle sanzioni». The TU sanzioni
has no rule for these taxes. Its general rule for an unpaid tax applies:
art. 38 c. 3 (the art. 38 c. 1 sanction, outside taxes on the roll) on the
unpaid amount. `none` = tax on the roll.
@collega tu_sanzioni 38 3 -/
def sanzioneAeromobiliC (dovuto versato : Euro) (iscrittoARuolo : Bool) (giorniRitardo : Option Nat) :
    Option Euro :=
  Sanzioni.mancatoPagamentoTributo (TributiMinori.omessoVersamentoAeromobili dovuto versato)
    iscrittoARuolo giorniRitardo

theorem sanzioneAeromobiliC_eq (d v : Euro) (r : Bool) (g : Option Nat) :
    sanzioneAeromobiliC d v r g
      = Sanzioni.mancatoPagamentoTributo (TributiMinori.omessoVersamentoAeromobili d v) r g := rfl

/-- 750 euro due, 250 paid, never paid the rest: 125 euro. -/
example : sanzioneAeromobiliC 75000 25000 false none = some 12500 := by decide

/-! ## TU tributi minori art. 15 c. 1 ← TU registro allegato 3 -/

/-- @fonte tu_tributi_minori 15 1
Stamp duties on insurance acts «sono compenetrate» in the insurance tax. The
ordinary duty displaced is computed from the stamp-duty tariff (TU registro
allegato 3) for the act's voce.
@collega tu_registro all.3 tariffa.I.2.1
@collega tu_registro all.3 tariffa.I.9.1 -/
def bolloSeparatoC (attoInerenteContrattoAssicurazione : Bool) (v : Registro.Allegati.VoceBollo)
    (f : Registro.Allegati.FattiBollo) : Euro :=
  TributiMinori.bolloSeparato attoInerenteContrattoAssicurazione (Registro.Allegati.impostaVoce v f)

theorem bolloSeparatoC_eq (a : Bool) (v : Registro.Allegati.VoceBollo) (f : Registro.Allegati.FattiBollo) :
    bolloSeparatoC a v f = TributiMinori.bolloSeparato a (Registro.Allegati.impostaVoce v f) := rfl

/-- A receipt for 500 euro: 2 euro of bollo, none if it is a premium receipt. -/
example : bolloSeparatoC false .I_9_1 { somma := 50000 } = 200
    ∧ bolloSeparatoC true .I_9_1 { somma := 50000 } = 0 := by decide

/-! ## TU tributi minori art. 96 c. 1 ← TU registro allegato 2 -/

/-- The cadastral services of the TU registro allegato 2 tabella («Servizi
Catastali»: numbers 5–7). Numbers 1–4, including the Anagrafe Immobiliare
Integrata, are under «Servizi ipotecari». -/
def servizioCatastale : Registro.Allegati.ServizioIpoCatastale → Bool
  | .s5_1 | .s5_1_1 | .s6_1 _ | .s7_1 | .s7_2 | .s7_3 | .s7_4 => true
  | _ => false

/-- @fonte tu_tributi_minori 96 1
The listed public bodies and charities are exempt «dal pagamento … di quelli
relativi ai servizi catastali indicati nella tabella delle tasse per i
servizi ipotecari e catastali di cui all'allegato 2» of the TU registro.
Mortgage services stay due.
@collega tu_registro all.2 tasse.5.1
@collega tu_registro all.2 tasse.6.1
@collega tu_registro all.2 tasse.7.1 -/
def tassaServizioEnteC (e : TributiMinori.EnteEsente) (s : Registro.Allegati.ServizioIpoCatastale)
    (telematica interessePA : Bool) : Euro :=
  if TributiMinori.enteEsenteTributiSpeciali e && servizioCatastale s then 0
  else Registro.Allegati.tassaServizioVoce s telematica interessePA

/-- A municipality asking for a voltura pays nothing, but pays for a mortgage
inspection. -/
example : tassaServizioEnteC .comune .s7_1 false false = 0
    ∧ tassaServizioEnteC .comune (.s2_1 false) false false = 800
    ∧ tassaServizioEnteC .altro .s7_1 false false = 7000 := by decide

/-! ## TU tributi minori art. 41 c. 2 ← TU adempimenti art. 58 cc. 1–2 -/

/-- @fonte tu_tributi_minori 41 2
IVIE taxpayers are «i soggetti indicati all'articolo 58, comma 1» of the TU
adempimenti who own the property or hold another real right on it.
@collega tu_adempimenti 58 1 -/
def soggettoIvieC (a : Adempimenti.AttivitaEstera) (proprietarioODirittoReale : Bool) : Bool :=
  Adempimenti.obbligoQuadroRW a && proprietarioODirittoReale

/-- @fonte tu_tributi_minori 41 2
«Nei casi di esonero previsti dall'articolo 58, comma 2 … gli intermediari
ivi indicati» apply and pay the tax. Of the three c. 2 cases only the first
has «intermediari» (assets entrusted to resident intermediaries who withhold),
so only that one is read as triggering the intermediary's duty.
@collega tu_adempimenti 58 2 -/
def adempimentoIntermediarioIvieC (a : Adempimenti.AttivitaEstera) (provvistaFornita : Bool) :
    TributiMinori.AdempimentoIntermediarioIvie :=
  TributiMinori.adempimentoIntermediarioIvie a.gestitaDaIntermediarioConRitenuta provvistaFornita

theorem adempimentoIntermediarioIvieC_eq (a : Adempimenti.AttivitaEstera) (p : Bool) :
    adempimentoIntermediarioIvieC a p
      = TributiMinori.adempimentoIntermediarioIvie a.gestitaDaIntermediarioConRitenuta p := rfl

/-! ## Anomalies -/

/-- Iterating the art. 303 c. 1 term from its own expiry. -/
def termineArt303Iterato (dovuta : Adempimenti.ParteB.Data) : Nat → Adempimenti.ParteB.Data
  | 0 => Adempimenti.ParteB.terminePretesa (.attoNonRegistrato dovuta)
  | n + 1 => Adempimenti.ParteB.terminePretesa (.attoNonRegistrato (termineArt303Iterato dovuta n))

theorem addAnni5_anno (d : Adempimenti.ParteB.Data) : (d.addAnni 5).anno ≥ d.anno + 5 := by
  simp only [Adempimenti.ParteB.Data.addAnni, Adempimenti.ParteB.Data.addMesi]
  omega

/-- **Anomaly: circular restart of the art. 303 c. 1 term (TU registro art. 19
c. 1 e) ↔ TU adempimenti art. 303 c. 1).**

TU registro art. 19 c. 1 e) makes registration d'ufficio apply to «atti
soggetti a registrazione in termine fisso rispetto ai quali e' intervenuta
la decadenza di cui all'articolo 303, comma 1». TU adempimenti art. 303 c. 1
makes the five-year term run from when «a norma dell'articolo 19, comma 1,
lettere c), d) ed e) … si e' verificato il fatto che legittima la
registrazione d'ufficio».

Under lettera e) that fact is the decadenza itself. Read literally, each
expiry opens a new five-year term, so the tax on an unregistered fixed-term
deed never lapses. The n-th restarted term ends at least 5·(n+1) years after
registration was due. -/
theorem art303_termine_ricorrente (d : Adempimenti.ParteB.Data) (n : Nat) :
    (termineArt303Iterato d n).anno ≥ d.anno + 5 * (n + 1) := by
  induction n with
  | zero =>
    have := addAnni5_anno d
    simp only [termineArt303Iterato, Adempimenti.ParteB.terminePretesa]
    omega
  | succ n ih =>
    have := addAnni5_anno (termineArt303Iterato d n)
    simp only [termineArt303Iterato, Adempimenti.ParteB.terminePretesa] at *
    omega

/-- **Anomaly: the reduced sanction differs across parallel liquidation
notices.**

The two notices differ only in the act liquidated:
- for TU registro art. 45 c. 3, TU sanzioni art. 41-bis c. 2 applies art. 38
  c. 1 «ridotto di un terzo» if paid in time;
- for art. 118 c. 3, TU sanzioni art. 48-bis applies art. 38 c. 1 «ridotta a
  un terzo».

TU registro art. 13 c. 1-bis likewise has «ridotto a un terzo». On 1.000 euro
of higher tax paid in time, the art. 45 notice carries 166,67 euro of
sanction, the art. 118 and art. 13 c. 1-bis notices 83,33 euro. -/
theorem riduzione_sanzione_divergente :
    Sanzioni.liquidazioneArt45 100000 true = 16667
    ∧ Sanzioni.liquidazioneArt118 100000 true = 8333
    ∧ sanzioneAvvisoPubblicitaC 100000 0 60 = 8333 := by decide

/-- **Anomaly (inherited from d.P.R. 131/1986 artt. 5 and 40): the art. 37
carve-outs of TU registro artt. 5 c. 2 and 44 c. 1 differ.**

- Art. 5 c. 2: «La disposizione del secondo periodo non si applica alle
  operazioni esenti e imponibili ai sensi dell'articolo 37, comma 1, lettere
  h), i), l) e gg)».
- Art. 44 c. 1: «La disposizione del secondo periodo non si applica alle
  operazioni esenti ai sensi dell'articolo 37, comma 1, lettere h), i) e
  gg)».

Take an intra-group supply of an instrumental building, exempt under l). For
art. 5 it is not deemed subject to IVA, so a private writing on it needs
registration in termine fisso. For art. 44 it is deemed subject to IVA, so
registro tax is fixed. -/
theorem art5_art44_lettera_l :
    let f : Iva.FattiImmobile := ⟨.strumentalePerNatura, false, 10, false⟩
    Iva.cessioneStrumentaleEsente f = true
    ∧ consideraSoggettaIvaC { soggettaIva := false, infragruppoIva := true } (.cessione f) = false
    ∧ soggettaIvaArt44C { soggettaIva := false, infragruppoIva := true } (.cessione f) = true := by
  decide

/-- **Anomaly: TU registro art. 47 c. 5 is wider than the art. 299 c. 10 it
points to.**

- Art. 47 c. 5: «Le disposizioni di cui al comma 1 non si applicano per le
  cessioni aventi a oggetto immobili a uso abitativo e relative pertinenze, la
  cui base imponibile e' determinata ai sensi dell'articolo 299, comma 10».
- TU adempimenti art. 299 c. 10: «per le sole cessioni nei confronti di
  persone fisiche che non agiscano nell'esercizio di attivita' commerciali …
  e su richiesta della parte acquirente».

Read literally, art. 47 c. 5 excludes c. 1 for every sale of a dwelling.
Where art. 299 c. 10 does not apply, the base it points to is no rule at all.
Its only figure is «il corrispettivo pattuito», which art. 299 c. 10 says
must be stated. That figure differs from the c. 1 a) «valore del bene».
`baseCessioneC` uses the restrictive reading. Here a company buys a dwelling
worth 250.000 euro for 200.000 euro. -/
theorem art47c5_lacuna :
    let c : Registro.ContrattoBase := .a_traslativo 25000000
    (Adempimenti.ParteB.prezzoValore false true false .primaCasa 100000 20000000 0).1 = 20000000
    ∧ Registro.baseCessione true c 20000000 ≠ Registro.baseImponibile c
    ∧ baseCessioneC false true false .primaCasa 100000 c = 25000000 := by decide

/-- **Anomaly: the bank-draft endorsement note cites the wrong comma of TU
sanzioni art. 52.**

TU registro allegato 3, tariffa parte I, art. 5 c. 2, nota 1: «Nel caso di
girata ad altro fine la cambiale si considera come irregolare di bollo a
tutti gli effetti e si applica la sanzione di cui all'articolo 52, comma 3,
del testo unico delle sanzioni tributarie».

TU sanzioni art. 52:
- c. 3 punishes «L'omessa o infedele dichiarazione di conguaglio prevista
  dall'articolo 150, commi 5 e 10» (80 % of the tax);
- the rule for bills is c. 2: «le violazioni relative alle cambiali sono
  punite con la sanzione amministrativa da due a dieci volte l'imposta, con
  un minimo di euro 100».

The note's draft is an irregular bill, so the reference fits c. 2. Read
literally, it gives a sanction below the c. 2 minimum: on 100 euro of duty,
80 euro against 200–1.000 euro. The link is left unwired. -/
theorem vaglia_art52c3 :
    Registro.Allegati.vagliaRegolare [.altro] = false
    ∧ Sanzioni.dichiarazioneConguaglio 10000 none = 8000
    ∧ Sanzioni.bolloCambiali 10000 = ⟨20000, 100000⟩ := by decide

end LeanLeggi.Codice.Collegamenti
