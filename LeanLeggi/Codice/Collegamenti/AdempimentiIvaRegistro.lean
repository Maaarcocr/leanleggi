import LeanLeggi.Codice.Adempimenti.Art019_031
import LeanLeggi.Codice.Adempimenti.Art269_275
import LeanLeggi.Codice.Adempimenti.Art306_313
import LeanLeggi.Codice.Iva.Art068_071
import LeanLeggi.Codice.Iva.Art126_135
import LeanLeggi.Codice.Registro.Art112_118
/-!
# TU adempimenti → TU IVA and TU registro

Inputs of the TU adempimenti that stand for a TU IVA status (art. 133 c. 5
exemption, art. 70 direct identification) or a TU registro rule (art. 118
c. 1 self-assessment) computed from those encodings. Wired variants end in
`C`.
-/
namespace LeanLeggi.Codice.Collegamenti.AdempimentiIvaRegistro
open LeanLeggi.Codice
open LeanLeggi.Codice.Adempimenti

/-! ## Art. 23 c. 6 ← TU IVA art. 133 -/

/-- @fonte tu_adempimenti 23 6
@collega tu_iva 133 5
«I soggetti esonerati dagli adempimenti relativi all'imposta sul valore
aggiunto ai sensi dell'articolo 133»: farm producers with a volume up to
7,000 euro, at least two thirds from Table A sales, that did not opt out. -/
def obbligoCommi2_4C (f : Iva.ParteB.FattiEsonero) : Bool := obbligoCommi2_4 (Iva.ParteB.esoneroAgricolo f)

theorem obbligoCommi2_4C_eq (f : Iva.ParteB.FattiEsonero) :
    obbligoCommi2_4C f = obbligoCommi2_4 (Iva.ParteB.esoneroAgricolo f) := rfl

example : obbligoCommi2_4C ⟨600000, 500000, false⟩ = false ∧ obbligoCommi2_4C ⟨800000, 800000, false⟩ = true := by
  decide

/-! ## Art. 275 c. 2 ← TU IVA art. 70 -/

/-- @fonte tu_adempimenti 275 1
@fonte tu_adempimenti 275 2
@collega tu_iva 70 2
@collega tu_iva 70 5
«soggetti non residenti di cui all'articolo 70»: non-residents admitted to
direct identification (art. 70 c. 5) who filed a complete art. 70 c. 2
declaration. -/
def ufficioIvaC (residente stabileOrgORappresentante attivitaInUE paeseTerzoConAssistenza : Bool)
    (d : Iva.DatiIdentificazione) (domicilio ufficioDesignato : String) : String :=
  ParteB.ufficioIva residente stabileOrgORappresentante
    (Iva.identificazioneDirettaAmmessa attivitaInUE paeseTerzoConAssistenza && Iva.identificazioneCompleta d)
    domicilio ufficioDesignato

theorem ufficioIvaC_eq (r s a p : Bool) (d : Iva.DatiIdentificazione) (x y : String) :
    ufficioIvaC r s a p d x y = ParteB.ufficioIva r s
      (Iva.identificazioneDirettaAmmessa a p && Iva.identificazioneCompleta d) x y := rfl

/-- A non-resident from a third country without mutual-assistance
instruments cannot identify directly: Direzione provinciale II di Roma. -/
example : ufficioIvaC false false false false ⟨true, true, true, true, true⟩ "Milano" "Pescara" =
    "Direzione provinciale II di Roma" := by decide

/-! ## Art. 307 c. 2 ← TU registro art. 118 c. 1 -/

/-- @fonte tu_adempimenti 307 2
@fonte tu_adempimenti 307 4
@collega tu_registro 118 1
Mortgage tax is collected at the request of the formality «salvo quanto
disposto dall'articolo 118, comma 1» TU registro: self-assessment on the
succession declaration (filed, no notice of assessment yet). -/
def momentoRiscossioneIpotecariaC (richiestaFormalita : ParteB.Data)
    (dichiarazioneSuccessionePresentata accertamentoNotificato : Bool) : Option ParteB.Data :=
  ParteB.momentoRiscossioneIpotecaria richiestaFormalita
    (Registro.autoliquidazioneAmmessa dichiarazioneSuccessionePresentata accertamentoNotificato)

theorem momentoRiscossioneIpotecariaC_eq (d : ParteB.Data) (p n : Bool) :
    momentoRiscossioneIpotecariaC d p n =
      ParteB.momentoRiscossioneIpotecaria d (Registro.autoliquidazioneAmmessa p n) := rfl

example : momentoRiscossioneIpotecariaC ⟨2027, 2, 1⟩ false false = some ⟨2027, 2, 1⟩ ∧
    momentoRiscossioneIpotecariaC ⟨2027, 2, 1⟩ true false = none := by decide

end LeanLeggi.Codice.Collegamenti.AdempimentiIvaRegistro
