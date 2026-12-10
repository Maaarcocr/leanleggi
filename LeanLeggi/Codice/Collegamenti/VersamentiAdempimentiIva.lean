import LeanLeggi.Codice.Versamenti.Art072_088
import LeanLeggi.Codice.Versamenti.Art177_191
import LeanLeggi.Codice.Adempimenti.Art291_294
import LeanLeggi.Codice.Adempimenti.Art298_305
import LeanLeggi.Codice.Iva.Art064_067
import LeanLeggi.Codice.Iva.Art108_116
/-!
# Collegamenti: TU versamenti → TU adempimenti e TU IVA

Terms and values that TU versamenti takes from TU adempimenti (artt. 292 c. 2,
293 c. 1, 299 c. 5) and TU IVA (artt. 64 c. 6, 111 c. 1), computed from their
encodings. Dates of the other acts are converted to `Versamenti.Data`.
-/
namespace LeanLeggi.Codice.Collegamenti.VersamentiAdempimentiIva
open LeanLeggi.Codice

/-- A TU adempimenti date as a TU versamenti date. -/
def daAdempimenti (d : Adempimenti.ParteB.Data) : Versamenti.Data := ⟨d.anno.toNat, d.mese, d.giorno⟩

/-- A TU IVA date as a TU versamenti date. -/
def daIva (d : Iva.ParteB.Data) : Versamenti.Data := ⟨d.anno.toNat, d.mese, d.giorno⟩

/-! ## Art. 17 c. 1 — offset of State credits within the art. 292 c. 2 terms -/

/-- @fonte tu_versamenti 17 1
@collega tu_adempimenti 292 2
@collega tu_adempimenti 292 4
«entro i termini previsti dall'articolo 292, comma 2»: the offset after an
art. 243 communication is made within the days of art. 292: 60 from receipt
(c. 2), or 90 «decorrenti dalla data di trasmissione telematica dell'invito»
when the invitation goes through the filing intermediary (c. 4, with c. 3
a)). In that case `ricevimento` is the date of the telematic transmission.

Retagged (review): the 90 days are in art. 292 c. 4, not c. 3. -/
def entroTerminiArt292 (invitoTelematicoIntermediario : Bool) (ricevimento compensazione : Adempimenti.ParteB.Data) : Bool :=
  Adempimenti.ParteB.Data.le compensazione
    (ricevimento.addGiorni (Adempimenti.ParteB.giorniPagamento (.automatico invitoTelematicoIntermediario)))

/-- @fonte tu_versamenti 17 1
@collega tu_adempimenti 292 2 -/
def compensazioneSanzioniAmmessaC (c : Versamenti.CreditoPA) (daComunicazioneIrregolarita invitoTelematico : Bool)
    (ricevimento compensazione : Adempimenti.ParteB.Data) : Bool :=
  Versamenti.compensazioneSanzioniAmmessa c daComunicazioneIrregolarita
    (entroTerminiArt292 invitoTelematico ricevimento compensazione)

theorem compensazioneSanzioniAmmessaC_eq (c : Versamenti.CreditoPA) (d i : Bool) (r k : Adempimenti.ParteB.Data) :
    compensazioneSanzioniAmmessaC c d i r k =
      Versamenti.compensazioneSanzioniAmmessa c d (entroTerminiArt292 i r k) := rfl

theorem entroTerminiArt292_esempio :
    entroTerminiArt292 false ⟨2028, 3, 1⟩ ⟨2028, 4, 30⟩ = true ∧
    entroTerminiArt292 false ⟨2028, 3, 1⟩ ⟨2028, 5, 1⟩ = false := by decide

/-! ## Art. 82 c. 1 — recovery of wrong refunds -/

/-- @fonte tu_versamenti 82 1
@collega tu_adempimenti 293 1
«o, se piu' ampio, entro il termine di cui all'articolo 293, comma 1 …
maggiorato di dodici mesi»: the art. 293 c. 1 term computed from its
encoding (the ordinary case of c. 1, with its 1-bis and 6 adjustments as
given in `f`). -/
def termineCartellaRecuperoC (annoRimborso : Nat) (f : Adempimenti.ParteB.FattiTermine) : Versamenti.Data :=
  Versamenti.termineCartellaRecupero annoRimborso
    (daAdempimenti (Adempimenti.ParteB.termineAccertamento { f with caso := .ordinario }))

theorem termineCartellaRecuperoC_eq (a : Nat) (f : Adempimenti.ParteB.FattiTermine) :
    termineCartellaRecuperoC a f = Versamenti.termineCartellaRecupero a
      (daAdempimenti (Adempimenti.ParteB.termineAccertamento { f with caso := .ordinario })) := rfl

/-- Return filed in 2027, refund paid in 2028: the art. 293 term (31 December
2032) plus twelve months beats the third year after the refund. -/
theorem termineCartellaRecuperoC_esempio :
    termineCartellaRecuperoC 2028 { caso := .ordinario, annoDichiarazione := 2027 } = ⟨2033, 12, 31⟩ := by
  decide

/-! ## Art. 180 c. 1 — base price of the auction -/

/-- @fonte tu_versamenti 180 1
@collega tu_adempimenti 299 5
«pari all'importo stabilito a norma dell'articolo 299, comma 5 … moltiplicato
per tre»: three times the cadastral value (revalued cadastral income times
the c. 5 multiplier of the property's class). -/
def prezzoBase180C (c : Adempimenti.ParteB.ClasseCatastale) (renditaRivalutata : Euro) : Euro :=
  Versamenti.ParteB.prezzoBase180 (Adempimenti.ParteB.valoreCatastale c renditaRivalutata)

theorem prezzoBase180C_eq (c : Adempimenti.ParteB.ClasseCatastale) (r : Euro) :
    prezzoBase180C c r = Versamenti.ParteB.prezzoBase180 (Adempimenti.ParteB.valoreCatastale c r) := rfl

/-- A dwelling (not first home) with revalued cadastral income 1,000 euro:
cadastral value 120,000, base price 360,000 euro. -/
theorem prezzoBase180C_esempio : prezzoBase180C .altraAbitazioneOAltro 100000 = 36000000 := by decide

/-- @fonte tu_versamenti 180 2
@collega tu_adempimenti 299 5
The residual rule: the c. 1 amount when the property has a class and
cadastral income. -/
def prezzoBaseResiduale180C (dati : Option (Adempimenti.ParteB.ClasseCatastale × Euro)) (terrenoEdificabile : Bool)
    (periziaUfficio importoDaRenditaAttribuita : Option Euro) : Option Euro :=
  Versamenti.ParteB.prezzoBaseResiduale180
    (dati.map fun (c, r) => Adempimenti.ParteB.valoreCatastale c r) terrenoEdificabile periziaUfficio
    importoDaRenditaAttribuita

/-- With the art. 180 value wired, the 120,000 euro floor of art. 177 c. 2
(value «determinato a norma dell'articolo 180» less prior mortgages) is met
by an ordinary dwelling (class f), multiplier 120) from a revalued cadastral
income of 333.34 euro. -/
theorem soglia177_rendita :
    prezzoBase180C .altraAbitazioneOAltro 33333 < Versamenti.ParteB.euroInteri 120000 ∧
    prezzoBase180C .altraAbitazioneOAltro 33334 ≥ Versamenti.ParteB.euroInteri 120000 := by decide

/-! ## Art. 7 c. 9 — subcontractors under reverse charge -/

/-- @fonte tu_versamenti 7 9
@collega tu_iva 64 6
«soggetti subappaltatori ai quali si applica l'articolo 64, comma 6»: whether
the reverse charge of TU IVA art. 64 c. 6 applies to the operation. -/
def limiteSubappaltatoreC (o : Iva.OperazioneReverseCharge) (autorizzazioneUELogistica : Bool)
    (volumeAffari daSubappalto : Euro) : Option Euro :=
  Versamenti.limiteSubappaltatore (Iva.reverseChargeC6 o autorizzazioneUELogistica) volumeAffari daSubappalto

theorem limiteSubappaltatoreC_eq (o : Iva.OperazioneReverseCharge) (a : Bool) (v s : Euro) :
    limiteSubappaltatoreC o a v s =
      Versamenti.limiteSubappaltatore (Iva.reverseChargeC6 o a) v s := rfl

/-- A building subcontractor working for a general contractor is outside art.
64 c. 6 a), so art. 7 c. 9 does not apply to it. -/
theorem limiteSubappaltatoreC_contraenteGenerale (v s : Euro) :
    limiteSubappaltatoreC (.a_subappaltoEdile true) false v s = none := rfl

/-! ## Artt. 4 c. 2 and 8 c. 3 — December IVA acconto -/

/-- @fonte tu_versamenti 8 3
@collega tu_iva 111 1
The deadline that art. 8 c. 3 leaves unchanged: 27 December (TU IVA art. 111
c. 1); ordinary sums keep the day-16 deadline; saldo/acconto from annual
returns stay with their own acts (`none`). -/
def scadenzaArt8C (t : Versamenti.TipoScadenza) (anno mese : Nat) : Option Versamenti.Data :=
  match t with
  | .accontoIvaDicembre => some (daIva (Iva.ParteB.termineAcconto anno))
  | _ => Versamenti.scadenzaArt8 t anno mese

theorem scadenzaArt8C_eq (t : Versamenti.TipoScadenza) (a m : Nat) (h : t ≠ .accontoIvaDicembre) :
    scadenzaArt8C t a m = Versamenti.scadenzaArt8 t a m := by
  cases t <;> simp_all [scadenzaArt8C]

/-- @fonte tu_versamenti 4 2
@collega tu_iva 111 1 -/
def scadenzaF24EPC (t : Versamenti.TipoScadenza) (anno mese : Nat) : Option Versamenti.Data :=
  match t with
  | .accontoIvaDicembre => some (daIva (Iva.ParteB.termineAcconto anno))
  | _ => Versamenti.scadenzaF24EP t anno mese

theorem scadenzaF24EPC_eq (t : Versamenti.TipoScadenza) (a m : Nat) (h : t ≠ .accontoIvaDicembre) :
    scadenzaF24EPC t a m = Versamenti.scadenzaF24EP t a m := by
  cases t <;> simp_all [scadenzaF24EPC]

theorem scadenzaAccontoIva_2027 : scadenzaArt8C .accontoIvaDicembre 2027 12 = some ⟨2027, 12, 27⟩ := by decide

end LeanLeggi.Codice.Collegamenti.VersamentiAdempimentiIva
