import LeanLeggi.Codice.Adempimenti.VocabolarioB
/-!
# TU adempimenti e accertamento, artt. 298–305
Registration tax: value of goods, rectification of property and business
values, cadastral value (valore catastale), leases, time limits.
-/
namespace LeanLeggi.Codice.Adempimenti.ParteB
open LeanLeggi.Codice

/-! ## Art. 298 — Valore -/

/-- @fonte tu_adempimenti 298 1
Registration tax base: the value declared in the deed and, if missing or
higher, the consideration agreed for the whole duration of the contract
(save cc. 2–4). -/
def valoreRegistro (dichiarato : Option Euro) (corrispettivo : Euro) : Euro :=
  match dichiarato with
  | some v => max v corrispettivo
  | none => corrispettivo

/-- @fonte tu_adempimenti 298 2
Real estate: market value. Businesses: total market value of the assets,
including goodwill, excluding goods of art. 7 tariff part I and art. 12
table, net of liabilities from mandatory books or deeds of certain date,
except those the seller undertook to pay and those on excluded goods. -/
def valoreAzienda (beni avviamento beniEsclusi passivita passivitaAlienante passivitaBeniEsclusi : Euro) : Euro :=
  beni + avviamento - beniEsclusi - (passivita - passivitaAlienante - passivitaBeniEsclusi)

/-- Comparison elements for real estate value control (c. 3). -/
structure ElementiValore where
  /-- transfers, divisions and court valuations of the same or similar
  properties within three years before the deed -/
  comparabili : List (Data × Euro)
  redditoNetto : Option Euro
  /-- capitalisation rate, in basis points -/
  tassoCapitalizzazioneBp : Option Nat
  altriElementi : List Euro

/-- @fonte tu_adempimenti 298 3
The office checks the value against transfers and court valuations of the
same or similar properties not older than three years before the deed, the
net income capitalised at the local average rate, and any other element
(also from municipalities). Returns the admissible comparison values. -/
def elementiAmmessi (dataAtto : Data) (e : ElementiValore) : List Euro :=
  (e.comparabili.filter (fun c => Data.le ⟨dataAtto.anno - 3, dataAtto.mese, dataAtto.giorno⟩ c.1
    && Data.le c.1 dataAtto)).map (·.2) ++
  (match e.redditoNetto, e.tassoCapitalizzazioneBp with
   | some r, some t => if t > 0 then [r * 10000 / t] else []
   | _, _ => []) ++ e.altriElementi

/-- @fonte tu_adempimenti 298 4
For businesses the office also uses assessments for other taxes, may carry
out accesses and inspections (art. 161), and checks the allocation of the
price under art. 27 c. 4 TU registro.
@parziale list of control instruments only -/
def controlliAzienda : List String :=
  ["accertamenti altre imposte", "accessi, ispezioni e verifiche art. 161", "ripartizione corrispettivo art. 27 c. 4 TU registro"]

/-! ## Art. 299 — Rettifica e valore catastale -/

/-- @fonte tu_adempimenti 299 1
If market value exceeds the declared value or price, the same act rectifies
and liquidates the higher tax with interest and penalties. Returns the
higher tax at the given rate. -/
def maggioreImpostaRegistro (venale dichiarato : Euro) (aliquotaPct : Int) : Euro :=
  if venale > dichiarato then pct (venale - dichiarato) aliquotaPct 100 else 0

/-- Contents of the rectification notice. -/
structure AvvisoRettificaRegistro where
  valorePerBene : Bool
  elementiArt298 : Bool
  aliquoteECalcolo : Bool
  impostaInCasoRicorso : Bool
  motivazioneEAllegati : Bool
  notificatoDaSoggettoAbilitato : Bool   -- c. 4

/-- @fonte tu_adempimenti 299 2
@fonte tu_adempimenti 299 3
@fonte tu_adempimenti 299 4
The notice states the value of each good, the art. 298 elements used, the
rates and calculation, the tax due on appeal; reasons in fact and law with
referenced acts attached (otherwise «annullabile»); notified by bailiffs,
special or municipal messengers or of the justice of the peace. -/
def avvisoRegistroValido (a : AvvisoRettificaRegistro) : Bool :=
  a.valorePerBene && a.elementiArt298 && a.aliquoteECalcolo && a.impostaInCasoRicorso &&
  a.motivazioneEAllegati && a.notificatoDaSoggettoAbilitato

/-- Cadastral class of a property (c. 5). -/
inductive ClasseCatastale
  | terreno                    -- a) reddito dominicale
  | gruppoB                    -- b)
  | c1OGruppoE                 -- c)
  | a10OGruppoD                -- d)
  | primaCasa                  -- e)
  | altraAbitazioneOAltro      -- f)
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 299 5 a
@fonte tu_adempimenti 299 5 b
@fonte tu_adempimenti 299 5 c
@fonte tu_adempimenti 299 5 d
@fonte tu_adempimenti 299 5 e
@fonte tu_adempimenti 299 5 f
Multipliers on the revalued cadastral income (×100 to keep 40.80):
90, 168, 40.80, 60, 110, 120. -/
def moltiplicatore100 : ClasseCatastale → Int
  | .terreno => 9000
  | .gruppoB => 16800
  | .c1OGruppoE => 4080
  | .a10OGruppoD => 6000
  | .primaCasa => 11000
  | .altraAbitazioneOAltro => 12000

/-- @fonte tu_adempimenti 299 8
Multipliers may be changed by MEF decree; changes apply to deeds formed from
the fifteenth day after publication. `dm` overrides the statutory one. -/
def moltiplicatoreVigente (c : ClasseCatastale) (dm : Option (Data × Int)) (dataAtto : Data) : Int :=
  match dm with
  | some (pubblicazione, m) => if Data.le (pubblicazione.addGiorni 15) dataAtto then m else moltiplicatore100 c
  | none => moltiplicatore100 c

def valoreCatastale (c : ClasseCatastale) (renditaRivalutata : Euro) : Euro :=
  renditaRivalutata * moltiplicatore100 c / 100

/-- @fonte tu_adempimenti 299 5
@fonte tu_adempimenti 299 6
@fonte tu_adempimenti 299 7
@fonte tu_adempimenti 299 9
No rectification for properties with cadastral income declared at not less
than the cadastral value (c. 5) — and for bare ownership and rights of
enjoyment on that basis under artt. 51–52 TU registro (c. 6) — except
building land (c. 7). By c. 9 cc. 5–8 do not apply to «cessioni di immobili
… diverse da quelle disciplinate dal comma 10»: among transfers only the
c. 10 ones (dwellings sold to private natural persons) keep the safe
harbour, while deeds that are not «cessioni» (e.g. divisions, constitution
of real rights) are untouched by c. 9 and keep it. -/
def esenteDaRettifica (c : ClasseCatastale) (renditaRivalutata dichiarato : Euro)
    (edificabile cessioneComma10 : Bool) (cessione : Bool := true) : Bool :=
  (!cessione || cessioneComma10) && !edificabile && dichiarato ≥ valoreCatastale c renditaRivalutata

theorem prima_casa_valore : valoreCatastale .primaCasa 100000 = 11000000 := by decide

/-- @fonte tu_adempimenti 299 10
For sales of dwellings (and appurtenances) to natural persons not acting
in business, on the buyer's request to the notary, the base for registration,
mortgage and cadastral taxes is the cadastral value regardless of the price
(the price must still be stated); notarial fees are cut by 30% (save art.
254 c. 1 d)). Returns (tax base, notarial fee). -/
def prezzoValore (personaFisicaPrivata abitativo richiesta : Bool)
    (c : ClasseCatastale) (renditaRivalutata corrispettivo onorario : Euro) : Euro × Euro :=
  if personaFisicaPrivata && abitativo && richiesta then
    (valoreCatastale c renditaRivalutata, onorario - pct onorario 30 100)
  else (corrispettivo, onorario)

/-- Declaration on payment and agents (c. 11). -/
structure DichiarazioneCessione where
  modalitaPagamento : Bool
  mediatore : Option Bool        -- a) whether an agent was used: some true with data, some false none
  datiMediatore : Bool
  codiceFiscale : Bool           -- b)
  spesaMediazione : Bool         -- c)

/-- @fonte tu_adempimenti 299 11 a
@fonte tu_adempimenti 299 11 b
@fonte tu_adempimenti 299 11 c
@fonte tu_adempimenti 299 12
At the sale (also VAT sales) the parties declare the payment methods,
whether an agent was used (and its data), tax code/VAT number, agent's fee
or invoice; omission, incompleteness or falsity brings the art. 43-bis
penalty and rectification of value under c. 1. -/
def dichiarazioneCompleta (d : DichiarazioneCessione) : Bool :=
  d.modalitaPagamento && d.codiceFiscale &&
  (match d.mediatore with
   | some true => d.datiMediatore && d.spesaMediazione
   | some false => true
   | none => false)

def rettificaPerDichiarazione (d : DichiarazioneCessione) : Bool := !dichiarazioneCompleta d

/-! ## Art. 300 -/

/-- @fonte tu_adempimenti 300 1
No complementary tax (art. 46 c. 1 TU registro) if the rent of a property
with cadastral income is at least 10% of its art. 299 cc. 5–7 value; later
annuities can still be liquidated. -/
def complementareEsclusa (canone : Euro) (c : ClasseCatastale) (renditaRivalutata : Euro) (primaAnnualita : Bool) : Bool :=
  primaAnnualita && canone ≥ pct (valoreCatastale c renditaRivalutata) 10 100

/-! ## Art. 301 -/

/-- @fonte tu_adempimenti 301 1
@fonte tu_adempimenti 301 2
Without declared value or price, the office determines the base (art. 299
for property and businesses); without date, the date of registration is
assumed (penalty of art. 45 TU sanzioni). -/
def dataAtto (dataIndicata : Option Data) (registrazione : Data) : Data := dataIndicata.getD registrazione

def baseSenzaIndicazioni (dichiarato corrispettivo : Option Euro) (determinataUfficio : Euro) : Euro :=
  match dichiarato, corrispettivo with
  | none, none => determinataUfficio
  | some v, some c => max v c
  | some v, none => v
  | none, some c => c

/-! ## Art. 302 -/

/-- @fonte tu_adempimenti 302 1
Income tax powers (titoli I–III) may be used also for registration,
mortgage and cadastral taxes (art. 10-bis Statuto preserved). -/
def poteriEstesi (imposta : String) : Bool :=
  ["registro", "ipotecaria", "catastale"].contains imposta

/-! ## Art. 303 — Decadenza -/

/-- Kind of claim for registration tax. -/
inductive PretesaRegistro
  | attoNonRegistrato (dovutaRegistrazione : Data)        -- c. 1
  | rettificaValore (registrazioneOPagamento : Data)      -- c. 2
  | principale (richiesta : Data)                         -- c. 3 a)
  | complementare (decorrenza : Data)                     -- c. 3 b)
  | suppletiva (registrazioneODenuncia : Data)            -- c. 3 c)
  | annualitaSuccessive (annoScadenza : Int)              -- c. 4
  deriving DecidableEq, Repr

/-- @fonte tu_adempimenti 303 1
@fonte tu_adempimenti 303 2
@fonte tu_adempimenti 303 3 a
@fonte tu_adempimenti 303 3 b
@fonte tu_adempimenti 303 3 c
@fonte tu_adempimenti 303 4
@fonte tu_adempimenti 304 1
Time limits «a pena di decadenza»: five years for unregistered deeds (from
when registration was due or the ex officio event) and art. 23
declarations; two years from registration for value rectification; three
years for principal, complementary (from the declaration, the court
decision, or registration for hidden price) and supplementary tax; 31 Dec of
the fifth year after the due date for later annuities. Terms run from
spontaneous regularisation where it occurred (art. 304). -/
def terminePretesa (p : PretesaRegistro) (regolarizzazione : Option Data := none) : Data :=
  let t := match p with
    | .attoNonRegistrato d => d.addAnni 5
    | .rettificaValore d => d.addAnni 2
    | .principale d | .complementare d | .suppletiva d => d.addAnni 3
    | .annualitaSuccessive a => Data.fineAnno (a + 5)
  match regolarizzazione, p with
  | some r, .attoNonRegistrato _ => r.addAnni 5
  | some r, .rettificaValore _ => r.addAnni 2
  | some r, .principale _ | some r, .complementare _ | some r, .suppletiva _ => r.addAnni 3
  | _, _ => t

/-- @fonte tu_adempimenti 303 5
The liquidation notice is notified as in art. 299 c. 4. -/
def modalitaNotificaLiquidazione : String := "articolo 299, comma 4"

/-- @fonte tu_adempimenti 303 6
Penalties within the term for the related tax; if no tax is due, five years
from the violation. -/
def termineSanzioniRegistro (terminiImposta : Option Data) (violazione : Data) : Data :=
  terminiImposta.getD (violazione.addAnni 5)

/-- @fonte tu_adempimenti 303 7
Lapse does not exempt from tax on voluntary registration or on use of the
deed (art. 6 TU registro). -/
def impostaDovutaDopoDecadenza (registrazioneVolontaria caso_uso : Bool) : Bool :=
  registrazioneVolontaria || caso_uso

/-! ## Art. 305 -/

/-- @fonte tu_adempimenti 305 1
The credit for definitively assessed tax is time-barred in ten years. -/
def prescrizioneRegistro (definitivo : Data) : Data := definitivo.addAnni 10

end LeanLeggi.Codice.Adempimenti.ParteB
