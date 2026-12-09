import LeanLeggi.Codice.Iva.Art117_125
/-!
# TU IVA (D.Lgs. 10/2026), artt. 126–135: gruppo IVA (adempimenti,
responsabilità, revoca, esclusione, controlli), IVA per cassa, agricoltura
-/
namespace LeanLeggi.Codice.Iva.ParteB
open LeanLeggi.Codice

/-! ## Art. 126 — Adempimenti del gruppo IVA -/

/-- @fonte tu_iva 126 1
The group representative fulfils the obligations and exercises the rights of
art. 124 c. 6 «nei modi ordinari». -/
def soggettoAdempiente (rappresentante : Nat) : Nat := rappresentante

/-- Candidates for group representative. -/
structure CandidatoRappresentante where
  id : Nat
  /-- exercises the control of art. 122 c. 1 -/
  controllante : Bool
  puoOptare : Bool
  /-- volume d'affari or revenues of the period before the group -/
  volume : Euro
  /-- parent of a banking group (art. 37-bis c. 1 a) TUB) -/
  capogruppoBancaria : Bool := false

/-- @fonte tu_iva 126 2
Representative: the controlling subject of art. 122 c. 1; if it cannot opt,
the member with the highest volume d'affari or revenues in the previous
period; for banking groups (art. 122 c. 2) the parent bank. -/
def rappresentante (gruppoBancario : Bool) (cs : List CandidatoRappresentante) : Option Nat :=
  if gruppoBancario then (cs.find? (·.capogruppoBancaria)).map (·.id) else
  match cs.find? fun c => c.controllante && c.puoOptare with
  | some c => some c.id
  | none =>
    (cs.foldl (fun (acc : Option CandidatoRappresentante) c =>
      match acc with
      | none => some c
      | some a => if c.volume > a.volume then some c else some a) none).map (·.id)

/-- @fonte tu_iva 126 3
If the representative leaves while the option continues for the others, a
new one is chosen under c. 2 on the last return filed; effect from the day
after the cessation, notified by the new representative within thirty days.
Returns (new representative, effective date, notification deadline). -/
def subentroRappresentante (gruppoBancario : Bool) (restanti : List CandidatoRappresentante) (cessazione : Data) :
    Option Nat × Data × Data :=
  (rappresentante gruppoBancario restanti, cessazione.addGiorni 1, cessazione.addGiorni 30)

/-! ## Art. 127 — Responsabilità -/

/-- @fonte tu_iva 127 1
The representative is liable for the obligations connected with the option. -/
def responsabileOpzione (rappresentante : Nat) : Nat := rappresentante

/-- @fonte tu_iva 127 2
Other members are jointly liable with the representative for tax, interest
and penalties due after settlement and control. Returns the list of jointly
liable subjects. -/
def responsabiliInSolido (rappresentante : Nat) (partecipanti : List Nat) : List Nat :=
  rappresentante :: partecipanti.filter (· != rappresentante)

/-! ## Art. 128 — Opzioni e revoche -/

/-- @fonte tu_iva 128 1
Revocation is notified by the representative with the art. 131 c. 5
declaration, signed also by the other members. -/
def revocaValida (firmatari partecipanti : List Nat) (rappresentante : Nat) : Bool :=
  firmatari.contains rappresentante && partecipanti.all firmatari.contains

/-- @fonte tu_iva 128 2
Revocation applies to all members; filed 1 Jan–30 Sep: effect from next year;
1 Oct–31 Dec: from the second next year. -/
def annoEffettoRevoca (presentazione : Data) : Int := annoEfficacia presentazione

/-- @fonte tu_iva 128 3
D.P.R. 442/1997 (options by conduct) does not apply to group options and
revocations. -/
def applicaDPR442 (opzioneGruppo : Bool) : Bool := !opzioneGruppo

/-- @fonte tu_iva 128 4
Opting for the group ends the effects of the subject's earlier IVA options
«anche se non e' decorso il periodo minimo di permanenza». -/
def opzioniPrecedentiEfficaci (aderisceGruppo : Bool) (opzioni : List String) : List String :=
  if aderisceGruppo then [] else opzioni

/-! ## Art. 129 — Esclusione dal gruppo IVA -/

/-- @fonte tu_iva 129 1
The option of a subject lacking the art. 121 requirements is without effect
only for that subject. -/
def opzioneEfficaceSoggetto (requisitiArt121 : Bool) : Bool := requisitiArt121

/-- Events ending participation, c. 2. -/
inductive EventoUscita
  | a_veniMenoFinanziario
  | b_riconosciutoVeniMenoEconomicoOrganizzativo
  | c_sequestroGiudiziario
  | d_proceduraConcorsuale
  | e_liquidazioneOrdinaria
  deriving DecidableEq, Repr

/-- @fonte tu_iva 129 2
A member leaves the group on a) loss of financial link, b) recognised loss of
economic/organisational link (art. 122 c. 6), c) judicial seizure, d)
insolvency proceedings, e) ordinary liquidation. -/
def restaNelGruppo (eventi : List EventoUscita) : Bool := eventi.isEmpty

/-- @fonte tu_iva 129 3
Participation ends from the date of a), c), d), e) (for operations and
registered purchases from then; date = effect of the seizure order, judgment,
decree, order or shareholders' resolution); in case b) from the next year.
Returns the first date outside the group. -/
def dataUscita (e : EventoUscita) (dataEvento : Data) : Data :=
  match e with
  | .b_riconosciutoVeniMenoEconomicoOrganizzativo => ⟨dataEvento.anno + 1, 1, 1⟩
  | _ => dataEvento

/-- @fonte tu_iva 129 4
The group ends when there is no longer a plurality of members; the unclaimed
excess of the group passes to the member that was representative. Returns
(group ends, excess to representative). -/
def cessazioneGruppo (partecipanti : Nat) (eccedenzaNonRimborsata : Euro) : Bool × Euro :=
  if partecipanti < 2 then (true, eccedenzaNonRimborsata) else (false, 0)

/-- @fonte tu_iva 129 5
Cessation under cc. 2 and 4 is notified by the representative within thirty
days with the art. 131 c. 5 declaration. -/
def termineComunicazioneCessazione (evento : Data) : Data := evento.addGiorni 30

/-! ## Art. 130 — Attività di controllo -/

/-- Activities assigned to the dedicated structures (c. 2 a)–e)). -/
inductive AttivitaControllo
  | a_liquidazioneArt276 | b_controlloSostanziale | c_recuperoCreditiInesistenti
  | d_contenzioso | e_rimborsi
  deriving DecidableEq, Repr

/-- @fonte tu_iva 130 1
During the option, the inspection powers (TU adempimenti artt. 159, 161 and
part II title III chapters II–III) towards the group are exercised by the
existing structures named in the Agenzia's regulation, at no extra cost. -/
def strutturaCompetente (controlloSulGruppo : Bool) : String :=
  if controlloSulGruppo then "strutture individuate dal regolamento di amministrazione dell'Agenzia" else "ufficio ordinario"

/-- @fonte tu_iva 130 2
Those structures also handle a)–e). -/
def attivitaStruttureGruppo : List AttivitaControllo :=
  [.a_liquidazioneArt276, .b_controlloSostanziale, .c_recuperoCreditiInesistenti, .d_contenzioso, .e_rimborsi]

/-- @fonte tu_iva 130 3
If the option is disregarded, tax is recovered «nei limiti dell'effettivo
vantaggio fiscale conseguito». -/
def recuperoDisconoscimento (impostaRicalcolata vantaggioEffettivo : Euro) : Euro :=
  min impostaRicalcolata vantaggioEffettivo

/-! ## Art. 131 — Disposizioni speciali -/

/-- @fonte tu_iva 131 1
Special invoicing/settlement modalities set by decrees under artt. 81 c. 2, 91
and 139 apply to the group's operations subject to them. -/
def modalitaSpecialiAlGruppo (operazioneSoggettaDecreto : Bool) : Bool := operazioneSoggettaDecreto

/-- Kinds of member for sector rules. -/
inductive TipoMembro | banca | assicurazione | sgrFondi | altro
  deriving DecidableEq, Repr

/-- @fonte tu_iva 131 2
Operations attributable to member banks follow D.M. 75/2004. -/
def regolaBanche (t : TipoMembro) : Option String := if t == .banca then some "D.M. 12 febbraio 2004, n. 75" else none

/-- @fonte tu_iva 131 3
Operations attributable to insurance members follow D.M. 30 May 1989. -/
def regolaAssicurazioni (t : TipoMembro) : Option String :=
  if t == .assicurazione then some "D.M. 30 maggio 1989" else none

/-- @fonte tu_iva 131 4
Art. 8 c. 1 (2nd, 4th, 5th sentences) D.L. 351/2001 (real-estate funds) applies
also when the fund manager is in a group. -/
def regolaSgr (t : TipoMembro) : Option String :=
  if t == .sgrFondi then some "art. 8, c. 1, D.L. 351/2001" else none

/-- @fonte tu_iva 131 7
If a group member joins the cooperative-compliance regime (TU adempimenti
part II title I chap. II sect. VI), it extends to all members, also when the
group is formed by a subject already in it; meanwhile exclusion (art. 147 c. 7)
cannot be declared for reasons tied to the extension. -/
def adempimentoCollaborativoEsteso (unMembroAderente : Bool) : Bool := unMembroAderente

def esclusioneDichiarabile (causaConnessaEstensione inPerfezionamento : Bool) : Bool :=
  !(causaConnessaEstensione && inPerfezionamento)

/-! ## Art. 132 — IVA per cassa -/

/-- Facts of an operation under cash accounting. -/
structure OperazioneCassa where
  volumeAffari : Euro
  cessionarioSoggettoPassivo : Bool
  regimeSpeciale : Bool
  inversioneContabile : Bool
  opzione : Bool
  effettuazione : Data
  pagamento : Option Data
  /-- the customer became subject to insolvency proceedings before one year -/
  concorsualeCessionarioPrimaDiAnno : Bool := false

/-- @fonte tu_iva 132 1
For suppliers with volume d'affari ≤ 2 million euro supplying businesses or
professionals, tax becomes chargeable on payment; their deduction on purchases
arises on payment; the customer's deduction arises at the operation. Not for
special regimes or reverse charge. Tax is chargeable anyway one year after the
operation, unless the customer entered insolvency proceedings before that.
Returns the chargeability date (none = not yet). -/
def cassaApplicabile (o : OperazioneCassa) : Bool :=
  o.opzione && o.volumeAffari ≤ euro 2000000 && o.cessionarioSoggettoPassivo &&
  !o.regimeSpeciale && !o.inversioneContabile

def esigibilitaCassa (o : OperazioneCassa) : Option Data :=
  if !cassaApplicabile o then some o.effettuazione else
  let anno := o.effettuazione.addAnni 1
  match o.pagamento with
  | some p => if !o.concorsualeCessionarioPrimaDiAnno && decide (anno < p) then some anno else some p
  | none => if o.concorsualeCessionarioPrimaDiAnno then none else some anno

/-- Deduction for the customer arises at the operation regardless. -/
def detrazioneCessionarioCassa (o : OperazioneCassa) : Data := o.effettuazione

/-- @fonte tu_iva 132 1
«Per i medesimi soggetti l'esercizio del diritto alla detrazione dell'imposta
relativa agli acquisti … sorge al momento del pagamento dei relativi
corrispettivi»: for a supplier in the regime (`cassaApplicabile`), deduction on
a purchase arises when it pays for it (none = not yet paid); otherwise under
the ordinary rules (date given as input). -/
def detrazioneAcquistiCassa (o : OperazioneCassa) (detrazioneOrdinaria : Data)
    (pagamentoAcquisto : Option Data) : Option Data :=
  if cassaApplicabile o then pagamentoAcquisto else some detrazioneOrdinaria

/-- @fonte tu_iva 132 2
The regime applies only on the taxpayer's option (modalities by provvedimento). -/
def regimeCassaOpzionale (opzione : Bool) : Bool := opzione

/-- @fonte tu_iva 132 3
Invoices issued under the regime carry a specific annotation. -/
def annotazioneCassaRichiesta (o : OperazioneCassa) : Bool := cassaApplicabile o

/-! ## Art. 133 — Regime speciale per i produttori agricoli -/

/-- Kinds of farm producer, c. 2. -/
inductive ProduttoreAgricolo
  | a_art2135OPescaAllevamento
  | b_organismoIntervento
  | c_cooperativaAssociazioneEnte (prevalentementeDaiSoci : Bool)
  /-- c) last clause: bodies selling by law collectively for member producers -/
  | c_enteVenditaCollettiva
  deriving DecidableEq, Repr

/-- @fonte tu_iva 133 2
Farm producers: a) art. 2135 c.c. activities and freshwater fishing, fish,
mussel, oyster, shellfish farming, frog breeding; b) intervention bodies under
EU market regulations; c) cooperatives (art. 1 c. 2 D.Lgs. 228/2001),
recognised associations selling goods produced mainly by members, and bodies
selling collectively for members (the latter with no predominance test). -/
def eProduttoreAgricolo : ProduttoreAgricolo → Bool
  | .c_cooperativaAssociazioneEnte p => p
  | _ => true

/-- A sale under the special regime. -/
structure CessioneAgricola where
  imponibile : Euro
  /-- product listed in Table A part I -/
  tabellaA : Bool
  aliquotaPropria : Int          -- percent
  percentualeCompensazione : Int -- percent, set by decree
  /-- c. 3: bought through a non-taxed act from an ordinary-regime transferor -/
  acquistoNonImponibileDaOrdinario : Bool := false
  /-- passage to a c. 2 c) body applying the regime, or sale by c. 5 subjects -/
  versoCoopORegimeEsonero : Bool := false

/-- @fonte tu_iva 133 1
Deduction is lump-sum: taxable amount × compensation percentage (by decree);
tax at the product's rate, except passages to c. 2 c) bodies and c. 5
sales, taxed at the compensation percentage. Returns (tax, deduction). -/
def regimeSpecialeAgricolo (c : CessioneAgricola) : Euro × Euro :=
  let aliquota := if c.versoCoopORegimeEsonero then c.percentualeCompensazione else c.aliquotaPropria
  let imposta := pct c.imponibile aliquota 100
  let detrazione := if c.tabellaA && !c.acquistoNonImponibileDaOrdinario
    then pct c.imponibile c.percentualeCompensazione 100 else 0
  (imposta, detrazione)

/-- @fonte tu_iva 133 3
No lump-sum deduction for products acquired by a non-taxed act from a
transferor, donor or contributor in the ordinary regime (in
`regimeSpecialeAgricolo`). -/
def detrazioneForfettariaSpetta (c : CessioneAgricola) : Bool := c.tabellaA && !c.acquistoNonImponibileDaOrdinario

/-- @fonte tu_iva 133 4
Other taxable operations are recorded and shown separately; from their tax is
deducted only the tax on non-depreciable goods and services used exclusively
for them. -/
def impostaAltreOperazioni (impostaAltre detraibileSpecifico : Euro) : Euro := impostaAltre - detraibileSpecifico

/-- Facts for the exemption of c. 5. -/
structure FattiEsonero where
  volumeAffari : Euro
  /-- sales of Table A products in that volume -/
  cessioniTabellaA : Euro
  rinuncia : Bool

/-- @fonte tu_iva 133 5
Producers with volume ≤ 7,000 euro, at least two thirds from Table A sales,
are exempt from paying tax and from all formal duties (save numbering and
keeping invoices); business customers self-invoice at the compensation rates.
The regime ends from the year after the 7,000 limit is exceeded «a condizione
che non sia superato il limite di un terzo delle cessioni di altri beni»;
the producer may opt out. -/
def esoneroAgricolo (f : FattiEsonero) : Bool :=
  !f.rinuncia && f.volumeAffari ≤ euro 7000 && f.cessioniTabellaA * 3 ≥ f.volumeAffari * 2

def autofatturaCessionario (esoneroCedente cessionarioImpresa : Bool) : Bool := esoneroCedente && cessionarioImpresa

/-- @fonte tu_iva 133 5
Third sentence, read literally: «cessano comunque di avere applicazione a
partire dall'anno solare successivo a quello in cui e' stato superato il limite
di 7.000 euro a condizione che non sia superato il limite di un terzo delle
cessioni di altri beni». Returns the first year without the exemption, if the
clause triggers (`altriBeniOltreUnTerzo` = sales of other goods above one third
of the volume). -/
def cessazioneEsoneroLetterale (annoSuperamento : Option Int) (altriBeniOltreUnTerzo : Bool) : Option Int :=
  match annoSuperamento with
  | some a => if !altriBeniOltreUnTerzo then some (a + 1) else none
  | none => none

/-- @fonte tu_iva 133 6
Passages to c. 2 c) bodies for sale take place when the price is paid to the
producers; the body may invoice on their behalf, giving them a copy. -/
def momentoPassaggioCoop (pagamentoPrezzo : Data) : Data := pagamentoPrezzo

/-- @fonte tu_iva 133 7
Same for sea, lagoon and brackish-water fish passed by fishermen to their
cooperatives, consortia and associative bodies. -/
def applicaArt133c6 (agricoloOPescaMarittima versoOrganismoAssociativo : Bool) : Bool :=
  agricoloOPescaMarittima && versoOrganismoAssociativo

/-- @fonte tu_iva 133 8
For exports (art. 45 c. 1, 51, 52) and intra-EU supplies of these products,
deduction or refund of the amount at the compensation percentage applicable to
a domestic supply. -/
def detrazioneEsportazioneAgricola (imponibile : Euro) (percentualeCompensazione : Int) : Euro :=
  pct imponibile percentualeCompensazione 100

/-- @fonte tu_iva 133 9
Producers opting for the ordinary rules (D.P.R. 442/1997) are outside this
article, except c. 6 second sentence. -/
def regimeSpecialeApplicabile (opzioneOrdinario : Bool) : Bool := !opzioneOrdinario

/-! ## Art. 134 — Produttori agricoli -/

/-- @fonte tu_iva 134 1
Intra-EU purchases by exempt producers (art. 133 c. 5) follow artt. 98 c. 3
and 100 cc. 1–2 (monthly return and payment). -/
def acquistiUEProduttoriEsonerati (esonerato : Bool) : Bool := esonerato

/-- @fonte tu_iva 134 2
Art. 133 does not apply to the supplies of art. 16 c. 3. -/
def art133PerCessioniArt16c3 (cessioneArt16c3 : Bool) : Bool := !cessioneArt16c3

/-- @fonte tu_iva 134 3
Art. 39 c. 1 a) (intra-EU supply rules) applies also to special-regime
producers' sales of farm and fish products who did not opt for normal rules. -/
def applicaArt39c1aAgricoli (opzioneOrdinario : Bool) : Bool := !opzioneOrdinario

/-! ## Art. 135 — Attività agricole connesse -/

/-- @fonte tu_iva 135 1
For connected activities (art. 2135 c. 3 c.c.), tax is reduced by 50% as
lump-sum deduction. Returns tax due. -/
def impostaAttivitaConnesse (impostaOperazioni : Euro) : Euro := impostaOperazioni - pct impostaOperazioni 50 100

/-- @fonte tu_iva 135 2
The taxpayer may opt out (D.P.R. 442/1997), applying normal rules. -/
def impostaConnesseConOpzione (opzioneNormale : Bool) (impostaOperazioni detraibileEffettivo : Euro) : Euro :=
  if opzioneNormale then impostaOperazioni - detraibileEffettivo else impostaAttivitaConnesse impostaOperazioni

/-!
@nonnormativo tu_iva 130 4 delegation to a provvedimento of the Agenzia on specific control duties
@nonnormativo tu_iva 131 5 delegation to a provvedimento approving the declaration form and transmission specs
@nonnormativo tu_iva 131 6 delegation to a ministerial implementing decree
@nonnormativo tu_iva 132 4 delegation to a ministerial implementing decree
@nonnormativo tu_iva 133 10 delegation to a ministerial implementing regulation (art. 17 c. 3 L. 400/1988)
-/

theorem es129 : dataUscita .b_riconosciutoVeniMenoEconomicoOrganizzativo ⟨2026, 5, 3⟩ = ⟨2027, 1, 1⟩ := by decide
theorem es133 : esoneroAgricolo ⟨euro 6000, euro 4000, false⟩ = true := by decide
theorem es135 : impostaAttivitaConnesse 1000 = 500 := by decide

end LeanLeggi.Codice.Iva.ParteB
