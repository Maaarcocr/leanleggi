import LeanLeggi.Codice.Adempimenti.Art001_018
import LeanLeggi.Codice.Adempimenti.Art032_048
import LeanLeggi.Codice.Adempimenti.Art049_060
import LeanLeggi.Codice.Adempimenti.Art061_077
import LeanLeggi.Codice.Adempimenti.Art091_108
import LeanLeggi.Codice.Adempimenti.Art109_119
import LeanLeggi.Codice.Adempimenti.Art160_172
import LeanLeggi.Codice.Adempimenti.Art173_180
/-!
# TU adempimenti: links inside artt. 1–180

Many declarations of artt. 1–180 take the result of another article of the
same act as a Boolean input (`datiArt1Riferiti`, `tenutoIndicazioneArt6`,
`esoneroArt60`, …). Here each such input is computed from the encoding of
the article it names, over the facts that article needs. The original
declarations are untouched; every wired variant ends in `C` and comes with
a theorem that it is the original applied to the target's result.

Links that need artt. 181–368 (art. 293 terms, art. 344 remissione in bonis)
are in `CollegamentiB`; links to other acts are in
`LeanLeggi/Codice/Collegamenti/Adempimenti*.lean`.
-/
namespace LeanLeggi.Codice.Adempimenti.CollegamentiA
open LeanLeggi.Codice LeanLeggi.Codice.Adempimenti

/-! ## Art. 2 ← art. 1: registration in the anagrafe -/

/-- @fonte tu_adempimenti 2 1
@collega tu_adempimenti 1 1
A subject is registered when «i dati e le notizie di cui all'articolo 1» refer
to it: a datum concerns it and the anagrafe collects that datum under art. 1
c. 1 (returns, reports, assessments, or other fiscally relevant data). Each
pair is (source, fiscal relevance) of a datum referring to the subject. -/
def iscrittoAnagrafeC (tipo : SoggettoAnagrafe) (datiRiferiti : List (FonteDato × Bool))
    (richiestaCodice : Bool) : Bool :=
  iscrittoAnagrafe tipo (datiRiferiti.any fun (f, r) => raccoltoInAnagrafe f r) richiestaCodice

theorem iscrittoAnagrafeC_eq (t : SoggettoAnagrafe) (l : List (FonteDato × Bool)) (r : Bool) :
    iscrittoAnagrafeC t l r = iscrittoAnagrafe t (l.any fun (f, x) => raccoltoInAnagrafe f x) r := rfl

/-- A datum of no fiscal relevance from the residual class does not register
anyone; one from a return does. -/
example : iscrittoAnagrafeC .personaFisica [(.altroRilevanteFiscalmente, false)] false = false := by decide
example : iscrittoAnagrafeC .personaGiuridica [(.dichiarazione, false)] false = true := by decide

/-! ## Art. 3 ← art. 6: duty to apply for the code -/

/-- @fonte tu_adempimenti 3 1
@collega tu_adempimenti 6 1
Whoever must state the own code «negli atti di cui all'articolo 6» applies for
it: the duty is computed from the acts the person makes, through the a)–n)
rules of art. 6 c. 1 (`obbligoCodice`). -/
def obbligoRichiestaCodiceC (atti : List AttoArt6) (haGiaCodice : Bool) : Bool :=
  obbligoRichiestaCodice (atti.any obbligoCodice) haGiaCodice

theorem obbligoRichiestaCodiceC_eq (atti : List AttoArt6) (h : Bool) :
    obbligoRichiestaCodiceC atti h = obbligoRichiestaCodice (atti.any obbligoCodice) h := rfl

/-- Filing a tax appeal (art. 6 c. 1 m)) triggers the duty; a contract
excluded under l) does not. -/
example : obbligoRichiestaCodiceC [.ricorsoTributario] false = true := by decide
example : obbligoRichiestaCodiceC [.contratto true] false = false := by decide

/-! ## Artt. 6 c. 2, 9 c. 3, 13 c. 1 ← art. 4 c. 1: the identification data -/

/-- @fonte tu_adempimenti 4 1
The «elementi indicati nell'articolo 4, comma 1» of a person: a) for natural
persons, b) for the others. -/
def elementiArt4 (d : DomandaCodice) : Bool :=
  if d.personaFisica then domandaCompletaPF d else domandaCompletaAltri d

/-- @fonte tu_adempimenti 9 3
@collega tu_adempimenti 4 1
Municipal reports state the code or, when unknown, the art. 4 c. 1 data of
the person reported. -/
def segnalazioneRegolareC (codiceNoto indicaCodice : Bool) (dati : DomandaCodice) : Bool :=
  segnalazioneRegolare codiceNoto indicaCodice (elementiArt4 dati)

theorem segnalazioneRegolareC_eq (c i : Bool) (d : DomandaCodice) :
    segnalazioneRegolareC c i d = segnalazioneRegolare c i (elementiArt4 d) := rfl

/-- @fonte tu_adempimenti 13 1
@collega tu_adempimenti 4 1
e) and g) applications are receivable only with the code and the art. 4 c. 1
data of the persons concerned. -/
def domandaRicevibileC (codice : Bool) (dati : DomandaCodice) : Bool :=
  domandaRicevibile codice (elementiArt4 dati)

theorem domandaRicevibileC_eq (c : Bool) (d : DomandaCodice) :
    domandaRicevibileC c d = domandaRicevibile c (elementiArt4 d) := rfl

/-- @fonte tu_adempimenti 6 2
@collega tu_adempimenti 4 1
Outcome of art. 6 c. 2 with the art. 4 data computed. For a non-resident
the domicile element of art. 4 stands for «il domicilio o sede legale
all'estero», which replaces the domicilio fiscale. -/
def esitoCodiceTerziC (codiceNoto nonResidente : Bool) (dati : DomandaCodice) : EsitoCodiceTerzi :=
  esitoCodiceTerzi codiceNoto nonResidente (elementiArt4 dati)

theorem esitoCodiceTerziC_eq (c n : Bool) (d : DomandaCodice) :
    esitoCodiceTerziC c n d = esitoCodiceTerzi c n (elementiArt4 d) := rfl

/-- A company application lacking the denomination is not receivable under
art. 13 c. 1, even with the code. -/
example : domandaRicevibileC true
    { sottoscrittaDaRichiedenteORappresentante := true, personaFisica := false,
      domicilioFiscale := true, viaNumeroCAP := true, denominazione := false } = false := by decide

/-! ## Art. 7 c. 11 ← art. 178 -/

/-- @fonte tu_adempimenti 7 11
@collega tu_adempimenti 178 1
The exemption limb «tenuti … a fornire le notizie previste … dall'articolo
178»: «tenuti» is a status, so the entity is exempt when it is one of the
bodies art. 178 binds (inspecting or supervisory bodies, courts, judicial
police with the authorisation), whether or not it has learnt of a violation
at the moment (`conosciutoPerFunzioni` is kept for the signature and no
longer decides). The art. 68 TU IVA limb stays an input
(`tenutoDichiarazioneOArt68`).

Fixed (review): the wired variant exempted such a body only when it had
actually learnt of a violation in office, so the same body would owe the
communication of its extinction in one year and not in the next. -/
def obbligoComunicazioneEstinzioneC (personaFisica tenutoDichiarazioneOArt68 : Bool)
    (organo : OrganoArt178) (_conosciutoPerFunzioni : Bool) : Bool :=
  obbligoComunicazioneEstinzione personaFisica
    (tenutoDichiarazioneOArt68 || (obbligoComunicazioneViolazione organo true).isSome)

theorem obbligoComunicazioneEstinzioneC_eq (p t : Bool) (o : OrganoArt178) (k : Bool) :
    obbligoComunicazioneEstinzioneC p t o k =
      obbligoComunicazioneEstinzione p (t || (obbligoComunicazioneViolazione o true).isSome) := rfl

/-- Art. 7 c. 11 exempts the legal representatives of entities «tenuti … a
fornire le notizie previste … dall'articolo 178», but art. 178 binds only
«i soggetti pubblici incaricati istituzionalmente di svolgere attivita'
ispettive o di vigilanza nonche' gli organi giurisdizionali … e … gli organi
di polizia giudiziaria». For every private entity (`.altro`) the art. 178 limb
is empty: the exemption reduces to the art. 68 TU IVA limb. -/
theorem art7c11_limite178_vuoto_per_privati (t k : Bool) :
    obbligoComunicazioneEstinzioneC false t .altro k = obbligoComunicazioneEstinzione false t := by
  cases t <;> cases k <;> rfl

/-! ## Art. 18 ← art. 11 c. 4 -/

/-- @fonte tu_adempimenti 18 1
@collega tu_adempimenti 11 4
Cross-border crypto transfers to be transmitted, with the art. 11 c. 4
exemption computed (options of TU redditi artt. 306/307, or inbound capital
income already taxed by the resident intermediary). -/
def trasferimentoDaTrasmettereC (versoODallEstero criptoAttivita : Bool) (importo : Euro)
    (o : OrdinanteArt18) (opzione306o307 dallEstero redditoCapitale assoggettatoRitenuta : Bool) : Bool :=
  trasferimentoDaTrasmettere versoODallEstero criptoAttivita importo o
    (esoneroRilevazioneArt18 opzione306o307 dallEstero redditoCapitale assoggettatoRitenuta)

theorem trasferimentoDaTrasmettereC_eq (v c : Bool) (i : Euro) (o : OrdinanteArt18) (a b r s : Bool) :
    trasferimentoDaTrasmettereC v c i o a b r s =
      trasferimentoDaTrasmettere v c i o (esoneroRilevazioneArt18 a b r s) := rfl

example : trasferimentoDaTrasmettereC true true 600000 .personaFisica false true true true = false := by decide
example : trasferimentoDaTrasmettereC true true 600000 .personaFisica false false true true = true := by decide

/-! ## Art. 160 c. 1 a) ← art. 18 c. 1 -/

/-- @fonte tu_adempimenti 160 1 a
@collega tu_adempimenti 18 1
«entro i limiti di carattere oggettivo stabiliti dall'articolo 18, comma 1»:
the objective limits of art. 18 c. 1 are the object (transfers «effettuate in
cripto-attivita'») and the amount («pari o superiore a 5.000 euro»); the
subjective limit (the kind of ordering party) is not objective and is left out. -/
def entroLimitiOggettiviArt18 (criptoAttivita : Bool) (importo : Euro) : Bool :=
  criptoAttivita && decide (importo ≥ sogliaArt18)

def operazioneRichiedibile160aC (criptoAttivita : Bool) (importo : Euro) (versoODallEstero : Bool) : Bool :=
  operazioneRichiedibile160a (entroLimitiOggettiviArt18 criptoAttivita importo) versoODallEstero

theorem operazioneRichiedibile160aC_eq (c : Bool) (i : Euro) (v : Bool) :
    operazioneRichiedibile160aC c i v = operazioneRichiedibile160a (entroLimitiOggettiviArt18 c i) v := rfl

/-- Since art. 18 c. 1 now covers only transfers «effettuate in
cripto-attivita'», the special units of art. 160 can no longer ask banks,
under lett. a), for evidence of any ordinary (non-crypto) foreign transfer,
whatever its amount: the anti-capital-flight request power of art. 160 c. 1
(«prevenzione e la repressione dei fenomeni di illecito trasferimento e
detenzione di attivita' … all'estero») is confined, by the renvoi, to crypto. -/
theorem art160a_solo_cripto (importo : Euro) (v : Bool) : operazioneRichiedibile160aC false importo v = false := by
  simp [operazioneRichiedibile160aC, operazioneRichiedibile160a, entroLimitiOggettiviArt18]

/-! ## Art. 58 ← art. 60 -/

/-- @fonte tu_adempimenti 58 1
@fonte tu_adempimenti 58 2
@collega tu_adempimenti 60 1
Foreign assets to be shown in the return, with the art. 60 exemptions
computed from their letters a) and b). -/
def dichiarareAttivitaC (a : AttivitaEstera)
    (lavoroEsteroPerStatoOOrgInt residenzaDaAccordi inPeriodoLavoroEstero frontaliere
      attivitaNelPaeseDiLavoro : Bool) : Bool :=
  dichiarareAttivita a
    (esoneroArt60 (esonero60a lavoroEsteroPerStatoOOrgInt residenzaDaAccordi inPeriodoLavoroEstero)
      (esonero60b frontaliere attivitaNelPaeseDiLavoro))

theorem dichiarareAttivitaC_eq (a : AttivitaEstera) (p q r s t : Bool) :
    dichiarareAttivitaC a p q r s t =
      dichiarareAttivita a (esoneroArt60 (esonero60a p q r) (esonero60b s t)) := rfl

private def contoEstero : AttivitaEstera :=
  { soggettoQualificato := true, possessoreOTitolareEffettivo := true, suscettibileReddito := true,
    gestitaDaIntermediarioConRitenuta := false, contoDeposito := true, valoreMassimoConti := 2000000,
    immobileSenzaVariazioni := false }

/-- A 20,000-euro foreign account: declared, unless held by a frontier worker
in the country of work. -/
example : dichiarareAttivitaC contoEstero false false false false false = true := by decide
example : dichiarareAttivitaC contoEstero false false false true true = false := by decide

/-! ## Art. 69 c. 5 ← art. 66 c. 5 -/

/-- @fonte tu_adempimenti 69 5
@collega tu_adempimenti 66 5
Art. 69 applies to returns filed «con le modalita' previste dall'articolo 66,
comma 5»: the analytical data were accessible under art. 66 c. 5 (from 2024,
directly; «negli anni successivi» also through the delegates of art. 66 c. 4,
`tramiteDelegato`) and the return was filed through that path.

Deepened (review): the delegate route of art. 66 c. 5, second and third
periods, was missing. -/
def art69SiApplicaC (precompilata : Bool) (anno : Nat) (accessoDiretto presentataDaDatiAnalitici : Bool)
    (tramiteDelegato : Bool := false) : Bool :=
  art69SiApplica precompilata
    ((accessoDatiAnalitici anno accessoDiretto || (tramiteDelegato && anno > 2024)) && presentataDaDatiAnalitici)

theorem art69SiApplicaC_eq (p : Bool) (n : Nat) (d q t : Bool) :
    art69SiApplicaC p n d q t =
      art69SiApplica p ((accessoDatiAnalitici n d || (t && n > 2024)) && q) := rfl

example : art69SiApplicaC false 2025 false true (tramiteDelegato := true) = true := by decide
example : art69SiApplicaC false 2024 false true (tramiteDelegato := true) = false := by decide

example : art69SiApplicaC false 2023 true true = false := by decide
example : art69SiApplicaC false 2025 true true = true := by decide

/-! ## Art. 92 c. 8 ← art. 92 c. 7 -/

/-- @fonte tu_adempimenti 92 8
@collega tu_adempimenti 92 7
The conventional adhesion date (31 October 2024) applies to adhesions made
under c. 7 (late adhesion by amending return by 12 December 2024). -/
def dataAdesioneConvenzionaleC (dichiarazioneEntro31Ott : Bool) (integrativa : Data)
    (minoreImponibile : Bool) (effettiva : Data) : Data :=
  dataAdesioneConvenzionale (adesioneTardiva2024 dichiarazioneEntro31Ott integrativa minoreImponibile) effettiva

theorem dataAdesioneConvenzionaleC_eq (a : Bool) (i : Data) (m : Bool) (e : Data) :
    dataAdesioneConvenzionaleC a i m e = dataAdesioneConvenzionale (adesioneTardiva2024 a i m) e := rfl

example : dataAdesioneConvenzionaleC true ⟨2024, 12, 10⟩ false ⟨2024, 12, 10⟩ = ⟨2024, 10, 31⟩ := by decide
example : dataAdesioneConvenzionaleC true ⟨2024, 12, 13⟩ false ⟨2024, 12, 13⟩ = ⟨2024, 12, 13⟩ := by decide

/-! ## Art. 110 ← art. 111 -/

/-- @fonte tu_adempimenti 110 1
@collega tu_adempimenti 111 1
The deferral of art. 110 for those admitted directly (ISA activity within the
decree's revenue limit) or through the extension of art. 111. -/
def versamentoProrogato2024C (attivitaIsa : Bool) (ricavi limiteDecreto : Euro)
    (isaOCausaEsclusione regimeArt27 forfetario partecipante : Bool) (importo : Euro) (versamento : Data) :
    Option Euro :=
  versamentoProrogato2024
    (ammessoArt110 attivitaIsa ricavi limiteDecreto ||
      ammessoArt111 isaOCausaEsclusione regimeArt27 forfetario partecipante) importo versamento

theorem versamentoProrogato2024C_eq (a : Bool) (r l : Euro) (b c d e : Bool) (i : Euro) (v : Data) :
    versamentoProrogato2024C a r l b c d e i v =
      versamentoProrogato2024 (ammessoArt110 a r l || ammessoArt111 b c d e) i v := rfl

/-- A forfetario (art. 111) paying on 30 August 2024 owes 0.40 % more. -/
example : versamentoProrogato2024C false 0 0 false false true false 100000 ⟨2024, 8, 30⟩ = some 100400 := by
  decide

/-! ## Art. 54 c. 1 ← artt. 23 c. 1, 44 -/

/-- @fonte tu_adempimenti 54 1
@fonte tu_adempimenti 54 2
@collega tu_adempimenti 23 1
@collega tu_adempimenti 44 1 a
Sole traders draw up the balance sheet unless «ammessi a regimi contabili
semplificati» (within the art. 23 c. 1 revenue limits) they «non hanno optato
per il regime di contabilita' ordinaria» (art. 44). -/
def obbligoBilancioImprenditoreC (ricavi : Euro) (t : TipoAttivita) (optatoOrdinaria : Bool) : Bool :=
  obbligoBilancioImprenditore
    (esclusoArt54c1 (esoneroOrdinaria .imprenditoreIndividuale ricavi t) optatoOrdinaria)

theorem obbligoBilancioImprenditoreC_eq (r : Euro) (t : TipoAttivita) (o : Bool) :
    obbligoBilancioImprenditoreC r t o =
      obbligoBilancioImprenditore (esclusoArt54c1 (esoneroOrdinaria .imprenditoreIndividuale r t) o) := rfl

example : obbligoBilancioImprenditoreC 40000000 .servizi false = false ∧
    obbligoBilancioImprenditoreC 40000000 .servizi true = true ∧
    obbligoBilancioImprenditoreC 60000000 .servizi false = true := by decide

/-! ## Artt. 93 c. 2-bis, 94 c. 1-bis, 97 c. 1 ← artt. 93, 94 -/

/-- Requirements of art. 93 cc. 1–2. -/
def requisiti93 (applicaIsa : Bool) (debitoDefinitivoResiduo debitoSospesoORateizzato : Euro) : Bool :=
  accessoSoggettiIsa applicaIsa && requisitoDebiti debitoDefinitivoResiduo debitoSospesoORateizzato

/-- @fonte tu_adempimenti 97 1
@collega tu_adempimenti 93 1
@collega tu_adempimenti 93 2
@collega tu_adempimenti 94 1
A new proposal after the biennium if the art. 93 requirements persist and no
art. 94 exclusion applies: both computed. -/
def nuovaPropostaDovutaC (applicaIsa : Bool) (debito sospeso : Euro) (f : FattiEsclusioneCpb) (b : Biennio)
    (opzione : Data) : Bool :=
  nuovaPropostaDovuta (requisiti93 applicaIsa debito sospeso) (esclusoCpb f b opzione)

theorem nuovaPropostaDovutaC_eq (a : Bool) (d s : Euro) (f : FattiEsclusioneCpb) (b : Biennio) (o : Data) :
    nuovaPropostaDovutaC a d s f b o = nuovaPropostaDovuta (requisiti93 a d s) (esclusoCpb f b o) := rfl

/-- @fonte tu_adempimenti 93 2-bis
@collega tu_adempimenti 93 1
@collega tu_adempimenti 93 2
Adhesion without «i requisiti di cui ai commi 1 e 2» is void from 2026-2027. -/
def adesioneEfficace93C (b : Biennio) (applicaIsa : Bool) (debito sospeso : Euro) : Bool :=
  adesioneEfficace93 b (requisiti93 applicaIsa debito sospeso)

theorem adesioneEfficace93C_eq (b : Biennio) (a : Bool) (d s : Euro) :
    adesioneEfficace93C b a d s = adesioneEfficace93 b (requisiti93 a d s) := rfl

/-- @fonte tu_adempimenti 94 1-bis
@collega tu_adempimenti 94 1
Adhesion despite «una delle cause di esclusione» of c. 1 is void from
2026-2027. -/
def adesioneEfficace94C (b : Biennio) (f : FattiEsclusioneCpb) (opzione : Data) : Bool :=
  adesioneEfficace94 b (esclusoCpb f b opzione)

theorem adesioneEfficace94C_eq (b : Biennio) (f : FattiEsclusioneCpb) (o : Data) :
    adesioneEfficace94C b f o = adesioneEfficace94 b (esclusoCpb f b o) := rfl

/-- 6,000 euro of residual final debts: no access from 2026 (5,000-euro
threshold of art. 93 c. 2). -/
example : adesioneEfficace93C 2026 true 600000 0 = false ∧ adesioneEfficace93C 2026 true 400000 0 = true := by
  decide

end LeanLeggi.Codice.Adempimenti.CollegamentiA
