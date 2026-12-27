import SoloAtlas
namespace Cert26
def bits (m : Nat) := (List.range 64).filter (fun i => m.testBit i)
def adj (i : Nat) : List Nat :=
  [i ^^^ 1, i ^^^ 2, i ^^^ 4, i ^^^ 8, i ^^^ 16, i ^^^ 32]
def deg (m i : Nat) : Nat := ((adj i).filter m.testBit).length
def sep (m t : Nat) : Bool := (bits m).all fun i =>
  (adj i).all fun j => !m.testBit j || t.testBit i == t.testBit j
def tip (n t : Nat) := (List.range n).map fun i => (t >>> (6*i)) % 64
def bad (l h n p t : Nat) : Bool :=
  let xs := tip n t
  decide xs.Nodup && xs.all fun i => l.testBit i && deg h i ≤ p
def saved (m : Nat) := m = 14499974248376049297
instance (m : Nat) : Decidable (saved m) := by unfold saved; infer_instance
def separated (m a : Nat) := sep m a &&
    ((bits m).any a.testBit && ((bits m).filter a.testBit).length < 27)
def doneAt (l h k t : Nat) : Bool :=
  if k = 97 then bad l h 3 1 t
  else l == h && (if k = 96 then decide (saved l) else separated l (t % 18446744073709551616))

def run : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _ => 0
  | fuel+1, single, lo, hi, code =>
    let k := code % 128
    let t := code >>> 7
    if k < 32 then
      if single.testBit k then
        let r := run fuel single (lo ||| (1 <<< k)) (hi &&& (18446744073709551615 ^^^ (1 <<< (k+32)))) t
        if r = 0 then 0 else
        run fuel single (lo ||| (1 <<< (k+32))) (hi &&& (18446744073709551615 ^^^ (1 <<< k))) (r-1)
      else 0
    else if k < 96 then
      let i := k - 32
      if lo.testBit i && (2 < deg lo i || deg hi i == 0) then t+1 else 0
    else if doneAt lo hi k t then
      (t >>> (if k = 97 then 18 else if k = 96 then 0 else 64)) + 1
    else 0

def result (d h i code : Nat) : Bool :=
  let single := 4294967295 ^^^ (d ||| h)
  let u := 4294967295 ^^^ h
  single.testBit i && (run 28 single ((d ||| (d <<< 32)) ||| (1 <<< i))
    ((u ||| (u <<< 32)) &&& (18446744073709551615 ^^^ (1 <<< (i+32)))) code == 1)
end Cert26
namespace Cert26
def Fits (v : Nat → Bool) (l h : Nat) :=
  (∀ i, l.testBit i → v i) ∧ ∀ i, v i → h.testBit i

def oriented (v : Nat → Bool) (S : Nat) :=
  ∀ i, i < 32 → S.testBit i →
    (v i = true ∧ v (i+32) = false) ∨ (v (i+32) = true ∧ v i = false)

theorem up {v : Nat → Bool} {l h : Nat} (e : Fits v l h)
    (bd : ∀ i, v i → i < 64) (a b : Nat) (ha : v a) (hb : v b = false) :
    Fits v (l ||| (1 <<< a)) (h &&& (18446744073709551615 ^^^ (1 <<< b))) := by
  constructor
  · intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq, Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with h' | h'
    · exact e.1 i h'
    · exact (of_decide_eq_true h' : a = i) ▸ ha
  · intro i hi
    have ne : b ≠ i := by rintro rfl; simp [hb] at hi
    change (h &&& ((2^64-1) ^^^ (1 <<< b))).testBit i = true
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,bd i hi,e.2 i hi]

theorem mon (l : List Nat) (a b : Nat → Bool) (h : ∀ i, a i → b i) :
    (l.filter a).length ≤ (l.filter b).length := by
  induction l with
  | nil => simp
  | cons i t ih =>
    have := h i
    simp only [List.filter_cons]
    split <;> split <;> (try simp only [List.length_cons]) <;> first | omega | simp_all

set_option maxHeartbeats 1500000 in
theorem sound (v : Nat → Bool) (S : Nat)
    (bd : ∀ i, v i → i < 64) (one : oriented v S)
    (degree : ∀ i, v i → 1 ≤ ((adj i).filter v).length ∧ ((adj i).filter v).length ≤ 2)
    (reject : ∀ m r k t, Fits v m r → doneAt m r k t → False)
    (fuel l h code : Nat) (e : Fits v l h) : run fuel S l h code = 0 := by
  induction fuel generalizing l h code with
  | zero => rfl
  | succ fuel ih =>
    rw [run]
    dsimp only
    split
    next less =>
      split
      next hit =>
        rcases one _ less hit with ⟨a,b⟩|⟨a,b⟩
        · rw [ih _ _ _ (up e bd _ _ a b), if_pos rfl]
        · split
          · rfl
          · exact ih _ _ _ (up e bd _ _ a b)
      next => rfl
    next =>
      split
      · split
        next bad =>
          obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp bad
          have d := degree _ (e.1 _ yes)
          have small := Nat.le_trans (mon _ _ _ e.1) d.2
          have large := Nat.le_trans d.1 (mon _ _ _ e.2)
          simp only [Bool.or_eq_true,beq_iff_eq,deg] at no
          rcases no with lt|zero
          · have := of_decide_eq_true lt; omega
          · omega
        next => rfl
      · split
        next ok => exact False.elim (reject _ _ _ _ e ok)
        next => rfl
end Cert26
namespace Cert26.I
def saved (m : Nat) := m ∈ ([4423248158396281349, 12198685975206201989, 11846327408063505089, 10978284968369015489, 3858567573670108165, 14023208706420935875, 3899770457777252965, 11326696847106272305, 15178848289519428617, 13026129867160805897, 4369987566034396697, 11834551733022044297, 4875676603046564297, 4891658004552045257, 13046015909349701897, 4346155651507309145, 14096348580660290953, 11943594973929587593, 13551690582902352137, 13026129866087064137, 3873142244670588329, 6025900112008848329, 14499974248376049297, 10634140637880529345, 1410838969769931201, 3373588138959741257, 15139593525410163017, 15072036438102078601, 15169025733155152201, 3276475698604353161, 3274232694883690121, 15072036438102075017, 970773426879014537, 1067465922512068937, 1067747328769270121, 15169010339992330601, 15169010339991808361, 1414812365078430601, 4333967426616598889, 11902100572394829929, 8938133803418096150, 8938133801274757654, 8938133801270612630, 2568407033549825302, 16220107777690212502, 7795978476523295766, 7845604931684451478, 11030025318468505630, 7845604933831394710, 3550641119801991817, 3274232694615466649, 12125494810197910169, 3550641118728251017, 12125494809124169369, 11265230729113586761, 4170698575302263713, 4957123991471177827, 10648396295220316897, 4882269927063859267, 7220643589766978582, 3790523003945963542, 3790523003950076182, 2856637409949000982, 14436892332574167190, 14638194220072609174, 2568688508773999894, 14436892332507123862, 4369785311745680662, 7220643589762784406, 5952846759750480918, 16292130187655944342, 16148050183920720022, 5808732671186252822, 16439855072102958742, 407181689641059862, 16169639094460728982, 9486219184137970006, 14071102406283305558, 16503760062687647894, 2784582014949599318, 3218141164771643798, 2496633113775055190, 8937993063782273686, 4082805904947712406, 425213074611447497, 15719257773089350217] : List Nat)
instance (m : Nat) : Decidable (saved m) := by unfold saved; infer_instance
def separated (m a : Nat) := sep m a &&
    (1 < ((bits m).filter a.testBit).length && ((bits m).filter a.testBit).length < 26)
def doneAt (l h k t : Nat) : Bool :=
  if k = 97 then bad l h 4 1 t
  else if k = 98 then bad l h 2 0 t
  else l == h && (if k = 96 then decide (saved l) else separated l (t % 18446744073709551616))

def run : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _ => 0
  | fuel+1, single, lo, hi, code =>
    let k := code % 128
    let t := code >>> 7
    if k < 32 then
      if single.testBit k then
        let r := run fuel single (lo ||| (1 <<< k)) (hi &&& (18446744073709551615 ^^^ (1 <<< (k+32)))) t
        if r = 0 then 0 else
        run fuel single (lo ||| (1 <<< (k+32))) (hi &&& (18446744073709551615 ^^^ (1 <<< k))) (r-1)
      else 0
    else if k < 96 then
      let i := k - 32
      if lo.testBit i && 2 < deg lo i then t+1 else 0
    else if doneAt lo hi k t then
      (t >>> (if k = 97 then 24 else if k = 98 then 12 else if k = 96 then 0 else 64)) + 1
    else 0

def result (d h i code : Nat) : Bool :=
  let single := 4294967295 ^^^ (d ||| h)
  let u := 4294967295 ^^^ h
  single.testBit i && (run 28 single ((d ||| (d <<< 32)) ||| (1 <<< i))
    ((u ||| (u <<< 32)) &&& (18446744073709551615 ^^^ (1 <<< (i+32)))) code == 1)
end Cert26.I
namespace Cert26.I
theorem sound (v : Nat → Bool) (S : Nat)
    (bd : ∀ i, v i → i < 64) (one : oriented v S)
    (degree : ∀ i, v i → ((adj i).filter v).length ≤ 2)
    (reject : ∀ m r k t, Fits v m r → doneAt m r k t → False)
    (fuel l h code : Nat) (e : Fits v l h) : run fuel S l h code = 0 := by
  induction fuel generalizing l h code with
  | zero => rfl
  | succ fuel ih =>
    rw [run]
    dsimp only
    split
    next less =>
      split
      next hit =>
        rcases one _ less hit with ⟨a,b⟩|⟨a,b⟩
        · rw [ih _ _ _ (up e bd _ _ a b), if_pos rfl]
        · split
          · rfl
          · exact ih _ _ _ (up e bd _ _ a b)
      next => rfl
    next =>
      split
      · split
        next bad =>
          obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp bad
          have d := degree _ (e.1 _ yes)
          have small := Nat.le_trans (mon _ _ _ e.1) d
          exact False.elim <| Nat.not_lt_of_ge small (of_decide_eq_true no)
        next => rfl
      · split
        next ok => exact False.elim (reject _ _ _ _ e ok)
        next => rfl
end Cert26.I
namespace Cert26.I
open Q6TwoAxis.Pair26
structure Graph (u : Nat) (w : Fin 27 → Nat) (v : Nat → Bool) : Prop where
  hu : u = 25
  inj : Function.Injective w
  bound : ∀ i, w i < 64
  occurs : ∀ x, v x = true ↔ ∃ i, w i = x
  link : ∀ i j, w j ∈ adj (w i) ↔ seq u i j

variable {u : Nat} {w : Fin 27 → Nat} {v : Nat → Bool}
theorem Graph.inside (g : Graph u w v) (i : Fin 27) : v (w i) :=
  (g.occurs _).mpr ⟨i,rfl⟩
theorem Graph.bd (g : Graph u w v) (x : Nat) (hx : v x) : x < 64 := by
  obtain ⟨i,rfl⟩ := (g.occurs _).mp hx
  exact g.bound i

theorem Graph.nearby (g : Graph u w v) (i j : Fin 27) :
    w j ∈ (adj (w i)).filter v ↔ seq u i j := by
  simp only [List.mem_filter,g.link,g.inside,and_true]

theorem Graph.degree (g : Graph u w v) (x : Nat) (hx : v x) :
    ((adj x).filter v).length ≤ 2 := by
  obtain ⟨i,rfl⟩ := (g.occurs _).mp hx
  have hu := g.hu
  · let f := fun n : Nat => w ⟨n%27,by omega⟩
    have nd : ∀ i : Fin 64, (adj i.val).Nodup := by decide +kernel
    have sub : (adj (w i)).filter v ⊆ [f (i.val-1), f (i.val+1)] := by
      intro y hy
      obtain ⟨e,hy⟩ := List.mem_filter.mp hy
      obtain ⟨k,rfl⟩ := (g.occurs _).mp hy
      have s := (g.link i k).mp e
      unfold seq at s
      simp only [List.mem_cons,List.not_mem_nil,or_false,f,g.inj.eq_iff,Fin.ext_iff]
      omega
    exact ((nd ⟨w i,g.bound i⟩).filter v).length_le_of_subset sub

theorem Graph.tipBound (g : Graph u w v) (x : Nat) (hx : v x)
    (one : ((adj x).filter v).length ≤ 1) :
    x ∈ [w 0,w 25,w 26] := by
  obtain ⟨i,rfl⟩ := (g.occurs _).mp hx
  simp only [List.mem_cons,List.not_mem_nil,or_false,g.inj.eq_iff,Fin.ext_iff]
  by_contra bad
  have hu := g.hu
  have h0 : (0:Fin 27).val = 0 := rfl
  have h26 : (26:Fin 27).val = 26 := rfl
  have h25 : (25:Fin 27).val = 25 := rfl
  let a : Fin 27 := ⟨i.val-1,by omega⟩
  let b : Fin 27 := ⟨i.val+1,by omega⟩
  have ne : w a ≠ w b := g.inj.ne (by simp [a,b,Fin.ext_iff])
  have sub : [w a,w b] ⊆ (adj (w i)).filter v := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact (g.nearby _ _).mpr (.inr (by dsimp [a]; omega))
    · exact (g.nearby _ _).mpr (.inl ⟨rfl,by omega⟩)
  have le := (show [w a,w b].Nodup by simp [ne]).length_le_of_subset sub
  simp at le; omega

def root (u : Nat) (i : Fin 27) : Fin 27 :=
  if i.val ≤ u then 0 else ⟨(u+1)%27,by omega⟩

theorem Graph.fixed (g : Graph u w v) (m : Nat) (fit : Fits v m m)
    (t : Nat) (div : sep m t) (i : Fin 27) :
    t.testBit (w i) = t.testBit (w (root u i)) := by
  have hu := g.hu
  induction i using Fin.induction with
  | zero => simp [root]
  | succ i ih =>
    by_cases e : i.val=u
    · have eq : root u i.succ = i.succ := by
        simp only [root,Fin.val_succ]
        split
        · omega
        · apply Fin.ext; simp only [Fin.val_succ]; omega
      rw [eq]
    have step := (g.link i.castSucc i.succ).mpr (.inl ⟨rfl,e⟩)
    have a := List.all_eq_true.mp (List.all_eq_true.mp div (w i.castSucc)
      (List.mem_filter.mpr ⟨List.mem_range.mpr (g.bound _),fit.2 _ (g.inside _)⟩)) _ step
    have h := fit.2 _ (g.inside i.succ)
    simp only [h,Bool.not_true,Bool.false_or,beq_iff_eq] at a
    have r : root u i.succ = root u i.castSucc := by
      unfold root; simp only [Fin.val_succ,Fin.val_castSucc]; split_ifs <;> first | rfl | omega
    exact a.symm.trans (ih.trans (by rw [r]))

theorem Graph.noSmall (g : Graph u w v) (m : Nat) (fit : Fits v m m)
    (a : Nat) (h : separated m a) : False := by
  obtain ⟨div,j,r⟩ := (show sep m a = true ∧ 1 < ((bits m).filter a.testBit).length ∧
      ((bits m).filter a.testBit).length < 26 by simpa only [separated,Bool.and_eq_true,decide_eq_true_eq] using h)
  have ht (i : Fin 27) (lt : i.val < 26) : a.testBit (w i) = a.testBit (w 0) := by
    rw [g.fixed m fit a div i]
    have := g.hu
    rw [show root u i = 0 by unfold root; split; rfl; omega]
  by_cases v0 : a.testBit (w 0)
  · let f : Fin 26 → Nat := fun i => w i.castSucc
    have sub : (List.finRange 26).map f ⊆ (bits m).filter a.testBit := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (g.bound _),fit.2 _ (g.inside _)⟩,
        (ht i.castSucc i.isLt).trans v0⟩
    have inj : Function.Injective f := fun _ _ e => Fin.ext (congrArg (@Fin.val 27) (g.inj e))
    have l := ((List.nodup_finRange 26).map inj).length_le_of_subset sub
    simp at l; omega
  have sub : (bits m).filter a.testBit ⊆ [w 26] := by
    intro x hx
    obtain ⟨mem,t⟩ := List.mem_filter.mp hx
    obtain ⟨i,rfl⟩ := (g.occurs x).mp (fit.1 x (List.mem_filter.mp mem).2)
    by_cases h : i.val < 26
    · exact False.elim (v0 ((ht i h).symm.trans t))
    rw [show i = 26 by omega]
    simp
  have l := (((List.nodup_range).filter m.testBit).filter a.testBit).length_le_of_subset sub
  change ((bits m).filter a.testBit).length ≤ 1 at l
  omega

theorem Graph.zero (g : Graph u w v) (x : Nat) (hx : v x)
    (z : ((adj x).filter v).length ≤ 0) : x ∈ [w 26] := by
  obtain ⟨i,rfl⟩ := (g.occurs _).mp hx
  by_cases h : i = 26
  · simp [h]
  have := g.hu
  have h' : ∃ j, seq u i j := by
    by_cases e : i.val = 0
    · exact ⟨1,.inl (by simp [e]; omega)⟩
    · exact ⟨⟨i.val-1,by omega⟩,.inr (by simp; omega)⟩
  obtain ⟨j,t⟩ := h'
  have a := List.length_pos_of_mem ((g.nearby _ _).mpr t)
  omega

def Supported (v : Nat → Bool) := ∃ m, saved m ∧ Fits v m m

theorem Graph.reject (g : Graph u w v) (avoid : ¬ Supported v)
    (m r k t : Nat) (fit : Fits v m r) (yes : doneAt m r k t) : False := by
  have few (n p : Nat) (xs : List Nat) (count : xs.length < n)
      (lim : ∀ x, v x → ((adj x).filter v).length ≤ p → x ∈ xs) (h : bad m r n p t) : False := by
    obtain ⟨nd,all⟩ := Bool.and_eq_true_iff.mp h
    have sub : tip n t ⊆ xs := by
      intro x hx
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all x hx)
      exact lim x (fit.1 x a) ((mon _ _ _ fit.2).trans (of_decide_eq_true b))
    have le := (of_decide_eq_true nd).length_le_of_subset sub
    simp [tip] at le
    omega
  unfold doneAt at yes
  split at yes
  · exact few 4 1 [w 0,w 25,w 26] (by simp) g.tipBound yes
  split at yes
  · exact few 2 0 [w 26] (by simp) g.zero yes
  obtain ⟨e,h⟩ := Bool.and_eq_true_iff.mp yes
  have eq := beq_iff_eq.mp e
  subst r
  split at h
  · exact avoid ⟨m,of_decide_eq_true h,fit⟩
  exact g.noSmall m fit _ h
end Cert26.I
namespace Cert26.I
abbrev Entry := Nat × Nat × Nat × Nat
def test (x : Entry) := result x.1 x.2.1 x.2.2.1 x.2.2.2
end Cert26.I
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
def site (i : N) (a : Bool) : Nat := if a then i.val+32 else i.val
set_option maxHeartbeats 6000000 in
theorem nearby : ∀ i j : N, ∀ a b : Bool,
    site j b ∈ Cert26.adj (site i a) ↔
    (a = b ∧ near i j = true) ∨ (a ≠ b ∧ i = j) := by decide +kernel

theorem siteInj {i j : N} {a b : Bool} (e : site i a = site j b) : i = j ∧ a = b := by
  exact (by decide +kernel : ∀ i j : N, ∀ a b : Bool, site i a = site j b → i = j ∧ a = b) i j a b e

def physical (x : X) (G : N ≃ W) (r : Bool) (i : Fin 27) :=
  site (G.symm (q x i)) (x i 0 ^^ r)
def present (w : Fin 27 → Nat) (z : Nat) : Bool := decide (∃ i, w i = z)

theorem bitBound (d i : Nat) (hd : d < 2^32) (hi : 32 ≤ i) : d.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hd (Nat.pow_le_pow_right (by decide) hi))

theorem layers (d : Nat) (hd : d < 2^32) (v : Nat → Bool)
    (both : ∀ i : N, d.testBit i.val → v i.val = true ∧ v (i.val+32) = true) :
    ∀ z, (d ||| (d <<< 32)).testBit z → v z := by
  intro z h
  rw [Nat.testBit_or,Nat.testBit_shiftLeft] at h
  by_cases l : z < 32
  · exact (both ⟨z,l⟩ (by simpa [Nat.not_le.mpr l] using h)).1
  rw [bitBound _ _ hd (by omega)] at h
  have e : d.testBit (z-32) = true := by simpa [Nat.le_of_not_gt l] using h
  have r : z-32 < 32 := by by_contra! a; rw [bitBound _ _ hd a] at e; contradiction
  simpa [Nat.sub_add_cancel (Nat.le_of_not_gt l)] using (both ⟨z-32,r⟩ e).2
end Q6TwoAxis.Pair26
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26.Solo
theorem graph (u : Nat) (x : X) (hu : u = 25) (hx : ordered u x)
    (G : N ≃ W) (hG : ∀ i j, near i j = true ↔ edge (G i) (G j)) (r : Bool) :
    Cert26.I.Graph u (physical x G r) (present (physical x G r)) := by
  constructor
  · exact hu
  · intro i j e
    obtain ⟨a,b⟩ := siteInj e
    have h := G.symm.injective a
    have t : x i 0 = x j 0 := by cases r <;> simpa using b
    exact hx.1 (funext fun k => Fin.cases t (fun l => congrFun h l) k)
  · intro i; unfold physical site; split <;> omega
  · intro z; simp [present]
  · intro i j
    unfold physical
    rw [nearby,hG,Equiv.apply_symm_apply,Equiv.apply_symm_apply,adj u x hx]
    cases r <;> simp [Ne]

theorem massPair (u : Nat) (x : X) (hu : u = 25) (hx : ordered u x)
    (G : N ≃ W) (hG : ∀ i j, near i j = true ↔ edge (G i) (G j)) (r : Bool) (a : N) :
    let v := present (physical x G r)
    mass x (G a) = (if v a.val then 1 else 0) + (if v (a.val+32) then 1 else 0) := by
  let w := physical x G r
  let v := present w
  have g := graph u x hu hx G hG r
  have cnt (z : Nat) : (∑ i, if w i = z then (1:ℤ) else 0) = if v z then 1 else 0 := by
    by_cases hv : v z
    · obtain ⟨i,rfl⟩ := (g.occurs _).mp hv
      unfold w; simp only [if_pos hv,g.inj.eq_iff,Fintype.sum_ite_eq']
    · have ne (i) : w i ≠ z := fun h => hv ((g.occurs _).mpr ⟨i,h⟩)
      simp [ne,hv]
  change mass x (G a) = (if v a.val then 1 else 0) + (if v (a.val+32) then 1 else 0)
  rw [←cnt,←cnt,←Finset.sum_add_distrib]
  unfold mass push
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : q x i = G a ↔ G.symm (q x i) = a := by rw [Equiv.symm_apply_eq]
  simp only [eq]
  exact (by decide +kernel : ∀ a b : N, ∀ c : Bool, (if b=a then (1:ℤ) else 0) =
    (if site b c = a.val then 1 else 0) + (if site b c = a.val+32 then 1 else 0)) a (G.symm (q x i)) (x i 0 ^^ r)

end Q6TwoAxis.Pair26.Solo
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
open Cert26
def host : Nat := 14499974248376049297
structure Iso (f : Word → Nat) : Prop where
  bd : ∀ i, f i < 64
  inj : Function.Injective f
  link : ∀ i j, f j ∈ Cert26.adj (f i) ↔ edge6 i j

def embed (p : Fin 6 ≃ Fin 6) (G : N ≃ W) (r : Bool) (x : Word) :=
  site (G.symm (fun i => x (p i.succ))) (x (p 0) ^^ r)

theorem fullIso (p : Fin 6 ≃ Fin 6) (G : N ≃ W)
    (hG : ∀ i j, near i j = true ↔ edge (G i) (G j)) (r : Bool) :
    Iso (embed p G r) := by
  constructor
  · intro i; unfold embed site; split <;> omega
  · intro x y e
    obtain ⟨a,b⟩ := siteInj e
    have h := G.symm.injective a
    have t : x (p 0) = y (p 0) := by cases r <;> simpa using b
    funext k
    obtain ⟨l,rfl⟩ := p.surjective k
    exact Fin.cases t (fun j => congrFun h j) l
  · intro i j
    unfold embed
    rw [nearby,hG,Equiv.apply_symm_apply,Equiv.apply_symm_apply,G.symm.injective.eq_iff]
    have eq : (i (p 0) ^^ r) = (j (p 0) ^^ r) ↔ i (p 0) = j (p 0) := by cases r <;> simp
    simp only [Ne,eq]
    constructor
    · rintro (⟨h,a,ne,t⟩|⟨ne,e⟩)
      · refine ⟨p a.succ,ne,?_⟩
        intro b
        obtain ⟨l,rfl⟩ := p.surjective b
        cases l using Fin.cases with
        | zero => exact fun _ => h
        | succ b => exact fun hb => t b (fun e => hb (congrArg p (congrArg Fin.succ e)))
      · refine ⟨p 0,ne,?_⟩
        intro b
        obtain ⟨l,rfl⟩ := p.surjective b
        cases l using Fin.cases with
        | zero => exact fun h => False.elim (h rfl)
        | succ b => exact fun _ => congrFun e b
    · rintro ⟨a,ne,t⟩
      obtain ⟨l,rfl⟩ := p.surjective a
      cases l using Fin.cases with
      | zero => exact .inr ⟨ne,funext fun b => t _ (p.injective.ne (Fin.succ_ne_zero b))⟩
      | succ a => exact .inl ⟨t _ (p.injective.ne (Ne.symm (Fin.succ_ne_zero a))),a,ne,
          fun b hb => t _ (fun e => hb (Fin.succ_inj.mp (p.injective e)))⟩

def Cap := ∀ z : Fin 15 → W, Function.Injective z →
      (∀ i j, edge (z i) (z j) ↔ i.val+1=j.val ∨ j.val+1=i.val) → False

end Q6TwoAxis.Pair26
end
namespace Cert26
def act (t i : Nat) : Nat := (t >>> (6*i)) % 64
def CheckMap (t m a : Nat) : Bool := (List.range 64).all fun i =>
  let j := act t i
  (a.testBit j == m.testBit i) &&
    (((adj i).map (act t)).all fun b => (adj j).contains b)

def InvMap (t r : Nat) : Bool :=
  (List.range 64).all fun i => act r (act t i) == i
structure Move (f : Nat → Nat) (m a : Nat) : Prop where
  bd : ∀ i, f i < 64
  inj : ∀ i j, i < 64 → j < 64 → f i = f j → i = j
  adj' : ∀ i j, i < 64 → j < 64 → (f j ∈ adj (f i) ↔ j ∈ adj i)
  bit : ∀ i, i < 64 → a.testBit (f i) = m.testBit i

theorem forward {t m a : Nat} (ok : CheckMap t m a) (i j : Nat) (h : i < 64) (e : j ∈ adj i) :
    act t j ∈ adj (act t i) := by
  have s := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok i (List.mem_range.mpr h))
  exact List.contains_iff_mem.mp (List.all_eq_true.mp s.2 _ (List.mem_map_of_mem e))

theorem moveOf {t r m a : Nat} (ok : CheckMap t m a) (rev : CheckMap r a m) (inv : InvMap t r) :
    Move (act t) m a := by
  have b (i) : act t i < 64 := Nat.mod_lt _ (by decide)
  have v (i) (h : i < 64) : act r (act t i) = i :=
    beq_iff_eq.mp (List.all_eq_true.mp inv _ (List.mem_range.mpr h))
  refine ⟨b,fun i j hi hj e => (v i hi).symm.trans ((congrArg (act r) e).trans (v j hj)),?_,?_⟩
  · intro i j hi hj
    refine ⟨fun e => ?_,forward ok i j hi⟩
    simpa only [v i hi,v j hj] using forward rev _ _ (b i) e
  · intro i hi
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok i (List.mem_range.mpr hi))).1
end Cert26
namespace Cert26.I
def donors : List Nat := [9308267738095433417, 9384806460739304553, 9312486787547544673, 9456598883261626049, 9384734613479373929, 9308242757874104009, 9384806460756077673, 9308242757907658441, 9308242758611384009, 9308242758812710601, 9308267738096481929, 9384735712991000681, 9456598883278402241, 9240409358647704673, 9240409358681257057, 9312486787548593185, 9387389771899997921, 9312486787045272673, 9387352362249241705, 9387352361980814441, 9312464753662377057, 9236187362892986057]
def route (p : Nat × Nat × Nat × Nat) : Bool :=
  let (m,a,t,r) := p
  if a = 0 then (bits m).all fun i => 0 < deg m i
  else donors.contains a && CheckMap t m a && CheckMap r a m && InvMap t r
def rm0 : List (Nat × Nat × Nat × Nat) := [(4423248158396281349, 9308267738095433417, 0x3ce1c67de5d62ca0c26da4d2bee9e6ffedf6aea8e2efacf234c14475c554248040658450b6c964f7cd74a68860e78c70, 0xaea2ca8e20c2a68248860040bee3ce9e61c6b6c34c964144efa6dacf24d2e78658c70450ffe7dedf65d6f7c75cd74554), (12198685975206201989, 9308267738095433417, 0x345304241200755714651610b65b24a61a20f75f34e71e303c73862c32827d77966d3692be7ba6ae3aa2ff7fb6ef3eb2, 0x1c59e50c18e11849a40808a03cdbed2c9ae938cbac288aa85d5df54d1cf1594db4490cb07ddffd6d9ef979cfbc698eb8), (11846327408063505089, 9384806460739304553, 0x2c90c1ae98e16d94d1ef9cf1288080aa88a0698490eb8cb03cd1c5bed9e57dd5d5ffddf538c184bac9a479c594fbcdb4, 0x4c3482ce3ca2441400c61c206cb68aeebeaa649608e69e285c7586de7da6545504d65d247cf78efeffae74d70cf6df2c), (10978284968369015489, 9384806460739304553, 0x2c9ae90c18e16d9ef94d1cf1288aa80808a0698eb8490cb03cdbed1c59e57ddffd5d5df538cbac1849a479cfbc594db4, 0x545504d65d24441400c61c2074d70cf6df2c649608e69e285c7586de7da64c3482ce3ca27cf78efeffae6cb68aeebeaa), (3858567573670108165, 9312486787547544673, 0xb8e986f9ed96bcf9c7fdfdd7a8a882e9ac92acb8c3edbcd3b0c904f1cd14b4d945f5dd55a08800e18c10a49841e59c51, 0xcfb4db8eb0cbc79459869049dff5df9ef1cfd7d55d96d14dcba49a8aa08ac38418828008dbe59e9ae18ed3c51c92c10c), (14023208706420935875, 9312486787547544673, 0xb0c904f1cd14a08800e18c10b4d945f5dd55a49841e59c51b8e986f9ed96a8a882e9ac92bcf9c7fdfdd7acb8c3edbcd3, 0x2dbafb0d38f3259a790518713dfbff1d79f735db7d15597529aaba0928b2218a3801083039ebbe1969b631cb3c114934), (3899770457777252965, 9384734613479373929, 0x3c72c3386282be7ae3ba6aa27d76d3796692ff7ef3fb6eb2345241304200b65a61b24a20755651714610f75e71f34e30, 0x9e31c39611419a2182920100df35d3d71551db2592d30510beb3cbb69349baa38ab28308ffb7dbf79759fba79af38718), (11326696847106272305, 9456598883261626049, 0xb2da2930d209f3de3971d619925821105001d35c31515411bafaab38f28bfbfebb79f69b9a78a3187083db7cb3597493, 0x597db7515d351879a710592579ffbf71df3d38fbaf30db2d493cb3411c310838a300182169bebb619e3928baab209a29)]
set_option maxHeartbeats 25000000 in
theorem okrm0 : rm0.all route := by decide +kernel
def rm8 : List (Nat × Nat × Nat × Nat) := [(15178848289519428617, 9308242757874104009, 0x1c39e31419611829a21009205d3df3551d71592db2510d303cbbeb349b6938abaa308b287dbffb759f7979afba718f38, 0x345241304200b65a61b24a20755651714610f75e71f34e303c72c3386282be7ae3ba6aa27d76d3796692ff7ef3fb6eb2), (13026129867160805897, 9308242757874104009, 0x1e70e31650611a60a21240205f74f35754715b64b25344303ef2eb36d2693ae2aa32c2287ff6fb77d6797be6ba73c638, 0x386282304200ba6aa2b24a20796692714610fb6eb2f34e303c72c3345241be7ae3b65a617d76d3755651ff7ef3f75e71), (4369987566034396697, 9384806460756077673, 0x3c7be7345b657d7ff7755f75386ba6304b24796fb6714f342c3ae3241a616d3ef3651e71282aa2200a20692eb2610e30, 0xd65c61545441d24c20504400f6de6974d649f2ce2870c608de7ce35c74c3da6ca2586482fefeeb7cf6cbfaeeaa78e68a), (11834551733022044297, 9384806460756077673, 0x2eb0e32690616fb4f36794712aa0a22280206ba4b26384303ef1e736d1657ff5f777d5753ae1a632c1247be5b673c534, 0x586482da6ca2504400d24c2078e68afaeeaa70c608f2ce285c74c3de7ce3545441d65c617cf6cbfefeeb74d649f6de69), (4875676603046564297, 9308242757907658441, 0x3ef2eb3ae2aa36d26932c2287ff6fb7be6ba77d67973c6381e70e31a60a21650611240205f74f35b64b2575471534430, 0xbaa9a2b2892038a182308100fbadb2f38d3079a592718510beb9e3b699613cb1c3349141ffbdf3f79d717db5d3759551), (4891658004552045257, 9308242758611384009, 0x3ef3ae2eb2aa7ff7be6fb6ba36d32c26922877d73c6796381e71a60e30a25f75b64f34b2165124061020575534471430, 0xdb49a4cb08a0594184490080fbcbaceb8aa879c38c698288df59e5cf18e15d51c54d10c1ffdbedef9ae97dd3cd6d92c9), (13046015909349701897, 9308242758812710601, 0x1e71a61651245f75b65755340e30a20610204f34b24714303ef3ae36d32c7ff7be77d73c2eb2aa2692286fb6ba679638, 0x594490184080db4cb09a48a079c69838c288fbceb8bacaa85d54d11c50c1df5cf19e58e17dd6d93cd2c9ffdef9bedae9), (4346155651507309145, 9308267738096481929, 0x3cbbeb1c39e338abaa1829a27dbffb5d3df379afba592db2349b69141961308b28100920759f79551d71718f38510d30, 0xb65345b24304a61241a20200f75755f34714e71651e30610be73c7ba6386ae32c3aa2282ff77d7fb6796ef36d3eb2692)]
set_option maxHeartbeats 25000000 in
theorem okrm8 : rm8.all route := by decide +kernel
def rm16 : List (Nat × Nat × Nat × Nat) := [(14096348580660290953, 9456598883278402241, 0x9ef9ae8eb8aa1cf18e0cb08adffdbecfbcba5df59e4db49a96d92c86982814d10c049008d7dd3cc79c3855d51c459418, 0xbac38caa8288bed3cdae92c9fbc79ceb8698ffd7ddef96d99a41848a00809e51c58e10c1db4594cb0490df55d5cf14d1), (11943594973929587593, 9384735712991000681, 0x5c77cf4c36cb58678e48268ade7fefce3eebda6faeca2eaa54574d44164950470c400608d65f6dc61e69d24f2cc20e28, 0xb65345a61241be73c7ae32c3b24304a20200ba6386aa2282f75755e71651ff77d7ef36d3f34714e30610fb6796eb2692), (13551690582902352137, 9240409358647704673, 0x5b64b21a60a25f74f31e70e35344301240205754711650617be6ba3ae2aa7ff6fb3ef2eb73c63832c22877d67936d269, 0x59e18e51c10cdbe9aed3c92c49a08a418008cba8aac388285df1cf55d14ddff9efd7d96d4db0cb459049cfb8ebc79869), (13026129866087064137, 9240409358681257057, 0x5b64b25344301a60a21240205f74f35754711e70e31650617be6ba73c6383ae2aa32c2287ff6fb77d6793ef2eb36d269, 0x39e29a31c218bbeabab3ca381960921140109b68b29348303df2db35d259bffafbb7da791d70d31550519f78f3975871), (3873142244670588329, 9312486787548593185, 0xbaabeb38a3cb9a29e31821c3fbaffb79a7dbdb2df35925d3b28b69308349920961100141f38f79718759d30d71510551, 0xb6f34fb2e30e967147926106f7f75ff3e71ed77557d36516a6b24ba2a20a863043822002e7b65be3a61ac73453c32412), (6025900112008848329, 9312486787548593185, 0xbafaab38f28b9a78a3187083fbfebb79f69bdb7cb3597493b2da2930d209925821105001f3de3971d619d35c31515411, 0xbaf38fb2d30d9a7187925105fbf79ff3d71ddb7597d35515aab28ba292098a3083821001ebb69be39619cb3493c31411), (14499974248376049297, 0, 0, 0), (10634140637880529345, 9387389771899997921, 0x4c36cb44164948268a400608ce3eebc61e69ca2eaac20e285c77cf54574d58678e50470cde7fefd65f6dda6faed24f2c, 0x345241b65a613c72c3be7ae3304200b24a20386282ba6aa2755651f75e717d76d3ff7ef3714610f34e30796692fb6eb2)]
set_option maxHeartbeats 25000000 in
theorem okrm16 : rm16.all route := by decide +kernel
def rm24 : List (Nat × Nat × Nat × Nat) := [(1410838969769931201, 9387389771899997921, 0x8c39c7882986841945800904cd3dd7c92d96c51d55c10d14acbbcfa8ab8ea49b4da08b0cedbfdfe9af9ee59f5de18f1c, 0x3491413cb1c3b69961beb9e37595517db5d3f79d71ffbdf330810038a182b28920baa9a271851079a592f38d30fbadb2), (3373588138959741257, 9384806460739304553, 0x3c77d7be7ff72c36d3ae3ef3386796ba6fb6282692aa2eb2345755b65f75241651a61e71304714b24f34200610a20e30, 0xe69649c61441e28608c20400eeb6cbce34c3eaa68aca2482f6d74dd65545f2c70cd24504fef7cfde75c7fae78eda6586), (15139593525410163017, 9308267738095433417, 0x1c35d31415519e3df3961d711825921005109a2db2920d303cb7db349759bebffbb69f7938a79a308718baafbab28f38, 0x545441504400d65c61d24c205c74c3586482de7ce3da6ca274d64970c608f6de69f2ce287cf6cb78e68afefeebfaeeaa), (15072036438102078601, 9384734613479373929, 0x2c3ae36d3ef3241a61651e71282aa2692eb2200a20610e303c7be77d7ff7345b65755f75386ba6796fb6304b24714f34, 0x649441e69c61608400e28c2074d545f6dd6570c504f2cd246cb4c3eebce368a482eaaca27cf5c7fefde778e586faeda6), (15169025733155152201, 9384734613479373929, 0x8c3acb841a49cd3edbc51e59882a8a800a08c92e9ac10e189c7bcf945b4ddd7fdfd55f5d986b8e904b0cd96f9ed14f1c, 0x545441d65c615c74c3de7ce374d649f6de697cf6cbfefeeb504400d24c20586482da6ca270c608f2ce2878e68afaeeaa), (3276475698604353161, 9384806460756077673, 0x5c77cf4c36cbde7fefce3eeb58678e48268ada6faeca2eaa54574d441649d65f6dc61e6950470c400608d24f2cc20e28, 0xd65545c61441de75c7ce34c3d24504c20400da6586ca2482f6d74de69649fef7cfeeb6cbf2c70ce28608fae78eeaa68a), (3274232694883690121, 9308267738096481929, 0x6cb7cf64974deebfefe69f6d68a78e60870ceaafaee28f2c4c35c7441545ce3de7c61d65482586400504ca2da6c20d24, 0xd65c61de7ce35454415c74c3d24c20da6ca2504400586482f6de69fefeeb74d6497cf6cbf2ce28faeeaa70c60878e68a), (15072036438102075017, 9456598883261626049, 0xaa2eb2ae3ef3a20e30a61e712826922c36d3200610241651ba6fb6be7ff7b24f34b65f753867963c77d7304714345755, 0x65d455e7dc7561c414e3cc346df4d7effcf769e496ebecb624d045a6d86520c004a2c8242cf0c7aef8e728e086aae8a6)]
set_option maxHeartbeats 25000000 in
theorem okrm24 : rm24.all route := by decide +kernel
def rm32 : List (Nat × Nat × Nat × Nat) := [(970773426879014537, 9384735712991000681, 0x9c7bcf945b4ddd7fdfd55f5d986b8e904b0cd96f9ed14f1c8c3acb841a49cd3edbc51e59882a8a800a08c92e9ac10e18, 0xd65c61545441de7ce35c74c3f6de6974d649fefeeb7cf6cbd24c20504400da6ca2586482f2ce2870c608faeeaa78e68a), (1067465922512068937, 9312486787547544673, 0xbaafbabebffbb28f38b69f7938a79a3cb7db3087183497599a2db29e3df3920d30961d711825921c35d3100510141551, 0xe7dc75e3cc3465d45561c414effcf7ebecb66df4d769e496a6d865a2c82424d04520c004aef8e7aae8a62cf0c728e086), (1067747328769270121, 9456598883278402241, 0xba6fb6be7ff7b24f34b65f753867963c77d7304714345755aa2eb2ae3ef3a20e30a61e712826922c36d3200610241651, 0xe7dc7565d455e3cc3461c414effcf76df4d7ebecb669e496a6d86524d045a2c82420c004aef8e72cf0c7aae8a628e086), (15169010339992330601, 9456598883278402241, 0xca2eaac20e28ce3eebc61e6948268a4006084c36cb441649da6faed24f2cde7fefd65f6d58678e50470c5c77cf54574d, 0x55d459d7dc795df4dbdffcfb51c418d3cc3859e49adbecba14d04996d8691cf0cb9ef8eb10c00892c82818e08a9ae8aa), (15169010339991808361, 9312486787548593185, 0xca2da6c20d24ce3de7c61d654825864005044c35c7441545eaafaee28f2ceebfefe69f6d68a78e60870c6cb7cf64974d, 0x55d4595df4dbd7dc79dffcfb51c41859e49ad3cc38dbecba14d0491cf0cb96d8699ef8eb10c00818e08a92c8289ae8aa), (1414812365078430601, 9312486787045272673, 0x30e20a71e61ab2ea2af3ee3a106002516412926822d36c3234f24b75f65bb6fa6bf7fe7b147043557453967863d77c73, 0x4b24f34304710a20e30200615b65f75345751a61e71241656ba6fb6386792aa2eb2282697be7ff73c77d3ae3ef32c36d), (4333967426616598889, 9312486787045272673, 0x9e39a2bebbaa1c31823cb38adf3db2ffbfba5d35927db79a961920b69b28141100349308d71d30f79f38551510759718, 0xae92c9aa8288bed3cdbac38cef96d9eb8698ffd7ddfbc79c8e10c18a00809e51c59a4184cf14d1cb0490df55d5db4594), (11902100572394829929, 9312486787045272673, 0x8a39a7aabbaf08318728b38fcb3db7ebbfbf49359769b79f821925a29b2d00110520930dc31d35e39f3d41151561971d, 0xa29209aab28bb2d30dbaf38fe39619ebb69bf3d71dfbf79f8210018a30839251059a7187c31411cb3493d35515db7597)]
set_option maxHeartbeats 25000000 in
theorem okrm32 : rm32.all route := by decide +kernel
def rm40 : List (Nat × Nat × Nat × Nat) := [(8938133803418096150, 9308242758812710601, 0x759349551141f79b69d71961718308510100f38b28d309207db3cb5d31c3ffbbebdf39e379a38a592182fbabaadb29a2, 0x5c7de7586da64c3ce3482ca2545d65504d24441c61400c207cffef78efae6cbeeb68aeaa74df6d70cf2c649e69608e28), (8938133801274757654, 9387352362249241705, 0xcd38c3c51841edbacbe59a49c92882c10800e9aa8ae18a08dd79c7d55945fdfbcff5db4dd96986d14904f9eb8ef1cb0c, 0x5c74c3de7ce37cf6cbfefeeb545441d65c6174d649f6de69586482da6ca278e68afaeeaa504400d24c2070c608f2ce28), (8938133801270612630, 9308242758611384009, 0xeb8aa8cb08a0ef9ae9cf18e16982884900806d92c94d10c1fbcbacdb49a4ffdbeddf59e579c38c5941847dd3cd5d51c5, 0x5df59edffdbe4db49acfbcba55d51cd7dd3c459418c79c381cf18e9ef9ae0cb08a8eb8aa14d10c96d92c049008869828), (2568407033549825302, 9384735712991000681, 0xe3ca2cebeaaee7da6deffaef61c20c69e28e65d24d6df2cfc34824cb68a6c75865cf78e74140044960864550454d70c7, 0xcbadbecfbdff49a59e4db5dfc38d3cc79d7d41851c45955d8aa9ae8eb9ef08a18e0cb1cf82892c86996d00810c04914d), (16220107777690212502, 9384734613479373929, 0xc34cb68248a6414496004086c75cf78658e74554d70450c7e3cebea2caae61c69e20c28ee7deffa6daef65d6df24d2cf, 0x31c39e35d3dfb3cbbeb7dbff21829a2592dba38abaa79afb1141961551d79349b69759f70100920510d38308b28718f3), (7795978476523295766, 9308242757874104009, 0x74d545649441f6dd65e69c6170c504608400f2cd24e28c207cf5c76cb4c3fefde7eebce378e58668a482faeda6eaaca2, 0x5c7de74c3ce3545d65441c61586da6482ca2504d24400c207cffef6cbeeb74df6d649e6978efae68aeaa70cf2c608e28), (7845604931684451478, 9387352361980814441, 0xcd3c92c51c108c3882841800dd7d96d55d149c7986945904edbe9ae59e18acba8aa49a08fdff9ef5df1cbcfb8eb4db0c, 0x3cd2c97dd6d9bedae9ffdef91c50c15d54d19e58e1df5cf138c28879c698bacaa8fbceb81840805944909a48a0db4cb0), (11030025318468505630, 9240409358681257057, 0x7d77966d36923c73862c3282ff7fb6ef3eb2be7ba6ae3aa2755714651610345304241200f75f34e71e30b65b24a61a20, 0xbed3cdae92c9bac38caa82889e51c58e10c19a41848a0080ffd7ddef96d9fbc79ceb8698df55d5cf14d1db4594cb0490)]
set_option maxHeartbeats 25000000 in
theorem okrm40 : rm40.all route := by decide +kernel
def rm48 : List (Nat × Nat × Nat × Nat) := [(7845604933831394710, 9387352362249241705, 0x79a59271851038a182308100fbadb2f38d30baa9a2b289207db5d37595513cb1c3349141ffbdf3f79d71beb9e3b69961, 0x3ef2eb3ae2aa36d26932c2281e70e31a60a21650611240207ff6fb7be6ba77d67973c6385f74f35b64b2575471534430), (3550641119801991817, 9312486787548593185, 0x1cf14d18e10c0cb04908a0089ef96d9ae92c8eb8698aa8285df55d59e51c4db45949a418dffd7ddbed3ccfbc79cbac38, 0x38a3081821003cb3491c3141baab289a2920bebb699e396179a7185925107db7595d3551fbaf38db2d30ffbf79df3d71), (3274232694615466649, 9456598883278402241, 0x7597db5515d371879a510592f79ffbd71df3f38fbad30db23493cb1411c330838a100182b69beb9619e3b28baa9209a2, 0xb65be7b24ba6a61ae3a20aa23453c73043862412c3200282f75ff7f34fb6e71ef3e30eb27557d77147966516d3610692), (12125494810197910169, 9456598883278402241, 0x34f24b30e20a147043106002b6fa6bb2ea2a96786392682275f65b71e61a557453516412f7fe7bf3ee3ad77c73d36c32, 0x38a3cb3083491821c3100141baabebb28b699a29e392096179a7db7187595925d3510551fbaffbf38f79db2df3d30d71), (3550641118728251017, 9308267738096481929, 0x9ae92c18e10c8aa82808a0089ef96d1cf14d8eb8690cb049dbed3c59e51ccbac3849a418dffd7d5df55dcfbc794db459, 0x39e31c1961143df35d1d7155bbeb3c9b6934bffb7d9f797529a2180920102db2590d3051abaa388b2830afba798f3871), (12125494809124169369, 9384806460756077673, 0xaaea2c28e20c8a6824086004aefa6d2cf24d8e78650c7045ebee3c69e61ccb6c34496414effe7d6df65dcf7c754d7455, 0x39e31c3df35d1961141d7155bbeb3cbffb7d9b69349f797529a2182db2590920100d3051abaa38afba798b28308f3871), (11265230729113586761, 9312464753662377057, 0xcb6c344964148a6824086004ebee3c69e61caaea2c28e20ccf7c754d74558e78650c7045effe7d6df65daefa6d2cf24d, 0x3ae32c3ef36d7be73c7ff77d1a61241e71655b65345f75752aa2282eb2696ba6386fb6790a20200e30614b24304f3471), (4170698575302263713, 9236187362892986057, 0xacba49bcfb4da8aa08b8eb0cedbe59fdff5de9ae18f9ef1c8c38419c7945882800986904cd3c51dd7d55c92c10d96d14, 0xae3a61be7b652c32413c7345ef3e71ff7f756d36517d7755aa2a20ba6b24282200386304eb2e30fb6f34692610796714)]
set_option maxHeartbeats 25000000 in
theorem okrm48 : rm48.all route := by decide +kernel
def rm56 : List (Nat × Nat × Nat × Nat) := [(4957123991471177827, 9312464753662377057, 0xeaafae68a78ee28f2c60870ceebfef6cb7cfe69f6d64974dca2da6482586c20d24400504ce3de74c35c7c61d65441545, 0xb7d975bff9f735d1553df1d7b3c934bbe9b631c11439e196a79871afb8f32590512db0d3a38830aba8b221801029a092), (10648396295220316897, 9312486787045272673, 0xc92d96c10d14cd3dd7c51d558829868009048c39c7841945e9af9ee18f1cedbfdfe59f5da8ab8ea08b0cacbbcfa49b4d, 0x55d4595df4dbd7dc79dffcfb14d0491cf0cb96d8699ef8eb51c41859e49ad3cc38dbecba10c00818e08a92c8289ae8aa), (4882269927063859267, 9312486787045272673, 0xe9af9eedbfdfe18f1ce59f5da8ab8eacbbcfa08b0ca49b4dc92d96cd3dd7c10d14c51d558829868c39c7800904841945, 0xe7dc75effcf765d4556df4d7a6d865aef8e724d0452cf0c7e3cc34ebecb661c41469e496a2c824aae8a620c00428e086), (7220643589766978582, 9236187362892986057, 0x74d545649441f6dd65e69c6170c504608400f2cd24e28c207cf5c76cb4c3fefde7eebce378e58668a482faeda6eaaca2, 0x5c7de74c3ce3545d65441c61586da6482ca2504d24400c207cffef6cbeeb74df6d649e6978efae68aeaa70cf2c608e28), (3790523003945963542, 9240409358647704673, 0x967926b6fb2e14710634f30ed77d36f7ff3e55751675f71e863822a6ba2a04300224b20ac73c32e7be3a45341265b61a, 0xaa8ae92882c9bacbed38c3cdeb8ef96986d9fbcffd79c7dd8a08e10800c19a49e51841c5cb0cf14904d1db4df55945d5), (3790523003950076182, 9387352361980814441, 0x9a78a3bafaab18708338f28bdb7cb3fbfebb59749379f69b925821b2da2910500130d209d35c31f3de3951541171d619, 0xaab28ba29209baf38fb2d30debb69be39619fbf79ff3d71d8a30838210019a7187925105cb3493c31411db7597d35515), (2856637409949000982, 9312486787548593185, 0x55d51c5df59ed7dd3cdffdbe14d10c1cf18e96d92c9ef9ae4594184db49ac79c38cfbcba0490080cb08a8698288eb8aa, 0xcb0db4490594cf1df54d15d58a09a40801848e19e50c11c5eb8fbc69879cef9ffd6d97ddaa8bac28838cae9bed2c93cd), (14436892332574167190, 9456598883278402241, 0x4554144d7496c75c34cf7cb60450040c70868658248e78a665d61c6df69ee7de3ceffebe24d20c2cf28ea6da2caefaae, 0x4905944d15d5cb0db4cf1df50801840c11c58a09a48e19e569879c6d97ddeb8fbcef9ffd28838c2c93cdaa8bacae9bed)]
set_option maxHeartbeats 25000000 in
theorem okrm56 : rm56.all route := by decide +kernel
def rm64 : List (Nat × Nat × Nat × Nat) := [(14638194220072609174, 9308242757907658441, 0xc32822e3aa2a41200261a20ac73863e7ba6b45304365b24bd36926f3eb2e51610671e30ed77967f7fb6f55714775f34f, 0x29a2dbabaafb39e3dfbbebff218259a38a7931c35db3cb7d0920d38b28f31961d79b69f7010051830871114155934975), (2568688508773999894, 9308267738096481929, 0xd3c51cdbe59ed7d55ddff5df92c10c9ae18e96d14d9ef1cfc38418cba49ac79459cfb4db8280088aa08a8690498eb0cb, 0xcbadbe49a59ecfbdff4db5df8aa9ae08a18e8eb9ef0cb1cfc38d3c41851cc79d7d45955d82892c00810c86996d04914d), (14436892332507123862, 9384806460756077673, 0xc32412d36516c73453d77557822002926106863043967147e3a61af3e71ee7b65bf7f75fa2a20ab2e30ea6b24bb6f34f, 0x49a4db59e5dfcbacfbdbedff08a0cb18e1cf8aa8eb9ae9ef41845951c55dc38c79d3cd7d00804910c14d82886992c96d), (4369785311745680662, 9312486787045272673, 0x55751675f71ed77d36f7ff3e14710634f30e967926b6fb2e45341265b61ac73c32e7be3a04300224b20a863822a6ba2a, 0xcb0cf14904d1db4df55945d58a08e10800c19a49e51841c5eb8ef96986d9fbcffd79c7ddaa8ae92882c9bacbed38c3cd), (7220643589762784406, 9312464753662377057, 0x75c554658450f7cd74e78c7034c144248040b6c964a688607de5d66da4d2ffedf6efacf23ce1c62ca0c2bee9e6aea8e2, 0x5d6df64d2cf2554d74450c701c69e60c28e21449640408607deffe6daefa75cf7c658e783cebee2caaea34cb6c248a68), (5952846759750480918, 9312464753662377057, 0x9649e6b6cbee1441c634c3ced74df6f7cffe5545d675c7de8608e2a68aea0400c22482cac70cf2e78efa4504d26586da, 0xa68aea2482cab6cbee34c3cee78efa6586daf7cffe75c7de8608e20400c29649e61441c6c70cf24504d2d74df65545d6), (16292130187655944342, 9312486787547544673, 0x45365b41261a04324b00220ac73e7bc32e3a863a6b822a2a55775f51671e14734f10630ed77f7fd36f3e967b6f926b2e, 0x308349b28b6938a3cbbaabeb1001419209611821c39a29e3718759f38f7979a7dbfbaffb510551d30d715925d3db2df3), (16148050183920720022, 9456598883261626049, 0x4554d74144960450c7004086c75cf7c34cb68658e78248a665d6df61c69e24d2cf20c28ee7deffe3cebea6daefa2caae, 0x30838a3493cbb28baab69beb1001821411c39209a29619e371879a7597dbf38fbaf79ffb5105925515d3d30db2d71df3)]
set_option maxHeartbeats 25000000 in
theorem okrm64 : rm64.all route := by decide +kernel
def rm72 : List (Nat × Nat × Nat × Nat) := [(5808732671186252822, 9236187362892986057, 0xd24da6f2cfae50458670c78ed65de7f6dfef5455c774d7cfc20ca2e28eaa40048260868ac61ce3e69eeb4414c36496cb, 0xa79afb2592dbb7dbff35d3dfa38aba21829ab3cbbe31c39e8718f30510d39759f71551d78308b20100929349b6114196), (16439855072102958742, 9308267738095433417, 0xc38cba41849ac79cfb4594db8288aa00808a8698eb0490cbd3cdbe51c59ed7ddff55d5df92c9ae10c18e96d9ef14d1cf, 0x51c59ed3cdbe55d5dfd7ddff10c18e92c9ae14d1cf96d9ef41849ac38cba4594dbc79cfb00808a8288aa0490cb8698eb), (407181689641059862, 9308267738095433417, 0xd36f3e51671e926b2e10630ed77f7f55775f967b6f14734fc32e3a41261a822a2a00220ac73e7b45365b863a6b04324b, 0xb3cb7d31c35dbbebff39e3df9349751141559b69f71961d7a38a79218259abaafb29a2db8308710100518b28f30920d3), (16169639094460728982, 9384806460739304553, 0xc32d36412516c73d77453557822926002106863967043147e3af3e61a71ee7bf7f65b75fa2ab2e20a30ea6bb6f24b34f, 0x51c55d59e5dfd3cd7ddbedff10c14d18e1cf92c96d9ae9ef41845949a4dbc38c79cbacfb00804908a0cb8288698aa8eb), (9486219184137970006, 9308242758611384009, 0x7db3cb5d31c3ffbbebdf39e379a38a592182fbabaadb29a2759349551141f79b69d71961718308510100f38b28d30920, 0xde75c7da6586ce34c3ca2482d65545d24504c61441c20400fef7cffae78eeeb6cbeaa68af6d74df2c70ce69649e28608), (14071102406283305558, 9308242757907658441, 0x7db5d33cb1c379a59238a182ffbdf3beb9e3fbadb2baa9a2759551349141718510308100f79d71b69961f38d30b28920, 0xbe73c7ba6386b65345b24304ae32c3aa2282a61241a20200ff77d7fb6796f75755f34714ef36d3eb2692e71651e30610), (16503760062687647894, 9240409358681257057, 0x8698eb8288aa0490cb00808ac79cfbc38cba4594db41849a96d9ef92c9ae14d1cf10c18ed7ddffd3cdbe55d5df51c59e, 0x30838ab28baa3493cbb69beb71879af38fba7597dbf79ffb1001829209a21411c39619e3510592d30db25515d3d71df3), (2784582014949599318, 9387352362249241705, 0x9ae8aa9ef8ebdbecbadffcfb18e08a1cf0cb59e49a5df4db92c82896d869d3cc38d7dc7910c00814d04951c41855d459, 0xcb6496c34414cf74d7c75455ebe69ee3c61ceff6dfe7d65d8a60868240048e70c7865045aae28ea2c20caef2cfa6d24d)]
set_option maxHeartbeats 25000000 in
theorem okrm72 : rm72.all route := by decide +kernel
def rm80 : List (Nat × Nat × Nat × Nat) := [(3218141164771643798, 9240409358647704673, 0x759551718510349141308100f79d71f38d30b69961b289207db5d379a5923cb1c338a182ffbdf3fbadb2beb9e3baa9a2, 0x3cbbeb38abaa349b69308b281c39e31829a21419611009207dbffb79afba759f79718f385d3df3592db2551d71510d30), (2496633113775055190, 9308242757874104009, 0xd3c92cdbe9aed7d96ddff9ef51c10c59e18e55d14d5df1cfc38828cba8aac79869cfb8eb41800849a08a4590494db0cb, 0xcbadbe49a59ecfbdff4db5dfc38d3c41851cc79d7d45955d8aa9ae08a18e8eb9ef0cb1cf82892c00810c86996d04914d), (8937993063782273686, 9308242758812710601, 0xeb8aa8cb08a0ef9ae9cf18e16982884900806d92c94d10c1fbcbacdb49a4ffdbeddf59e579c38c5941847dd3cd5d51c5, 0x5df59edffdbe4db49acfbcba55d51cd7dd3c459418c79c381cf18e9ef9ae0cb08a8eb8aa14d10c96d92c049008869828), (4082805904947712406, 9387352361980814441, 0x79c69859449038c288184080fbceb8db4cb0bacaa89a48a07dd6d95d54d13cd2c91c50c1ffdef9df5cf1bedae99e58e1, 0x3ef3ae36d32c2eb2aa2692281e71a61651240e30a20610207ff7be77d73c6fb6ba6796385f75b65755344f34b2471430), (425213074611447497, 9387352361980814441, 0x5d5df51c59e57ddffd3cdbed594db41849a479cfbc38cbac4d1cf10c18e16d9ef92c9ae9490cb00808a0698eb8288aa8, 0xd65d24545504f6df2c74d70cc61c20441400e69e28649608de7da65c7586feffae7cf78ece3ca24c3482eebeaa6cb68a), (15719257773089350217, 9387352362249241705, 0x4d1cf10c18e1490cb00808a05d5df51c59e5594db41849a46d9ef92c9ae9698eb8288aa87ddffd3cdbed79cfbc38cbac, 0x345304755714b65b24f75f34241200651610a61a20e71e303c73867d7796be7ba6ff7fb62c32826d3692ae3aa2ef3eb2)]
set_option maxHeartbeats 25000000 in
theorem okrm80 : rm80.all route := by decide +kernel
def mapped := rm0 ++ rm8 ++ rm16 ++ rm24 ++ rm32 ++ rm40 ++ rm48 ++ rm56 ++ rm64 ++ rm72 ++ rm80
theorem mergeR {a b : List (Nat × Nat × Nat × Nat)} (x : a.all route) (y : b.all route) :
    (a ++ b).all route := by rw [List.all_append,x,y]; rfl
theorem routeAll : mapped.all route := (mergeR (mergeR (mergeR (mergeR (mergeR (mergeR (mergeR (mergeR (mergeR (mergeR okrm0 okrm8) okrm16) okrm24) okrm32) okrm40) okrm48) okrm56) okrm64) okrm72) okrm80)
set_option maxRecDepth 5000 in
theorem routeEq : mapped.map Prod.fst = [4423248158396281349, 12198685975206201989, 11846327408063505089, 10978284968369015489, 3858567573670108165, 14023208706420935875, 3899770457777252965, 11326696847106272305, 15178848289519428617, 13026129867160805897, 4369987566034396697, 11834551733022044297, 4875676603046564297, 4891658004552045257, 13046015909349701897, 4346155651507309145, 14096348580660290953, 11943594973929587593, 13551690582902352137, 13026129866087064137, 3873142244670588329, 6025900112008848329, 14499974248376049297, 10634140637880529345, 1410838969769931201, 3373588138959741257, 15139593525410163017, 15072036438102078601, 15169025733155152201, 3276475698604353161, 3274232694883690121, 15072036438102075017, 970773426879014537, 1067465922512068937, 1067747328769270121, 15169010339992330601, 15169010339991808361, 1414812365078430601, 4333967426616598889, 11902100572394829929, 8938133803418096150, 8938133801274757654, 8938133801270612630, 2568407033549825302, 16220107777690212502, 7795978476523295766, 7845604931684451478, 11030025318468505630, 7845604933831394710, 3550641119801991817, 3274232694615466649, 12125494810197910169, 3550641118728251017, 12125494809124169369, 11265230729113586761, 4170698575302263713, 4957123991471177827, 10648396295220316897, 4882269927063859267, 7220643589766978582, 3790523003945963542, 3790523003950076182, 2856637409949000982, 14436892332574167190, 14638194220072609174, 2568688508773999894, 14436892332507123862, 4369785311745680662, 7220643589762784406, 5952846759750480918, 16292130187655944342, 16148050183920720022, 5808732671186252822, 16439855072102958742, 407181689641059862, 16169639094460728982, 9486219184137970006, 14071102406283305558, 16503760062687647894, 2784582014949599318, 3218141164771643798, 2496633113775055190, 8937993063782273686, 4082805904947712406, 425213074611447497, 15719257773089350217] := by decide +kernel
theorem toDonor (m : Nat) (h : saved m) (iso : ∃ i ∈ bits m, deg m i = 0) :
    ∃ a ∈ donors, ∃ f, Move f m a := by
  unfold saved at h
  rw [←routeEq] at h
  obtain ⟨⟨b,a,t,r⟩,u,rfl⟩ := List.mem_map.mp h
  have p := List.all_eq_true.mp routeAll _ u
  unfold route at p
  dsimp only at p
  split at p
  · obtain ⟨i,hi,eq⟩ := iso
    have t := of_decide_eq_true (List.all_eq_true.mp p i hi)
    change deg b i = 0 at eq
    omega
  · simp only [Bool.and_eq_true] at p
    exact ⟨a,List.contains_iff_mem.mp p.1.1.1,_,moveOf p.1.1.2 p.1.2 p.2⟩
end Cert26.I

namespace Q6TwoAxis.Pair26.Solo
def ValidRows (rows : List (Nat × Nat)) : Prop :=
  let adj := fun i : Nat => [i ^^^ 1,i ^^^ 2,i ^^^ 4,i ^^^ 8,i ^^^ 16,i ^^^ 32]
  ∀ p ∈ (rows : List (Nat × Nat)),
    let S := 4294967295 ^^^ (p.1 ||| p.2)
    let U := 4294967295 ^^^ p.2
    p.1 < 2^32 ∧ p.2 < 2^32 ∧ p.1 &&& p.2 = 0 ∧ ∃ i, S.testBit i = true ∧
    ∀ (w : Fin 27 → Nat) (v : Nat → Bool), Function.Injective w →
      (∀ j, w j < 64) → (∀ n, v n = true ↔ ∃ j, w j = n) →
      (∀ a b, w b ∈ adj (w a) ↔ (a.val+1=b.val ∧ a.val ≠ 25) ∨ (b.val+1=a.val ∧ b.val ≠ 25)) →
      (∀ j, j < 32 → S.testBit j →
        (v j = true ∧ v (j+32) = false) ∨ (v (j+32) = true ∧ v j = false)) →
      (∀ j, (p.1 ||| (p.1 <<< 32)).testBit j → v j) →
      (∀ j, v j → (U ||| (U <<< 32)).testBit j) →
      v i → v (i+32) = false →
      ∃ m ∈ ([4423248158396281349, 12198685975206201989, 11846327408063505089, 10978284968369015489, 3858567573670108165, 14023208706420935875, 3899770457777252965, 11326696847106272305, 15178848289519428617, 13026129867160805897, 4369987566034396697, 11834551733022044297, 4875676603046564297, 4891658004552045257, 13046015909349701897, 4346155651507309145, 14096348580660290953, 11943594973929587593, 13551690582902352137, 13026129866087064137, 3873142244670588329, 6025900112008848329, 14499974248376049297, 10634140637880529345, 1410838969769931201, 3373588138959741257, 15139593525410163017, 15072036438102078601, 15169025733155152201, 3276475698604353161, 3274232694883690121, 15072036438102075017, 970773426879014537, 1067465922512068937, 1067747328769270121, 15169010339992330601, 15169010339991808361, 1414812365078430601, 4333967426616598889, 11902100572394829929, 8938133803418096150, 8938133801274757654, 8938133801270612630, 2568407033549825302, 16220107777690212502, 7795978476523295766, 7845604931684451478, 11030025318468505630, 7845604933831394710, 3550641119801991817, 3274232694615466649, 12125494810197910169, 3550641118728251017, 12125494809124169369, 11265230729113586761, 4170698575302263713, 4957123991471177827, 10648396295220316897, 4882269927063859267, 7220643589766978582, 3790523003945963542, 3790523003950076182, 2856637409949000982, 14436892332574167190, 14638194220072609174, 2568688508773999894, 14436892332507123862, 4369785311745680662, 7220643589762784406, 5952846759750480918, 16292130187655944342, 16148050183920720022, 5808732671186252822, 16439855072102958742, 407181689641059862, 16169639094460728982, 9486219184137970006, 14071102406283305558, 16503760062687647894, 2784582014949599318, 3218141164771643798, 2496633113775055190, 8937993063782273686, 4082805904947712406, 425213074611447497, 15719257773089350217] : List Nat), (∀ j, m.testBit j → v j) ∧ ∀ j, v j → m.testBit j
end Q6TwoAxis.Pair26.Solo
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26.Solo
set_option maxHeartbeats 1500000 in
theorem reject (rows : List (Nat × Nat)) (valid : ValidRows rows) (u : Nat) (x : X) (hu : u = 25) (hx : ordered u x)
    (D H : Nat) (lab : (D,H) ∈ rows) (G : N ≃ W)
    (hG : ∀ i j, near i j = true ↔ edge (G i) (G j))
    (hm : ∀ i, occupancy D H i = mass x (G i)) : ∃ r, Cert26.I.Supported (present (physical x G r)) := by
  obtain ⟨d,h,dis,i,hit,yes⟩ := valid (D,H) lab
  let S := (2^32-1) ^^^ (D ||| H)
  let U := (2^32-1) ^^^ H
  change S.testBit i = true at hit
  have short : i < 32 := by
    by_contra! e
    unfold S at hit
    rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_or,bitBound _ _ d e,bitBound _ _ h e] at hit
    simp [Nat.not_lt.mpr e] at hit
  have mono (a : N) (ha : S.testBit a.val) : mass x (G a) = 1 := by
    rw [←hm,occupancy]
    simp only [S,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow_sub_one,decide_eq_true a.isLt] at ha
    cases da : D.testBit a.val <;> cases dh : H.testBit a.val <;> simp [da,dh] at ha ⊢
  have m := mono ⟨i,short⟩ hit
  have occ1 : occ x (G ⟨i,short⟩) = 1 := by have := columnTypes u x hx (G ⟨i,short⟩); omega
  unfold occ at occ1
  split at occ1
  case isFalse => simp at occ1
  next ex =>
    obtain ⟨j,hj⟩ := ex
    let r := x j 0
    let v := present (physical x G r)
    have g := graph u x hu hx G hG r
    have both (a : N) := massPair u x hu hx G hG r a
    have one : Cert26.oriented v S := by
      intro n hn sn
      have t : mass x (G ⟨n,hn⟩) = (if v n then 1 else 0) + (if v (n+32) then 1 else 0) := both ⟨n,hn⟩
      rw [mono ⟨n,hn⟩ sn] at t
      cases c : v n <;> cases b : v (n+32) <;> simp [c,b] at t ⊢
    have ha : v i := (g.occurs i).mpr ⟨j,by simp [physical,hj,r,site]⟩
    have hb : v (i+32) = false := by
      rcases one i short hit with t|t
      · exact t.2
      · simp [ha] at t
    have fit : Cert26.Fits v (D ||| (D <<< 32)) (U ||| (U <<< 32)) := by
      constructor
      · apply layers D d
        intro a da
        have t : occupancy D H a = (if v a.val then 1 else 0) + (if v (a.val+32) then 1 else 0) :=
          (hm a).trans (both a)
        rw [occupancy,if_pos da] at t
        cases ca : v a.val <;> cases cb : v (a.val+32) <;> simp [ca,cb] at t ⊢
      · have alive (a : N) (hv : v a.val = true ∨ v (a.val+32) = true) : U.testBit a.val := by
          have t : occupancy D H a = (if v a.val then 1 else 0) + (if v (a.val+32) then 1 else 0) :=
            (hm a).trans (both a)
          have no := congrArg (fun z : Nat => z.testBit a.val) dis
          simp only [Nat.testBit_and,Nat.zero_testBit] at no
          simp only [U,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true a.isLt]
          unfold occupancy at t
          cases da : D.testBit a.val <;> cases dh : H.testBit a.val <;> simp [da,dh] at no t ⊢
          rcases hv with hv|hv <;> rw [if_pos hv] at t <;> split_ifs at t <;> omega
        intro z hz
        rw [Nat.testBit_or,Nat.testBit_shiftLeft]
        by_cases l : z < 32
        · exact Bool.or_eq_true_iff.mpr (.inl (alive ⟨z,l⟩ (.inl hz)))
        have b := g.bd z hz
        refine Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),alive ⟨z-32,by omega⟩ (.inr ?_)⟩))
        simpa [Nat.sub_add_cancel (Nat.le_of_not_gt l)] using hz
    exact ⟨r,yes _ _ g.inj g.bound g.occurs (by subst u; exact g.link) one fit.1 fit.2 ha hb⟩
end Q6TwoAxis.Pair26.Solo
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26.Solo
open Cert26.I
open Cert26 (bits deg adj)
theorem isolated (z : X) (hz : ordered 25 z) (f : Word → Nat) (hf : Iso f)
    (m : Nat) (occ : ∀ i, m.testBit i = true ↔ ∃ j, f (z j) = i) :
    ∃ i ∈ Cert26.bits m, deg m i = 0 := by
  refine ⟨f (z 26),List.mem_filter.mpr ⟨List.mem_range.mpr (hf.bd _),(occ _).mpr ⟨26,rfl⟩⟩,?_⟩
  unfold Cert26.deg
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro y hy
  obtain ⟨e,p⟩ := List.mem_filter.mp hy
  obtain ⟨j,rfl⟩ := (occ _).mp p
  have step := (hz.2 _ _).mp ((hf.link _ _).mp e)
  unfold Pair26.seq at step
  omega

theorem classify25 (rows : List (Nat × Nat)) (valid : ValidRows rows)
    (cover : ∀ x : X, ordered 25 x → 1 ≤ count 25 x → count 25 x ≤ 4 →
    ∃ D H, (D,H) ∈ rows ∧ ∃ G : N ≃ W,
      (∀ i j, near i j = true ↔ edge (G i) (G j)) ∧
      ∀ i, occupancy D H i = mass x (G i)) (z : X) (hz : ordered 25 z) :
    ∃ a ∈ donors, ∃ f, Iso f ∧ ∀ b, a.testBit (f b) = true ↔ ∃ i, z i = b := by
  obtain ⟨p,hx,lo,hi,_⟩ := rotateMin 25 z rfl hz
  let x : X := fun i j => z i (p j)
  obtain ⟨D,H,lab,G,hG,hm⟩ := cover x hx lo hi
  obtain ⟨r,m,s,e⟩ := reject rows valid 25 x rfl hx D H lab G hG hm
  let t := embed p G r
  have ht : Iso t := fullIso p G hG r
  have occ (i) : m.testBit i = true ↔ ∃ j, t (z j) = i := by
    have u : m.testBit i = true ↔ present (physical x G r) i := ⟨e.1 _,e.2 _⟩
    rw [u,present,decide_eq_true_eq]
    rfl
  have hit (b) : m.testBit (t b) = true ↔ ∃ j, z j = b := by simp only [occ,ht.inj.eq_iff]
  obtain ⟨a,ha,f,h⟩ := toDonor m s (isolated z hz t ht m occ)
  exact ⟨a,ha,f ∘ t,⟨fun _ => h.bd _,fun {i j} e => ht.inj (h.inj _ _ (ht.bd i) (ht.bd j) e),
    fun i j => (h.adj' _ _ (ht.bd i) (ht.bd j)).trans (ht.link i j)⟩,
    fun b => by simp only [Function.comp_apply,h.bit _ (ht.bd b),hit]⟩
end Q6TwoAxis.Pair26.Solo
end
#print axioms Q6TwoAxis.Pair26.Solo.classify25
