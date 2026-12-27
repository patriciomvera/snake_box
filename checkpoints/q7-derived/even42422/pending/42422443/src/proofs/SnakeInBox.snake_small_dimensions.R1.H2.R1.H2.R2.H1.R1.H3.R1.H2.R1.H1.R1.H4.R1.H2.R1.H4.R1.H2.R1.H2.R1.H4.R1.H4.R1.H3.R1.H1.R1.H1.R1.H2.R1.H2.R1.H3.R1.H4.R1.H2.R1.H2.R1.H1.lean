import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit012556
namespace Q7.Orbit012556
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit012556
namespace Cert012556
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert012556
namespace Q7.Orbit012556
open Cert012556
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s31169 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95667176431662) (lf 57349) (lf 57349)) (node (lf 2751766537) (lf 1135030261064368224) (lf 2751766537) (lf 2751766537)) (node (lf 1925339) (lf 8264979113515059462196) (lf 1925339) (lf 1925339)) (node (lf 9298240007367613317292) (lf 7674728318260832927758) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 84122371432581) (lf 878307491728326696) (lf 84122371432581) (lf 84122371432581)) (node (lf 134702859460773) (lf 7084306414808068325404) (lf 134702859460773) (lf 134702859460773)) (node (lf 16443416773) (lf 1080987063388209224) (lf 16443416773) (lf 16443416773)) (node (lf 8121131109) (lf 107764756545596) (lf 8121131109) (lf 8121131109))) (node (node (lf 7822230220957683957892) (lf 1080969473014235200) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9224227824150620029082) (lf 963864888861179934) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 4649007398023202455582) (lf 10335182874) (lf 4649007398023202455582) (lf 4649007398023202455582)) (node (lf 139105000063164) (lf 8781713150650979549278) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 87421577519247) (lf 1080947483117223960) (lf 87421577519247) (lf 87421577519247)) (node (lf 9371810785588751483038) (lf 954862088592457780) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13208400242012120989734) (lf 6051171642093026263048) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3473719))) (node (node (node (lf 1204363) (lf 878294296514854936) (lf 1204363) (lf 1204363)) (node (lf 130304812884133) (lf 6862945483724127797272) (lf 130304812884133) (lf 130304812884133)) (node (lf 6375989263) (lf 9372062981116543303732) (lf 6375989263) (lf 6375989263)) (node (lf 140203907735727) (lf 1062927585975828494) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 96217938927759) (lf 116561320181844) (lf 96217938927759) (lf 96217938927759)) (node (lf 1564857) (lf 1135001674567352348) (lf 1564857) (lf 1564857)) (node (lf 14430150809) (lf 9298239993616737894484) (lf 14430150809) (lf 14430150809)) (node (lf 16443547861) (lf 130855172161606) (lf 16443547861) (lf 16443547861))) (node (node (lf 1253401) (lf 139651063988296) (lf 1253401) (lf 1253401)) (node (lf 558479892791328796) (lf 9372062969021915398174) (lf 558479892791328796) (lf 558479892791328796)) (node (lf 9371950412022486253726) (lf 13288529990) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 1148553160883421374)) (node (node (lf 11208532131) (lf 86871082860574) (lf 11208532131) (lf 11208532131)) (node (lf 1728707) (lf 123156845822024) (lf 1728707) (lf 1728707)) (node (lf 16711983273) (lf 107761266884616) (lf 16711983273) (lf 16711983273)) (lf 3490121))) (node (node (node (lf 11074183301) (lf 878294296783290396) (lf 11074183301) (lf 11074183301)) (node (lf 130854635823270) (lf 7084360455804573614104) (lf 130854635823270) (lf 130854635823270)) (node (lf 61579094270030) (lf 954868679756546112) (lf 61579094270030) (lf 61579094270030)) (node (lf 8657969263) (lf 7231970434992514236436) (lf 8657969263) (lf 8657969263))) (node (node (lf 1812127763) (lf 1080971124630487086) (lf 1812127763) (lf 1812127763)) (node (lf 3825639465) (lf 8486340029205837201436) (lf 3825639465) (lf 3825639465)) (node (lf 745555) (lf 9372081032898448162936) (lf 745555) (lf 745555)) (node (lf 1693423836756623416) (lf 7674737337554715590692) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 828746454143238280) (lf 1035951072684589152) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 139101174472861) (lf 783718698971414568) (lf 139101174472861) (lf 139101174472861)) (node (lf 15504007331) (lf 1466496) (lf 15504007331) (lf 15504007331)) (lf 70926889394241)) (node (node (lf 99517413531813) (lf 123156846215264) (lf 99517413531813) (lf 99517413531813)) (node (lf 3173191301036161646598) (lf 1135030262943416416) (lf 3173191301036161646598) (lf 3173191301036161646598)) (node (lf 876643) (lf 8781541966586139164680) (lf 876643) (lf 876643)) (lf 3506533))) (node (node (node (lf 10134610055) (lf 1135014318951071772) (lf 10134610055) (lf 10134610055)) (node (lf 417811) (lf 9298167903037351002136) (lf 417811) (lf 417811)) (node (lf 14698586323) (lf 9150593972437638709312) (lf 14698586323) (lf 14698586323)) (node (lf 2023669) (lf 10335813658) (lf 2023669) (lf 2023669))) (node (node (lf 3099287206958400159748) (lf 954870335869190202) (lf 3099287206958400159748) (lf 3099287206958400159748)) (node (lf 12416524441) (lf 8265105201110486532124) (lf 12416524441) (lf 12416524441)) (node (lf 8389304349) (lf 9529876494) (lf 8389304349) (lf 8389304349)) (node (lf 16846250171) (lf 8781713136357328388164) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946378261) (lf 1135039056821846128) (lf 1946378261) (lf 1946378261)) (node (lf 4228341807) (lf 9371954888128416448552) (lf 4228341807) (lf 4228341807)) (node (lf 125909316706469) (lf 936856486645727300) (lf 125909316706469) (lf 125909316706469)) (lf 3359007)) (node (node (lf 3154452519) (lf 105562780532800) (lf 3154452519) (lf 3154452519)) (node (lf 745551) (lf 9150449847353957941294) (lf 745551) (lf 745551)) (node (lf 139104396091627) (lf 7674539167076483022862) (lf 139104396091627) (lf 139104396091627)) (lf 3506553)))) (node (node (node (node (lf 548871) (lf 105562781081664) (lf 548871) (lf 548871)) (node (lf 11342766245) (lf 1135039057157390448) (lf 11342766245) (lf 11342766245)) (node (lf 14027432133) (lf 7822284277342989189172) (lf 14027432133) (lf 14027432133)) (node (lf 69826572574823) (lf 7674737325460087685134) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 756683911430455428) (lf 1008913530189774888) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 9002857885867424759972) (lf 9297915703657241051164) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 1144039658134208584) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 129754989428796) (lf 8389566549) (lf 8389566549))) (node (node (lf 5838675991) (lf 1135012668542779456) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026805) (lf 6862999530218191224862) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202833862863) (lf 738675004706947098) (lf 140202833862863) (lf 140202833862863)) (lf 70927023726687)) (node (node (lf 122608365592731) (lf 711654512695427100) (lf 122608365592731) (lf 122608365592731)) (node (lf 8657575997) (lf 1144013272942362676) (lf 8657575997) (lf 8657575997)) (node (lf 16040911015) (lf 8190993954647226564616) (lf 16040911015) (lf 16040911015)) (lf 3391803))) (node (node (node (lf 7158066364012550996100) (lf 878304192119652376) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129754989961380) (lf 954857689203769368) (lf 129754989961380) (lf 129754989961380)) (node (lf 16040730831) (lf 9150449853951027707962) (lf 16040730831) (lf 16040730831)) (node (lf 140203773255855) (lf 7305604288900155785236) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 7600770206283894702214) (lf 136352529481848) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1564851) (lf 8264925057125391384604) (lf 1564851) (lf 1564851)) (node (lf 16711950549) (lf 9372026971011221946454) (lf 16711950549) (lf 16711950549)) (node (lf 991351) (lf 130855843250256) (lf 991351) (lf 991351))) (node (node (lf 1261021641035644936) (lf 1035944475614822484) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106115557187741) (lf 864785697729937448) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010329681) (lf 13959618640) (lf 70925010329681) (lf 70925010329681)) (lf 70927023841345)) (node (node (lf 55528894275619) (lf 864783497096069160) (lf 55528894275619) (lf 55528894275619)) (node (lf 378341955748773892) (lf 139649520484424) (lf 378341955748773892) (lf 378341955748773892)) (node (lf 131956832239784) (lf 129751499767816) (lf 131956832239784) (lf 131956832239784)) (lf 3359063))) (node (node (node (lf 1105927) (lf 878297595318222876) (lf 1105927) (lf 1105927)) (node (lf 4362461225) (lf 9150422813661565763608) (lf 4362461225) (lf 4362461225)) (node (lf 132506252353741) (lf 1080969471201968192) (lf 132506252353741) (lf 132506252353741)) (node (lf 8657969233) (lf 7674728321559367811092) (lf 8657969233) (lf 8657969233))) (node (node (lf 10403111059) (lf 878304193998700596) (lf 10403111059) (lf 10403111059)) (node (lf 4362543129) (lf 7822284264148849655836) (lf 4362543129) (lf 4362543129)) (node (lf 8255168603) (lf 12013600776) (lf 8255168603) (lf 8255168603)) (node (lf 2056315) (lf 936838891037130788) (lf 2056315) (lf 2056315))) (node (node (lf 405355854179819538) (lf 1144037463741677664) (lf 405355854179819538) (lf 405355854179819538)) (node (lf 139100905906333) (lf 8265006128515753967656) (lf 139100905906333) (lf 139100905906333)) (node (lf 59930162520101) (lf 1112496871106445348) (lf 59930162520101) (lf 59930162520101)) (lf 70926084087873)) (node (node (lf 125905424130181) (lf 139649520631934) (lf 125905424130181) (lf 125905424130181)) (node (lf 1035945575865442498) (lf 1117024660526923888) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846266603) (lf 8781587002582412951560) (lf 16846266603) (lf 16846266603)) (lf 3457383))) (node (node (node (lf 13356032135) (lf 878307491057238046) (lf 13356032135) (lf 13356032135)) (node (lf 1466515) (lf 9372026936926361485336) (lf 1466515) (lf 1466515)) (node (lf 14698569875) (lf 9150611986836148224064) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 8191237158922709663770) (lf 2007219) (lf 2007219))) (node (node (lf 99516339626131) (lf 1035935129162006586) (lf 99516339626131) (lf 99516339626131)) (node (lf 1531963) (lf 9298167905236374257692) (lf 1531963) (lf 1531963)) (node (lf 68175761408028) (lf 882803942785318926) (lf 68175761408028) (lf 68175761408028)) (node (lf 8389615725) (lf 8707800060372300988486) (lf 8389615725) (lf 8389615725))) (node (node (lf 499741) (lf 1135043458626453624) (lf 499741) (lf 499741)) (node (lf 8523341871) (lf 9298275998224501112872) (lf 8523341871) (lf 8523341871)) (node (lf 16443547845) (lf 1112503470458011718) (lf 16443547845) (lf 16443547845)) (lf 3375401)) (node (node (lf 11745435815) (lf 1135012668878323776) (lf 11745435815) (lf 11745435815)) (node (lf 58280156708930) (lf 1035923578652524590) (lf 58280156708930) (lf 58280156708930)) (node (lf 139104396091621) (lf 103363622961166) (lf 139104396091621) (lf 139104396091621)) (lf 3539325)))) (node (node (node (node (lf 1138821) (lf 123158389719136) (lf 1138821) (lf 1138821)) (node (lf 11342749833) (lf 1144052853481914492) (lf 11342749833) (lf 11342749833)) (node (lf 5436465223) (lf 1080962874132201524) (lf 5436465223) (lf 5436465223)) (node (lf 4649083970763082219598) (lf 891790800135438350) (lf 4649083970763082219598) (lf 4649083970763082219598))) (node (node (lf 1171595) (lf 1116999921246863400) (lf 1171595) (lf 1171595)) (node (lf 466967) (lf 837764099160358940) (lf 466967) (lf 466967)) (node (lf 14967038163) (lf 1135039055815114824) (lf 14967038163) (lf 14967038163)) (node (lf 7852433461) (lf 114362363281476) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268893319) (lf 117660831105096) (lf 10268893319) (lf 10268893319)) (node (lf 68723570860085) (lf 1080950779504295966) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699612319) (lf 12616958003) (lf 140202699612319) (lf 140202699612319)) (lf 115457138711704186634616894)) (node (node (lf 999886538786652302) (lf 864776900026302492) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115624304824) (lf 1135009372222488634) (lf 106115624304824) (lf 106115624304824)) (node (lf 16175128805) (lf 7305577260705321746440) (lf 16175128805) (lf 16175128805)) (lf 3408193))) (node (node (node (lf 172037) (lf 1008913529116033048) (lf 172037) (lf 172037)) (node (lf 3154436111) (lf 1080958478770372632) (lf 3154436111) (lf 3154436111)) (node (lf 13893165199) (lf 9150548933142830039098) (lf 13893165199) (lf 13893165199)) (node (lf 9372026984762365821102) (lf 103364025614356) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 114908697059465) (lf 878304193596047406) (lf 114908697059465) (lf 114908697059465)) (node (lf 1564823) (lf 6862999529118679597084) (lf 1564823) (lf 1564823)) (node (lf 136354475983060) (lf 9372026976508780085344) (lf 136354475983060) (lf 136354475983060)) (node (lf 2040055) (lf 14899216478) (lf 2040055) (lf 2040055))) (node (node (lf 1261038683667202056) (lf 1144030866671910996) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 103916399599773) (lf 1008900885806055464) (lf 103916399599773) (lf 103916399599773)) (node (lf 15101313232) (lf 16577708126) (lf 15101313232) (lf 15101313232)) (lf 70927023743073)) (node (node (lf 450381955452911620) (lf 1116985076229275688) (lf 450381955452911620) (lf 450381955452911620)) (node (lf 1026937276964839618) (lf 1117009267364134996) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1925227) (lf 7674584199774221926408) (lf 1925227) (lf 1925227)) (lf 3490135))) (node (node (node (lf 4764803079) (lf 878307490923020316) (lf 4764803079) (lf 4764803079)) (node (lf 4295344168) (lf 8265006119719660945432) (lf 4295344168) (lf 4295344168)) (node (lf 1080987069898670284) (lf 8265096213702441074752) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16175177937) (lf 90170288537626) (lf 16175177937) (lf 16175177937))) (node (node (lf 29138736029715) (lf 1008913530995081268) (lf 29138736029715) (lf 29138736029715)) (node (lf 8120639513) (lf 8486367050803601473564) (lf 8120639513) (lf 8120639513)) (node (lf 14967070875) (lf 1112496869227397128) (lf 14967070875) (lf 14967070875)) (node (lf 8523833403) (lf 8781532987974186729532) (lf 8523833403) (lf 8523833403))) (node (node (lf 120409073901723) (lf 1135032463510175844) (lf 120409073901723) (lf 120409073901723)) (node (lf 9298023808194401632412) (lf 9371810772940340330536) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13134604257418382426148) (lf 999889285216452644) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3383707)) (node (node (lf 125906229436549) (lf 1035923581471342638) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466157489704943750) (lf 1144050656337707128) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 8781713103371979554824) (lf 1941613) (lf 1941613)) (lf 3391859))) (node (node (node (lf 40134926082057) (lf 1026927928028200990) (lf 40134926082057) (lf 40134926082057)) (node (lf 93091568025198314593337380) (lf 6862900449926877265948) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5704933397) (lf 9150666030031676768320) (lf 5704933397) (lf 5704933397)) (node (lf 2056403) (lf 103365099356196) (lf 2056403) (lf 2056403))) (node (node (lf 117108525703317) (lf 1135014320964337722) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228341787) (lf 9372026939125384740892) (lf 4228341787) (lf 4228341787)) (node (lf 69825498701915) (lf 98415821193230) (lf 69825498701915) (lf 69825498701915)) (node (lf 8389566573) (lf 999907977518104646) (lf 8389566573) (lf 8389566573))) (node (node (lf 103364630364308) (lf 702645114417414168) (lf 103364630364308) (lf 103364630364308)) (node (lf 12953575583) (lf 95669054930990) (lf 12953575583) (lf 12953575583)) (node (lf 130307497435301) (lf 1062963868517138483) (lf 130307497435301) (lf 130307497435301)) (lf 3391797)) (node (node (lf 15503515811) (lf 138548129792072) (lf 15503515811) (lf 15503515811)) (node (lf 1925325) (lf 1144009971320029230) (lf 1925325) (lf 1925325)) (node (lf 132507057627309) (lf 122055320911886) (lf 132507057627309) (lf 132507057627309)) (lf 3441023)))) (node (node (node (node (lf 1138823) (lf 136352529252472) (lf 1138823) (lf 1138823)) (node (lf 3892690978) (lf 8264843990133075312664) (lf 3892690978) (lf 3892690978)) (node (lf 6375989319) (lf 9371954894725486215220) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735787) (lf 8707863079980758712334) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 42884040613894) (lf 107214464712756) (lf 42884040613894) (lf 42884040613894)) (node (lf 516119) (lf 1008900885000749084) (lf 516119) (lf 516119)) (node (lf 14430036119) (lf 1144052852273938504) (lf 14430036119) (lf 14430036119)) (node (lf 16712114357) (lf 13154385988) (lf 16712114357) (lf 16712114357))) (node (node (lf 10671546503) (lf 131954482479176) (lf 10671546503) (lf 10671546503)) (node (lf 68723839311901) (lf 9371954882630858309662) (lf 68723839311901) (lf 68723839311901)) (node (lf 8265145767599913156766) (lf 13154312260) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 140203773386943)) (node (node (lf 1335331) (lf 1080949682140479516) (lf 1335331) (lf 1335331)) (node (lf 565315) (lf 1116998272247857216) (lf 565315) (lf 565315)) (node (lf 16175128745) (lf 8191047997842755108872) (lf 16175128745) (lf 16175128745)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 1116999920173121560) (lf 4630814725) (lf 4630814725)) (node (lf 7449468943) (lf 9150368770466037219352) (lf 7449468943) (lf 7449468943)) (node (lf 1712209) (lf 9298239979323086733370) (lf 1712209) (lf 1712209)) (node (lf 70926084202605) (lf 122055723565076) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 114358941237384) (lf 963877534318641198) (lf 114358941237384) (lf 114358941237384)) (node (lf 2023575) (lf 837755297430192156) (lf 2023575) (lf 2023575)) (node (lf 136354475983000) (lf 9150666049822886068324) (lf 136354475983000) (lf 136354475983000)) (node (lf 2039929) (lf 7305757420083579682852) (lf 2039929) (lf 2039929))) (node (node (lf 101715094446217) (lf 1117010368419266646) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115557138589) (lf 1116987276863143976) (lf 106115557138589) (lf 106115557138589)) (node (lf 15504023779) (lf 16577822828) (lf 15504023779) (lf 15504023779)) (lf 70926889590881)) (node (node (lf 125905424130211) (lf 98967590404148) (lf 125905424130211) (lf 125905424130211)) (node (lf 1630279) (lf 1144031964640034902) (lf 1630279) (lf 1630279)) (node (lf 893035) (lf 8781532959386884407304) (lf 893035) (lf 893035)) (lf 3375461))) (node (node (node (lf 9597689991) (lf 1026927927893983260) (lf 9597689991) (lf 9597689991)) (node (lf 7516717096) (lf 9371810764144247308312) (lf 7516717096) (lf 7516717096)) (node (lf 1080987069898670224) (lf 8265105220901695832128) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1007667) (lf 114359544709146) (lf 1007667) (lf 1007667))) (node (node (lf 46731190542357) (lf 1135014320561684532) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622837) (lf 9371810766343270563868) (lf 16711622837) (lf 16711622837)) (node (lf 8389402715) (lf 936847137911209992) (lf 8389402715) (lf 8389402715)) (node (lf 16980598971) (lf 8781541999571487998020) (lf 16980598971) (lf 16980598971))) (node (node (lf 8043618171440365453450) (lf 1135033563021803622) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362592315) (lf 1144006672785145896) (lf 4362592315) (lf 4362592315)) (node (lf 15906676963) (lf 882808893070671932) (lf 15906676963) (lf 15906676963)) (lf 3408153)) (node (node (lf 8412526037914533249156) (lf 954862086713409588) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120437257) (lf 837765193034842158) (lf 44535120437257) (lf 44535120437257)) (node (lf 68177238007914) (lf 7231790287708884205582) (lf 68177238007914) (lf 68177238007914)) (lf 3408249))) (node (node (node (lf 324281165013917702) (lf 107213927809064) (lf 324281165013917702) (lf 324281165013917702)) (node (lf 103916265447573) (lf 9371657643955939688476) (lf 103916265447573) (lf 103916265447573)) (node (lf 7852433429) (lf 9372062987713613070400) (lf 7852433429) (lf 7852433429)) (node (lf 1728691) (lf 122056797306916) (lf 1728691) (lf 1728691))) (node (node (lf 6641530511650192507012) (lf 963877535526600768) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 138001394393243) (lf 774711505487986718) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825364451415) (lf 12013699092) (lf 69825364451415) (lf 69825364451415)) (node (lf 139104664527037) (lf 8781650092559614853200) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10551816850382935736334) (lf 810731505474502680) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17114325179) (lf 1135002775152721966) (lf 17114325179) (lf 17114325179)) (node (lf 61029808365639) (lf 114361222824016) (lf 61029808365639) (lf 61029808365639)) (lf 3522869)) (node (node (lf 8486285992611741450374) (lf 1144030863249358932) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925327) (lf 9298239972726016966702) (lf 1925327) (lf 1925327)) (node (lf 9298240007368016167084) (lf 7231862345302922264590) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 92368640958504))))) (node (node (node (node (node (lf 286725) (lf 95667175841838) (lf 286725) (lf 286725)) (node (lf 3825541129) (lf 1144037460319125600) (lf 3825541129) (lf 3825541129)) (node (lf 1794187) (lf 9150422829054728552500) (lf 1794187) (lf 1794187)) (node (lf 1957999) (lf 8191237152325639897102) (lf 1957999) (lf 1957999))) (node (node (lf 92918464454789) (lf 107213658587176) (lf 92918464454789) (lf 92918464454789)) (node (lf 134702859460757) (lf 756690504137375772) (lf 134702859460757) (lf 134702859460757)) (node (lf 14295802005) (lf 1117015860944044104) (lf 14295802005) (lf 14295802005)) (node (lf 8121131093) (lf 108864268189756) (lf 8121131093) (lf 8121131093))) (node (node (lf 7822230220957885309060) (lf 1080971125838446656) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1126003273486450842) (lf 1008900885134966814) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202833862875) (lf 12013748250) (lf 140202833862875) (lf 140202833862875)) (node (lf 1139548161054703804) (lf 1071986462277091436) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 122606218076311) (lf 1116976280136253464) (lf 122606218076311) (lf 122606218076311)) (node (lf 1581121) (lf 963869287847215156) (lf 1581121) (lf 1581121)) (node (lf 16040911075) (lf 7231763262812585050120) (lf 16040911075) (lf 16040911075)) (lf 3506487))) (node (node (node (lf 1335443) (lf 107213927677976) (lf 1335443) (lf 1335443)) (node (lf 12617883812) (lf 810742501127651352) (lf 12617883812) (lf 12617883812)) (node (lf 7449731087) (lf 9372080995515052818484) (lf 7449731087) (lf 7449731087)) (node (lf 140203773485287) (lf 1071934785230585870) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 113810124972175) (lf 123158389948512) (lf 113810124972175) (lf 113810124972175)) (node (lf 1515687) (lf 1144008873822109724) (lf 1515687) (lf 1515687)) (node (lf 16711950551) (lf 9372026969911710318676) (lf 16711950551) (lf 16711950551)) (node (lf 16443547829) (lf 13288603718) (lf 16443547829) (lf 16443547829))) (node (node (lf 13745439023113) (lf 963886881576763476) (lf 13745439023113) (lf 13745439023113)) (node (lf 558481542260097052) (lf 783720904437121064) (lf 558481542260097052) (lf 558481542260097052)) (node (lf 1843297) (lf 16577511494) (lf 1843297) (lf 1843297)) (lf 70927023841401)) (node (node (lf 15235063971) (lf 94569275457576) (lf 15235063971) (lf 15235063971)) (node (lf 1859779) (lf 125355869110344) (lf 1859779) (lf 1859779)) (node (lf 16712081577) (lf 108860778528776) (lf 16712081577) (lf 16712081577)) (lf 3375445))) (node (node (node (lf 13221666949) (lf 94568470110236) (lf 13221666949) (lf 13221666949)) (node (lf 130853629116558) (lf 7822257240352062128152) (lf 130853629116558) (lf 130853629116558)) (node (lf 61579094270024) (lf 1008911876090298432) (lf 61579094270024) (lf 61579094270024)) (node (lf 7584211025) (lf 7305757411287486660628) (lf 7584211025) (lf 7584211025))) (node (node (lf 10134659219) (lf 1116999921649516590) (lf 10134659219) (lf 10134659219)) (node (lf 3825639449) (lf 9150422815860589019164) (lf 3825639449) (lf 3825639449)) (node (lf 1007707) (lf 806222407751811080) (lf 1007707) (lf 1007707)) (node (lf 2040053) (lf 8707755005684329529380) (lf 2040053) (lf 2040053))) (node (node (lf 1269787) (lf 1080987068958376032) (lf 1269787) (lf 1269787)) (node (lf 103915996946589) (lf 6862999535715749363752) (lf 103915996946589) (lf 103915996946589)) (node (lf 8634112179769926238370) (lf 1048695) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70926621089889)) (node (node (lf 95119098552453) (lf 131952939237488) (lf 95119098552453) (lf 95119098552453)) (node (lf 3763487111394867298310) (lf 1144037462198173792) (lf 3763487111394867298310) (lf 3763487111394867298310)) (node (lf 1007723) (lf 891787501600555016) (lf 1007723) (lf 1007723)) (lf 3539301))) (node (node (node (lf 11208351879) (lf 1144021518205829148) (lf 11208351879) (lf 11208351879)) (node (lf 1482931) (lf 9371954879332323426328) (lf 1482931) (lf 1482931)) (node (lf 14295916691) (lf 9298167925027583557696) (lf 14295916691) (lf 14295916691)) (node (lf 2056437) (lf 7674584209669826576410) (lf 2056437) (lf 2056437))) (node (node (lf 3099287206958601510916) (lf 963877535123947578) (lf 3099287206958601510916) (lf 3099287206958601510916)) (node (lf 16711622825) (lf 9371909845535072895004) (lf 16711622825) (lf 16711622825)) (node (lf 68176164110420) (lf 12013649934) (lf 68176164110420) (lf 68176164110420)) (node (lf 16846119099) (lf 1062957272789778500) (lf 16846119099) (lf 16846119099))) (node (node (lf 237595) (lf 1135039060579942512) (lf 237595) (lf 237595)) (node (lf 4228341791) (lf 9150666016837537234984) (lf 4228341791) (lf 4228341791)) (node (lf 16443613413) (lf 1071964475467087940) (lf 16443613413) (lf 16443613413)) (lf 3408159)) (node (node (lf 6912548903) (lf 1008911879311720512) (lf 6912548903) (lf 6912548903)) (node (lf 876623) (lf 9298023799943902789678) (lf 876623) (lf 876623)) (node (lf 132507057873069) (lf 8191048001141289992206) (lf 132507057873069) (lf 132507057873069)) (lf 3539321)))) (node (node (node (node (lf 548899) (lf 107215269789760) (lf 548899) (lf 548899)) (node (lf 11342766217) (lf 1144046256412147824) (lf 11342766217) (lf 11342766217)) (node (lf 15906513101) (lf 8855301945472603127860) (lf 15906513101) (lf 15906513101)) (node (lf 62129856897071) (lf 8191246159524894654478) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 756688309476966532) (lf 1026927928699289640) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 9002857885867424759956) (lf 9371702679952213475356) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248672278) (lf 1080990361923141704) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389566517) (lf 130854501072956) (lf 8389566517) (lf 8389566517))) (node (node (lf 5838725143) (lf 1135014321366990912) (lf 5838725143) (lf 5838725143)) (node (lf 35738222026781) (lf 9150422816960100646942) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202833862815) (lf 846775146571595802) (lf 140202833862815) (lf 140202833862815)) (lf 70927023726655)) (node (node (lf 122606218043535) (lf 756690508969213980) (lf 122606218043535) (lf 122606218043535)) (node (lf 11806492703664705601592) (lf 864793394579767354) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15503777959) (lf 8707502788712033533960) (lf 15503777959) (lf 15503777959)) (lf 3440955))) (node (node (node (lf 73733) (lf 878307490654584856) (lf 73733) (lf 73733)) (node (lf 1433647) (lf 963864888458526744) (lf 1433647) (lf 1433647)) (node (lf 14027448463) (lf 9371810782835944980538) (lf 14027448463) (lf 14027448463)) (node (lf 9372026984762366017742) (lf 7674539170375017906196) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7600842263877932630150) (lf 138551552737404) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466535) (lf 8855220867485170778140) (lf 1466535) (lf 1466535)) (node (lf 15101239449) (lf 9371972933313251541088) (lf 15101239449) (lf 15101239449)) (node (lf 1040503) (lf 13959692368) (lf 1040503) (lf 1040503))) (node (node (lf 1261038683667218452) (lf 1080980471888609364) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 139101174472891) (lf 94569274867752) (lf 139101174472891) (lf 139101174472891)) (node (lf 8657838161) (lf 16577593424) (lf 8657838161) (lf 8657838161)) (lf 70927023808625)) (node (node (lf 55528894308389) (lf 92368640999464) (lf 55528894308389) (lf 55528894308389)) (node (lf 450399549786701828) (lf 963886880033259604) (lf 450399549786701828) (lf 450399549786701828)) (node (lf 136354878750888) (lf 130851011411976) (lf 136354878750888) (lf 136354878750888)) (lf 3408215))) (node (node (node (lf 1006706695) (lf 878300893853155356) (lf 1006706695) (lf 1006706695)) (node (lf 7583686697) (lf 9297996766251510611992) (lf 7583686697) (lf 7583686697)) (node (lf 123709085556881) (lf 1116998268757803072) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194349) (lf 8191291198819703324692) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161240211) (lf 878307492533633076) (lf 14161240211) (lf 14161240211)) (node (lf 8120705081) (lf 7896071240443822080028) (lf 8120705081) (lf 8120705081)) (node (lf 6376087579) (lf 9127780360) (lf 6376087579) (lf 6376087579)) (node (lf 8523849851) (lf 999889285820432420) (lf 8523849851) (lf 8523849851))) (node (node (lf 87421711769747) (lf 1035953271707844708) (lf 87421711769747) (lf 87421711769747)) (node (lf 7084401006900703232156) (lf 8855301938875533361192) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 64328745918533) (lf 936838887815667748) (lf 64328745918533) (lf 64328745918533)) (lf 3416479)) (node (node (lf 99517413499013) (lf 810743600102408238) (lf 99517413499013) (lf 99517413499013)) (node (lf 963883583311200390) (lf 1135039059036438640) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943843) (lf 936823497874341896) (lf 16040943843) (lf 16040943843)) (lf 3539303))) (node (node (node (lf 1122313) (lf 954870333990141982) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 9298275989428408090648) (lf 1482805) (lf 1482805)) (node (lf 8043744303020015894674) (lf 9298185939426093072448) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056439) (lf 8191246166121964421146) (lf 2056439) (lf 2056439))) (node (node (lf 117108525670547) (lf 1080971125435793466) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228358203) (lf 9371954881531346681884) (lf 4228358203) (lf 4228358203)) (node (lf 68176164061212) (lf 891811142040076302) (lf 68176164061212) (lf 68176164061212)) (node (lf 8658067573) (lf 8781587036667273412678) (lf 8658067573) (lf 8658067573))) (node (node (lf 103914386186389) (lf 1144050657881211000) (lf 103914386186389) (lf 103914386186389)) (node (lf 8523341855) (lf 9372062974519473537064) (lf 8523341855) (lf 8523341855)) (node (lf 16443547813) (lf 999907975236206643) (lf 16443547813) (lf 16443547813)) (lf 3457321)) (node (node (lf 11342766215) (lf 1144019868133081152) (lf 11342766215) (lf 11342766215)) (node (lf 1695949) (lf 1080959575597318190) (lf 1695949) (lf 1695949)) (node (lf 132507057823917) (lf 107761669537806) (lf 132507057823917) (lf 132507057823917)) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 125357412974692) (lf 1204357) (lf 1204357)) (node (lf 12416524425) (lf 774704908015468568) (lf 12416524425) (lf 12416524425)) (node (lf 6376005711) (lf 1144013269854912564) (lf 6376005711) (lf 6376005711)) (node (lf 4649083970763082219566) (lf 8191291195521168441358) (lf 4649083970763082219566) (lf 4649083970763082219566))) (node (node (lf 1269899) (lf 1135014319756378152) (lf 1269899) (lf 1269899)) (node (lf 516147) (lf 864785696924631068) (lf 516147) (lf 516147)) (node (lf 14430134471) (lf 1144046255204073544) (lf 14430134471) (lf 14430134471)) (node (lf 16980582645) (lf 122058944790596) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429659287) (lf 123158389325896) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860061) (lf 1144001175227007006) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699579551) (lf 12617932860) (lf 140202699579551) (lf 140202699579551)) (lf 115457101795695841518534718)) (node (node (lf 999903581552459926) (lf 85771571232796) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953567420) (lf 105564659580992) (lf 12953567420) (lf 12953567420)) (node (lf 16711999717) (lf 8191020976244990836744) (lf 16711999717) (lf 16711999717)) (lf 3440961))) (node (node (node (lf 303109) (lf 1026927927625547800) (lf 303109) (lf 303109)) (node (lf 7449468967) (lf 1116987275789402136) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 9150593969139103825978) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762097385646) (lf 107762072190996) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 9731948680) (lf 878307492130979886) (lf 9731948680) (lf 9731948680)) (node (lf 2023615) (lf 7084360458003596869660) (lf 2023615) (lf 2023615)) (node (lf 123159665344664) (lf 9298276029010826690656) (lf 123159665344664) (lf 123159665344664)) (node (lf 2089207) (lf 130857722298476) (lf 2089207) (lf 2089207))) (node (node (lf 84122774184073) (lf 1008923977362178134) (lf 84122774184073) (lf 84122774184073)) (node (lf 139100906021037) (lf 1026915284315570216) (lf 139100906021037) (lf 139100906021037)) (node (lf 1859683) (lf 15838576691) (lf 1859683) (lf 1859683)) (lf 70927023743041)) (node (node (lf 450388552522678276) (lf 1134999474738790440) (lf 450388552522678276) (lf 450388552522678276)) (node (lf 954875284410613892) (lf 1135023665873649748) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449976939) (lf 7305793433487435923464) (lf 7449976939) (lf 7449976939)) (lf 3539287))) (node (node (node (lf 1543626759) (lf 954870333855924252) (lf 1543626759) (lf 1543626759)) (node (lf 61576946499624) (lf 8855301930079440338968) (lf 61576946499624) (lf 61576946499624)) (node (lf 1008921229322190992) (lf 8855392024062220468288) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 132507124990160) (lf 103364428267546) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 46730922074131) (lf 1026927929504596020) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953526453) (lf 8855301932278463594524) (lf 12953526453) (lf 12953526453)) (node (lf 14698569883) (lf 891787497708085256) (lf 14698569883) (lf 14698569883)) (node (lf 17114833147) (lf 7674737355146901635140) (lf 17114833147) (lf 17114833147))) (node (node (lf 6862900449933387776138) (lf 1144039662764933220) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9298010295745849426076) (lf 1008898681950765096) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13134568224772871192612) (lf 1071946878650048548) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3424519)) (node (node (lf 6641602578041397330052) (lf 1080959577745129518) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120453701) (lf 1144052855360962684) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792478821) (lf 1062924287440945160) (lf 68726792478821) (lf 68726792478821)) (lf 3473779))) (node (node (node (lf 180157179838382084) (lf 1116999920575774750) (lf 180157179838382084) (lf 180157179838382084)) (node (lf 93091568025198314593337364) (lf 7084261378811794538524) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 46734814781461) (lf 9298239982621621616704) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056371) (lf 107763145932836) (lf 2056371) (lf 2056371))) (node (node (lf 99516071190661) (lf 1144021520219095098) (lf 99516071190661) (lf 99516071190661)) (node (lf 8254873627) (lf 9298275991627431346204) (lf 8254873627) (lf 8254873627)) (node (lf 69825498701911) (lf 78073916481550) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389500989) (lf 8781713137456840015942) (lf 8389500989) (lf 8389500989))) (node (node (lf 12617752724) (lf 756688309945958424) (lf 12617752724) (lf 12617752724)) (node (lf 17114341567) (lf 954858790057574446) (lf 17114341567) (lf 17114341567)) (node (lf 134705543946405) (lf 1062963873282097232) (lf 134705543946405) (lf 134705543946405)) (lf 3424565)) (node (node (lf 11745419399) (lf 139647641436232) (lf 11745419399) (lf 11745419399)) (node (lf 1679499) (lf 8412670156396781273134) (lf 1679499) (lf 1679499)) (node (lf 139104127590573) (lf 129751902421006) (lf 139104127590573) (lf 139104127590573)) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 138551552508028) (lf 1204359) (lf 1204359)) (node (lf 7113916450) (lf 8855139800492854706200) (lf 7113916450) (lf 7113916450)) (node (lf 7449731143) (lf 9150666023434607001652) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735783) (lf 8781650056275731136526) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 42884040736783) (lf 107214867365946) (lf 42884040736783) (lf 42884040736783)) (node (lf 319511) (lf 1026915283510263836) (lf 319511) (lf 319511)) (node (lf 9076798001593970114710) (lf 8855446078252865290324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549861) (lf 114362497499206) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429708439) (lf 136352529055816) (lf 14429708439) (lf 14429708439)) (node (lf 68723570810909) (lf 9298239963929923944478) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918371161194654) (lf 16577495108) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 1148555360443678942)) (node (node (lf 2617548835) (lf 1116978479159509020) (lf 2617548835) (lf 2617548835)) (node (lf 581699) (lf 1135012670757371968) (lf 581699) (lf 581699)) (node (lf 16711999657) (lf 8707556831907562078216) (lf 16711999657) (lf 16711999657)) (lf 3375433))) (node (node (node (lf 10000343173) (lf 1135014318682636312) (lf 10000343173) (lf 10000343173)) (node (lf 131403384938639) (lf 9297942723055982067736) (lf 131403384938639) (lf 131403384938639)) (node (lf 504455940260085832) (lf 9372026955618059157562) (lf 504455940260085832) (lf 504455940260085832)) (node (lf 62129856946257) (lf 129752305074196) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13959831688) (lf 1008913530592428078) (lf 13959831688) (lf 13959831688)) (node (lf 9076653869361316282518) (lf 7896044218846057807900) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 136354475966616) (lf 9298276037806919712880) (lf 136354475966616) (lf 136354475966616)) (node (lf 1693423836756623476) (lf 7305793448880598712356) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10268876937) (lf 1135024766928781398) (lf 10268876937) (lf 10268876937)) (node (lf 139101174472885) (lf 1135001675372658728) (lf 139101174472885) (lf 139101174472885)) (node (lf 15772459235) (lf 15972810803) (lf 15772459235) (lf 15772459235)) (lf 70926889590849)) (node (node (lf 99517413499043) (lf 105564660170816) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687899719) (lf 1035951071141085280) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449960547) (lf 7674737322161552801800) (lf 7449960547) (lf 7449960547)) (lf 3391845))) (node (node (node (lf 10134560903) (lf 1035935127148740636) (lf 10134560903) (lf 10134560903)) (node (lf 434227) (lf 1143997876692123672) (lf 434227) (lf 434227)) (node (lf 1080987069898653840) (lf 9298122889031309770816) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 811091) (lf 122056126218266) (lf 811091) (lf 811091))) (node (node (lf 46732801155093) (lf 1144021519816441908) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526441) (lf 1080949679992668188) (lf 12953526441) (lf 12953526441)) (node (lf 8389402709) (lf 936823497270362120) (lf 8389402709) (lf 8389402709)) (node (lf 17114816747) (lf 891820486949388356) (lf 17114816747) (lf 17114816747))) (node (node (lf 8043618172539877081226) (lf 1144040762276560998) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362592303) (lf 8855446054063609479208) (lf 4362592303) (lf 4362592303)) (node (lf 15369789637) (lf 891820483057057843) (lf 15369789637) (lf 15369789637)) (lf 3424537)) (node (node (lf 8412526040113556504708) (lf 1135006071808557108) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1477224663142154308) (lf 9150422825756193669166) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 68177036656740) (lf 8707529813608332689422) (lf 68177036656740) (lf 68177036656740)) (lf 3424633))) (node (node (node (lf 324281165013917700) (lf 878297596123529256) (lf 324281165013917700) (lf 324281165013917700)) (node (lf 101716973625493) (lf 774711505353768988) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308434414017740820) (lf 9372081002112122585152) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9224480056518695862450) (lf 129753378816036) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7822122132367603810436) (lf 1008913531800387648) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 138001528610971) (lf 756691603649003550) (lf 138001528610971) (lf 138001528610971)) (node (lf 69825364418591) (lf 882803943187972116) (lf 69825364418591) (lf 69825364418591)) (node (lf 139105000128748) (lf 999913475076243536) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 10551960982613777399830) (lf 864774701003046936) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819226783) (lf 837768498280611892) (lf 12819226783) (lf 12819226783)) (node (lf 13208400242012121219142) (lf 135805524770924) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359031)) (node (node (lf 1384489) (lf 1026943870007279712) (lf 1384489) (lf 1384489)) (node (lf 1695883) (lf 9372062977818008420398) (lf 1695883) (lf 1695883)) (node (lf 8855504637150434525356) (lf 8191093037137563779086) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 107213659177000))))) (node (node (node (node (node (lf 155655) (lf 107214061830190) (lf 155655) (lf 155655)) (node (lf 10920724715757726105608) (lf 1135032460087623780) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1925259) (lf 9297996781644673400884) (lf 1925259) (lf 1925259)) (node (lf 62129856929895) (lf 8707745986390446866446) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 92919001391241) (lf 954870334661230632) (lf 92919001391241) (lf 92919001391241)) (node (lf 134702322458773) (lf 8264898035527627112476) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443416725) (lf 1135030259721961544) (lf 16443416725) (lf 16443416725)) (node (lf 8121131061) (lf 114361826410556) (lf 8121131061) (lf 8121131061))) (node (node (lf 1237015) (lf 1116998270033264704) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078618) (lf 1135001674701570078) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202833862871) (lf 10335739930) (lf 140202833862871) (lf 140202833862871)) (lf 139104597409980)) (node (node (lf 105014032031887) (lf 1134990678645768216) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592317) (lf 1116991675178090548) (lf 4362592317) (lf 4362592317)) (node (lf 15504007367) (lf 7305550239107557474312) (lf 15504007367) (lf 15504007367)) (lf 3522871))) (node (node (node (lf 1597587) (lf 878297595049787416) (lf 1597587) (lf 1597587)) (node (lf 15839109284) (lf 837764098891923480) (lf 15839109284) (lf 15839109284)) (node (lf 14027448519) (lf 864793387868880954) (lf 14027448519) (lf 14027448519)) (node (lf 140203773485231) (lf 84672327663636) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 96217938911367) (lf 125357413204068) (lf 96217938911367) (lf 96217938911367)) (node (lf 1515671) (lf 6862972507520915324956) (lf 1515671) (lf 1515671)) (node (lf 15101255833) (lf 9372081013107238862932) (lf 15101255833) (lf 15101255833)) (node (lf 16443416757) (lf 122059750096976) (lf 16443416757) (lf 16443416757))) (node (node (lf 31337759285257) (lf 1008922877850550356) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115557187765) (lf 810742502201393192) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510338129) (lf 13959299123) (lf 6510338129) (lf 6510338129)) (lf 70927023841393)) (node (node (lf 1017911383462019235) (lf 783718703803252776) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1613893) (lf 131952938975304) (lf 1613893) (lf 1613893)) (node (lf 136355549855972) (lf 114358336749576) (lf 136355549855972) (lf 136355549855972)) (lf 3391829))) (node (node (node (lf 13221798021) (lf 94568469520412) (lf 13221798021) (lf 13221798021)) (node (lf 130854635823246) (lf 8264979098121896673304) (lf 130854635823246) (lf 130854635823246)) (node (lf 132506252353743) (lf 1026926274868215872) (lf 132506252353743) (lf 132506252353743)) (node (lf 8657969261) (lf 8781496937186935144468) (lf 8657969261) (lf 8657969261))) (node (node (lf 10403094675) (lf 1135014320159031342) (lf 10403094675) (lf 10403094675)) (node (lf 8120639541) (lf 9297996768450533867548) (lf 8120639541) (lf 8120639541)) (node (lf 745499) (lf 693629112828510216) (lf 745499) (lf 745499)) (node (lf 16712114361) (lf 8707800041680603316260) (lf 16712114361) (lf 16712114361))) (node (node (lf 32437673631771) (lf 1117015865977405536) (lf 32437673631771) (lf 32437673631771)) (node (lf 139100905971885) (lf 837761894499958824) (lf 139100905971885) (lf 139100905971885)) (node (lf 1876069) (lf 2023552) (lf 1876069) (lf 1876069)) (lf 70926621089857)) (node (node (lf 125905692598437) (lf 136350985748600) (lf 125905692598437) (lf 125905692598437)) (node (lf 3763523140191886262278) (lf 1144039661221429348) (lf 3763523140191886262278) (lf 3763523140191886262278)) (node (lf 16040960235) (lf 8191291192222633558024) (lf 16040960235) (lf 16040960235)) (lf 3359079))) (node (node (node (lf 13355835527) (lf 878294296917508126) (lf 13355835527) (lf 13355835527)) (node (lf 1532083) (lf 9150666008041444212760) (lf 1532083) (lf 1532083)) (node (lf 14698602707) (lf 9371954901322555981888) (lf 14698602707) (lf 14698602707)) (node (lf 2007267) (lf 7305793443383040573466) (lf 2007267) (lf 2007267))) (node (node (lf 86321931657363) (lf 1008913531397734458) (lf 86321931657363) (lf 86321931657363)) (node (lf 16711622809) (lf 8855446047466539712540) (lf 16711622809) (lf 16711622809)) (node (lf 52782598619164) (lf 9530433550) (lf 52782598619164) (lf 52782598619164)) (node (lf 9372081034554964132026) (lf 1071964472044535876) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 4093878299) (lf 1144046259834699888) (lf 4093878299) (lf 4093878299)) (node (lf 8523341883) (lf 9298239969427482083368) (lf 8523341883) (lf 8523341883)) (node (lf 15906676933) (lf 1112519962998456388) (lf 15906676933) (lf 15906676933)) (lf 3440927)) (node (node (lf 6912598055) (lf 1080969473349779520) (lf 6912598055) (lf 6912598055)) (node (lf 745539) (lf 1008901980485648430) (lf 745539) (lf 745539)) (node (lf 139104127639781) (lf 8781343811501069385742) (lf 139104127639781) (lf 139104127639781)) (lf 3391869)))) (node (node (node (node (lf 297256268312133636) (lf 13087408200) (lf 297256268312133636) (lf 297256268312133636)) (node (lf 101716168319113) (lf 1135043455203901560) (lf 101716168319113) (lf 101716168319113)) (node (lf 15906480325) (lf 9150449850652492824628) (lf 15906480325) (lf 15906480325)) (node (lf 69826572574767) (lf 8707754993589701623822) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 756688309946753158) (lf 1035935127954047016) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 9002839869819446395028) (lf 783720903631814684) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419007622332438) (lf 1144040757645852744) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7852564565) (lf 12617515068) (lf 7852564565) (lf 7852564565))) (node (node (lf 10268893331) (lf 1144021520621748288) (lf 10268893331) (lf 10268893331)) (node (lf 68723839311931) (lf 9297996769550045495326) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202699612375) (lf 11006271524) (lf 140202699612375) (lf 140202699612375)) (lf 70927023595583)) (node (node (lf 122608365592719) (lf 94568470151196) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115624304824) (lf 954865387127341114) (lf 106115624304824) (lf 106115624304824)) (node (lf 131407143297191) (lf 8781289765007005958152) (lf 131407143297191) (lf 131407143297191)) (lf 3506491))) (node (node (node (lf 2483101701) (lf 107212584845336) (lf 2483101701) (lf 2483101701)) (node (lf 385039) (lf 1008900884732313624) (lf 385039) (lf 385039)) (node (lf 14966972615) (lf 1080966172667084858) (lf 14966972615) (lf 14966972615)) (node (lf 9372026984762366017710) (lf 8707556838504631844884) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7600842271574581174410) (lf 139651064365182) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1466519) (lf 9297942725255005323292) (lf 1466519) (lf 1466519)) (node (lf 16711852185) (lf 9150666047623862812768) (lf 16711852185) (lf 16711852185)) (node (lf 974951) (lf 129757271130206) (lf 974951) (lf 974951))) (node (node (lf 10330428896601853558792) (lf 1117009268907638868) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103916399665325) (lf 954857690277511208) (lf 103916399665325) (lf 103916399665325)) (node (lf 1585337444088922192) (lf 14898937907) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 70927023808609)) (node (node (lf 234209173339127812) (lf 1026913083681701928) (lf 234209173339127812) (lf 234209173339127812)) (node (lf 450406146856468484) (lf 1008922876307046484) (lf 450406146856468484) (lf 450406146856468484)) (node (lf 136355549855912) (lf 9127854088) (lf 136355549855912) (lf 136355549855912)) (lf 3424599))) (node (node (node (lf 1543577607) (lf 878304192388087836) (lf 1543577607) (lf 1543577607)) (node (lf 7583834159) (lf 864774696171208728) (lf 7583834159) (lf 7583834159)) (node (lf 132505178579089) (lf 1135012667535720512) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192107217) (lf 8707800032884510294036) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7748434236364146507923) (lf 107214463893556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825541145) (lf 8265006121918684200988) (lf 3825541145) (lf 3825541145)) (node (lf 14967070931) (lf 16577003528) (lf 14967070931) (lf 14967070931)) (node (lf 8389615707) (lf 8781713118765142343716) (lf 8389615707) (lf 8389615707))) (node (node (lf 102815008792731) (lf 1080989267981631588) (lf 102815008792731) (lf 102815008792731)) (node (lf 9298023808194401697964) (lf 9150449844055423057960) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 59930162274341) (lf 936847139790258212) (lf 59930162274341) (lf 59930162274341)) (lf 3514795)) (node (node (lf 125906229502117) (lf 864786795630952494) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035941177349128326) (lf 1144046258291196016) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846282987) (lf 8707863076682223829000) (lf 16846282987) (lf 16846282987)) (lf 3482023))) (node (node (node (lf 40133852209159) (lf 963877533244899358) (lf 40133852209159) (lf 40133852209159)) (node (lf 33538661720085) (lf 9372062965723380514840) (lf 33538661720085) (lf 33538661720085)) (node (lf 1744981) (lf 9371972915721065496640) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 8707755000186771390490) (lf 2023603) (lf 2023603))) (node (node (lf 86321931657349) (lf 1116994971498381370) (lf 86321931657349) (lf 86321931657349)) (node (lf 4094124059) (lf 9150666010240467468316) (lf 4094124059) (lf 4094124059)) (node (lf 1826911) (lf 936847138313863182) (lf 1826911) (lf 1826911)) (node (lf 8658067565) (lf 936857582734803014) (lf 8658067565) (lf 8658067565))) (node (node (lf 10537353364) (lf 1144052852273938499) (lf 10537353364) (lf 10537353364)) (node (lf 12953575611) (lf 9372080988917983051816) (lf 12953575611) (lf 12953575611)) (node (lf 15369543845) (lf 1062958375723958342) (lf 15369543845) (lf 15369543845)) (lf 3522857)) (node (node (lf 15503532199) (lf 131951059927112) (lf 15503532199) (lf 15503532199)) (node (lf 1679555) (lf 1116988373153153070) (lf 1679555) (lf 1679555)) (node (lf 139104396091597) (lf 108861181181966) (lf 139104396091597) (lf 139104396091597)) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 131951059927107) (lf 1335429) (lf 1335429)) (node (lf 828755251310133384) (lf 6862891440528599253016) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7449747535) (lf 9150593965840568942644) (lf 7449747535) (lf 7449747535)) (node (lf 4132570630350539702318) (lf 8781587005880947834894) (lf 4132570630350539702318) (lf 4132570630350539702318))) (node (node (lf 1171471) (lf 1144021519011135528) (lf 1171471) (lf 1171471)) (node (lf 417831) (lf 94568469561372) (lf 417831) (lf 417831)) (node (lf 14967038151) (lf 1135043453861691464) (lf 14967038151) (lf 14967038151)) (node (lf 16712114405) (lf 129755526299716) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671546515) (lf 125357412614216) (lf 10671546515) (lf 10671546515)) (node (lf 35738221977629) (lf 9150593953745941037086) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202699514015) (lf 13153894451) (lf 140202699514015) (lf 140202699514015)) (lf 140204578824415)) (node (node (lf 999903581552459918) (lf 954848892573876252) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953567416) (lf 1008911881190768704) (lf 12953567416) (lf 12953567416)) (node (lf 15504023721) (lf 8707529810309797806088) (lf 15504023721) (lf 15504023721)) (lf 3506497))) (node (node (node (lf 565253) (lf 1080947482781679640) (lf 565253) (lf 565253)) (node (lf 7449600047) (lf 1135001674298916888) (lf 7449600047) (lf 7449600047)) (node (lf 14966972559) (lf 9150620990736868098106) (lf 14966972559) (lf 14966972559)) (node (lf 9372022478413690945710) (lf 108861583835156) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 114358941237384) (lf 107214061240366) (lf 114358941237384) (lf 114358941237384)) (node (lf 1368215) (lf 9297969746852769595420) (lf 1368215) (lf 1368215)) (node (lf 1117015867253227672) (lf 9372063005305799114848) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2023655) (lf 15838740588) (lf 2023655) (lf 2023655))) (node (node (lf 10268893333) (lf 1026938375871692886) (lf 10268893333) (lf 10268893333)) (node (lf 139100906021021) (lf 1035922483570327592) (lf 139100906021021) (lf 139100906021021)) (node (lf 6913040483) (lf 15839158380) (lf 6913040483) (lf 6913040483)) (lf 70927023611969)) (node (node (lf 450388552724029444) (lf 1144006673993547816) (lf 450388552724029444) (lf 450388552724029444)) (node (lf 1026932878448541828) (lf 1144030865128407124) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315742819) (lf 8191237149027105013768) (lf 7315742819) (lf 7315742819)) (lf 3490145))) (node (node (node (lf 4764852231) (lf 963877533110681628) (lf 4764852231) (lf 4764852231)) (node (lf 7516569640) (lf 9150449835259330035736) (lf 7516569640) (lf 7516569640)) (node (lf 1080978823360118928) (lf 9298113881832055013440) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 958563) (lf 107762474844186) (lf 958563) (lf 958563))) (node (node (lf 46732801122323) (lf 1080971125033140276) (lf 46732801122323) (lf 46732801122323)) (node (lf 12416622761) (lf 9150449837458353291292) (lf 12416622761) (lf 12416622761)) (node (lf 16846119067) (lf 891811141637423112) (lf 16846119067) (lf 16846119067)) (node (lf 16980599019) (lf 8191246189211708604484) (lf 16980599019) (lf 16980599019))) (node (node (lf 8043492070650799079562) (lf 1080990367493259366) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9298023808193998979228) (lf 1080956277062434856) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13134604253569890156580) (lf 1071955128611618852) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3522823)) (node (node (lf 8412526040113757855906) (lf 1116988374764159022) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 40136939708425) (lf 810743595270570030) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930661) (lf 1071931486695702536) (lf 68727060930661) (lf 68727060930661)) (lf 3539315))) (node (node (node (lf 324272367914237956) (lf 1135014319085289502) (lf 324272367914237956) (lf 324272367914237956)) (node (lf 93091568007182266614972436) (lf 7895918118056491204636) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 7852433477) (lf 9372026958916594040896) (lf 7852433477) (lf 7852433477)) (node (lf 1859795) (lf 108862657576996) (lf 1859795) (lf 1859795))) (node (node (lf 117110136316053) (lf 107215269199936) (lf 117110136316053) (lf 117110136316053)) (node (lf 94905178124558541550665754) (lf 9372062967922403770396) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690001951) (lf 693635709898276884) (lf 53332690001951) (lf 53332690001951)) (node (lf 114852675792889672658419772) (lf 1062958372301406278) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1302559) (lf 94568201715736) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 1008901985586118702) (lf 12819325103) (lf 12819325103)) (node (lf 9003074083391570215076) (lf 1062963869255565392) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473717)) (node (node (lf 15503581351) (lf 1008922874427998292) (lf 15503581351) (lf 15503581351)) (node (lf 1695939) (lf 8855446057362144362542) (lf 1695939) (lf 1695939)) (node (lf 139104127393965) (lf 130851414065166) (lf 139104127393965) (lf 139104127393965)) (lf 107212585435160)))) (node (node (node (node (lf 1335431) (lf 139651064135806) (lf 1335431) (lf 1335431)) (node (lf 7114014766) (lf 6862900447727854010392) (lf 7114014766) (lf 7114014766)) (node (lf 5302181903) (lf 9372026952319524274228) (lf 5302181903) (lf 5302181903)) (node (lf 132507192058031) (lf 999877191192526862) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 87420906365063) (lf 107215270019136) (lf 87420906365063) (lf 87420906365063)) (node (lf 93696104730989123072213014) (lf 1080958479038808092) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101255893) (lf 9298167936022699835476) (lf 15101255893) (lf 15101255893)) (node (lf 16980549845) (lf 122059079008326) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429642887) (lf 138551552344136) (lf 14429642887) (lf 14429642887)) (node (lf 288263915149099036) (lf 9372026940224896368670) (lf 288263915149099036) (lf 288263915149099036)) (node (lf 9371954918371161129118) (lf 13288128563) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 1148555360443678910)) (node (node (lf 303139) (lf 1134992877669023772) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 1144019870012129344) (lf 1614019) (lf 1614019)) (node (lf 16712081637) (lf 90169080578056) (lf 16712081637) (lf 16712081637)) (lf 3424585))) (node (node (node (lf 11074084997) (lf 1144021517937393688) (lf 11074084997) (lf 11074084997)) (node (lf 131404458745999) (lf 9371729699350954491928) (lf 131404458745999) (lf 131404458745999)) (node (lf 52781994590280) (lf 9298276008120105762874) (lf 52781994590280) (lf 52781994590280)) (node (lf 7584211053) (lf 130851816718356) (lf 7584211053) (lf 7584211053))) (node (node (lf 1204243) (lf 1026927929101942830) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 8264979100320919928860) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 9372063014101892137072) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259515448) (lf 7674728330355460833316) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12416393365) (lf 1144031966183538774) (lf 12416393365) (lf 12416393365)) (node (lf 106115557073053) (lf 1144008874627416104) (lf 106115557073053) (lf 106115557073053)) (node (lf 15369789603) (lf 15973376110) (lf 15369789603) (lf 15369789603)) (lf 70926889525345)) (node (node (lf 125905692565667) (lf 11543904328) (lf 125905692565667) (lf 125905692565667)) (node (lf 47833655336967) (lf 1080987067414872160) (lf 47833655336967) (lf 47833655336967)) (node (lf 8255299691) (lf 8191246156226359771144) (lf 8255299691) (lf 8255299691)) (lf 3424613))) (node (node (node (lf 11208302727) (lf 1080971123422527516) (lf 11208302727) (lf 11208302727)) (node (lf 483379) (lf 8855446045267516456984) (lf 483379) (lf 483379)) (node (lf 5839167571) (lf 8412724209487914467392) (lf 5839167571) (lf 5839167571)) (node (lf 679987) (lf 129752707727386) (lf 679987) (lf 679987))) (node (node (lf 46732801187861) (lf 878307492936286266) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526425) (lf 1134992876326420508) (lf 12953526425) (lf 12953526425)) (node (lf 6510256157) (lf 1071955126732570632) (lf 6510256157) (lf 6510256157)) (node (lf 17114816731) (lf 936856483223175236) (lf 17114816731) (lf 17114816731))) (node (node (lf 1286173) (lf 1117024658312331376) (lf 1286173) (lf 1286173)) (node (lf 4362592287) (lf 9150593959243499175976) (lf 4362592287) (lf 4362592287)) (node (lf 15369789605) (lf 891820490371940420) (lf 15369789605) (lf 15369789605)) (lf 3473689)) (node (node (lf 8412526040113757855876) (lf 1144013271063314484) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1477224663142154248) (lf 864786790799114286) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 68177238007908) (lf 8781316789903305113614) (lf 68177238007908) (lf 68177238007908)) (lf 3449251))) (node (node (node (lf 84122371432583) (lf 878300894658461736) (lf 84122371432583) (lf 84122371432583)) (node (lf 134702591025301) (lf 6420223628153316507676) (lf 134702591025301) (lf 134702591025301)) (node (lf 14295916741) (lf 1144030862041055304) (lf 14295916741) (lf 14295916741)) (node (lf 2007157) (lf 130852890460196) (lf 2007157) (lf 2007157))) (node (node (lf 7822230220957885309074) (lf 1026927930309902400) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 855787295844221082) (lf 837764099294576670) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 4649011904371877396558) (lf 936847138716516372) (lf 4649011904371877396558) (lf 4649011904371877396558)) (node (lf 1139548161054703804) (lf 8781713142954398154832) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10551960982613777399822) (lf 954846693550620696) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325167) (lf 864790096044884020) (lf 17114325167) (lf 17114325167)) (node (lf 13208400242012121219110) (lf 130853897240686) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408183)) (node (node (lf 2751782921) (lf 1035951069262037088) (lf 2751782921) (lf 2751782921)) (node (lf 1794243) (lf 837768491569725492) (lf 1794243) (lf 1794243)) (node (lf 9298240007368015970476) (lf 8707601871202370748430) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 11543904323))))) (node (node (node (node (node (lf 286727) (lf 107214464483380) (lf 286727) (lf 286727)) (node (lf 92919941079177) (lf 1117024658647875696) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634058124478226382986) (lf 864790089333997620) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 69826572574827) (lf 8781532962685419290638) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 684626317392527492) (lf 963877533915988008) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 6936804533563976614036) (lf 8855193845887406506012) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098995421161226388) (lf 1144037459110920264) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389566565) (lf 122058407919676) (lf 8389566565) (lf 8389566565))) (node (node (lf 2080579607) (lf 1116999922857476160) (lf 2080579607) (lf 2080579607)) (node (lf 1548349) (lf 1144008873956327454) (lf 1548349) (lf 1548349)) (node (lf 123710025162911) (lf 16577151002) (lf 123710025162911) (lf 123710025162911)) (lf 2089087)) (node (node (lf 122606218076303) (lf 1143997877900525592) (lf 122606218076303) (lf 122606218076303)) (node (lf 8657575999) (lf 1135006073687605300) (lf 8657575999) (lf 8657575999)) (node (lf 16040911047) (lf 7674485120582419595272) (lf 16040911047) (lf 16040911047)) (lf 3359035))) (node (node (node (lf 1597603) (lf 878300893584719896) (lf 1597603) (lf 1597603)) (node (lf 15839232173) (lf 864785696656195608) (lf 15839232173) (lf 15839232173)) (node (lf 14966989007) (lf 8855301948771138011194) (lf 14966989007) (lf 14966989007)) (node (lf 140203773452463) (lf 7231817312605183361044) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6420178585566483398790) (lf 131954482970736) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 2023609) (lf 7084333436405832597532) (lf 2023609) (lf 2023609)) (node (lf 16711868569) (lf 9150621006130030886998) (lf 16711868569) (lf 16711868569)) (node (lf 9298276040562678857908) (lf 129756331606096) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10330428896601853558792) (lf 1026937276360065108) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115557187757) (lf 837764099965665320) (lf 106115557187757) (lf 106115557187757)) (node (lf 8657838175) (lf 13960110160) (lf 8657838175) (lf 8657838175)) (lf 70927023841377)) (node (node (lf 1351717) (lf 810740301567524904) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 138550008840264) (lf 55531042054213) (lf 55531042054213)) (node (lf 1117024664420122792) (lf 122054918258696) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3490133))) (node (node (node (lf 882795696851320965) (lf 107213927710748) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 1071961176664227982) (lf 8412553050711841521688) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 132505178595473) (lf 1035933474257174592) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584194641) (lf 7305793440084505690132) (lf 7584194641) (lf 7584194641))) (node (node (lf 14161191059) (lf 1144021519413788718) (lf 14161191059) (lf 14161191059)) (node (lf 4362543145) (lf 864776895194464284) (lf 4362543145) (lf 4362543145)) (node (lf 6376087635) (lf 9127223304) (lf 6376087635) (lf 6376087635)) (node (lf 2039993) (lf 8781587017975575740452) (lf 2039993) (lf 2039993))) (node (node (lf 405340461017030674) (lf 1135030264486920288) (lf 405340461017030674) (lf 405340461017030674)) (node (lf 139100905971869) (lf 864783492264230952) (lf 139100905971869) (lf 139100905971869)) (node (lf 59930162520133) (lf 882803944261713956) (lf 59930162520133) (lf 59930162520133)) (lf 70926620958785)) (node (node (lf 125906229469349) (lf 138550009004156) (lf 125906229469349) (lf 125906229469349)) (node (lf 3763523143490421145606) (lf 1135033561478299750) (lf 3763523143490421145606) (lf 3763523143490421145606)) (node (lf 15906726115) (lf 8707800026287440527368) (lf 15906726115) (lf 15906726115)) (lf 3408231))) (node (node (node (lf 13355901063) (lf 878297595452440606) (lf 13355901063) (lf 13355901063)) (node (lf 1466531) (lf 9298239960631389061144) (lf 1466531) (lf 1466531)) (node (lf 14430134419) (lf 8855464081656258527296) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 7674728324857902694426) (lf 2007251) (lf 2007251))) (node (node (lf 99516071190675) (lf 1026927929907249210) (lf 99516071190675) (lf 99516071190675)) (node (lf 9150449853405299277976) (lf 9150593952646429409308) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 68176164110364) (lf 16577052686) (lf 68176164110364) (lf 68176164110364)) (node (lf 2072701) (lf 8191291226307494019142) (lf 2072701) (lf 2072701))) (node (node (lf 237589) (lf 1135043454868357240) (lf 237589) (lf 237589)) (node (lf 4228243487) (lf 9372026945722454507560) (lf 4228243487) (lf 4228243487)) (node (lf 15906676901) (lf 936857586157355078) (lf 15906676901) (lf 15906676901)) (lf 3490079)) (node (node (lf 11342766243) (lf 1116998270368809024) (lf 11342766243) (lf 11342766243)) (node (lf 876635) (lf 1026916379263565870) (lf 876635) (lf 876635)) (node (lf 139104127639725) (lf 90169483231246) (lf 139104127639725) (lf 139104127639725)) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 116561319952468) (lf 1106053) (lf 1106053)) (node (lf 12416524453) (lf 1144050654458658936) (lf 12416524453) (lf 12416524453)) (node (lf 1695823) (lf 9371810779537410097204) (lf 1695823) (lf 1695823)) (node (lf 69826438291503) (lf 8781541969884674048014) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 756688309946753156) (lf 1080971124227833896) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 9002857884217955877012) (lf 810742501396086812) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104422856248573974) (lf 1117024657037197384) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7852564533) (lf 108864805060676) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671562903) (lf 116561319460936) (lf 10671562903) (lf 10671562903)) (node (lf 33539064504349) (lf 864777994706092062) (lf 33539064504349) (lf 33539064504349)) (node (lf 122610245099679) (lf 12013830180) (lf 122610245099679) (lf 122610245099679)) (lf 115457138711704186634747966)) (node (node (lf 855771350710796430) (lf 837755302262030364) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115624304824) (lf 1116994973712973882) (lf 106115624304824) (lf 106115624304824)) (node (lf 9076870067985174806694) (lf 81372987424776) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375425))) (node (node (node (lf 4630585349) (lf 954870333587488792) (lf 4630585349) (lf 4630585349)) (node (lf 909359) (lf 1026915283241828376) (lf 909359) (lf 909359)) (node (lf 16040714439) (lf 1144016568389795898) (lf 16040714439) (lf 16040714439)) (node (lf 8855513644349823500462) (lf 90169885884436) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7600842271574514024582) (lf 878300895061114926) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1564839) (lf 9371729701549977747484) (lf 1564839) (lf 1564839)) (node (lf 16711950489) (lf 9298240000213807661152) (lf 16711950489) (lf 16711950489)) (node (lf 974935) (lf 130856782774366) (lf 974935) (lf 974935))) (node (node (lf 1261038683667218440) (lf 1135023667417153620) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 139100906021045) (lf 963864889532268584) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101321425) (lf 14899634270) (lf 15101321425) (lf 15101321425)) (lf 70927023808577)) (node (node (lf 450388552724029474) (lf 1080956279210246184) (lf 450388552724029474) (lf 450388552724029474)) (node (lf 125908377247941) (lf 1026937274816561236) (lf 125908377247941) (lf 125908377247941)) (node (lf 136355549839528) (lf 7305649318299359805448) (lf 136355549839528) (lf 136355549839528)) (lf 3473751))) (node (node (node (lf 2617319431) (lf 864776894858919964) (lf 2617319431) (lf 2617319431)) (node (lf 7583834153) (lf 7822284261949826400280) (lf 7583834153) (lf 7583834153)) (node (lf 132506252353681) (lf 1144019866924679232) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194321) (lf 8781587009179482718228) (lf 16175194321) (lf 16175194321))) (node (node (lf 1220629) (lf 954870335466537012) (lf 1220629) (lf 1220629)) (node (lf 8120639529) (lf 8412580074508629049372) (lf 8120639529) (lf 8120639529)) (node (lf 16846151899) (lf 882803942382665736) (lf 16846151899) (lf 16846151899)) (node (lf 8389615675) (lf 7305793462074738245692) (lf 8389615675) (lf 8389615675))) (node (node (lf 102815008776339) (lf 1117018065000661092) (lf 102815008776339) (lf 102815008776339)) (node (lf 9298023808194401697948) (lf 9298023796645367906344) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13134604257418382426180) (lf 936838890433151012) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3547567)) (node (node (lf 125905692565637) (lf 1026916382216585262) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035945575395639430) (lf 1135043457082949752) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1126030764565946594) (lf 999873892657643528) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3359091))) (node (node (node (lf 40134925950983) (lf 1008913529518686238) (lf 40134925950983) (lf 40134925950983)) (node (lf 93089501971846011145191444) (lf 9372080980121890029592) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5704933445) (lf 9298194946625347829824) (lf 5704933445) (lf 5704933445)) (node (lf 2056419) (lf 8191291202118238208026) (lf 2056419) (lf 2056419))) (node (node (lf 99516339658901) (lf 1116999922454822970) (lf 99516339658901) (lf 99516339658901)) (node (lf 8254890043) (lf 9298239962830412316700) (lf 8254890043) (lf 8254890043)) (node (lf 53332690034775) (lf 999897533097164814) (lf 53332690034775) (lf 53332690034775)) (node (lf 8658067517) (lf 8707863110767084290118) (lf 8658067517) (lf 8658067517))) (node (node (lf 12617752730) (lf 1144052856904466556) (lf 12617752730) (lf 12617752730)) (node (lf 12953575599) (lf 864786797510000686) (lf 12953575599) (lf 12953575599)) (node (lf 134706081079493) (lf 108863664685126) (lf 134706081079493) (lf 134706081079493)) (lf 3375413)) (node (node (lf 11745419427) (lf 136349106503752) (lf 11745419427) (lf 11745419427)) (node (lf 1794253) (lf 1135002771931070510) (lf 1794253) (lf 1794253)) (node (lf 139104396091565) (lf 114358739402766) (lf 139104396091565) (lf 139104396091565)) (lf 3408255)))) (node (node (node (node (lf 1597573) (lf 131954482741360) (lf 1597573) (lf 1597573)) (node (lf 7181131823) (lf 7084252369413516525592) (lf 7181131823) (lf 7181131823)) (node (lf 5436465167) (lf 9298167918430513791028) (lf 5436465167) (lf 5436465167)) (node (lf 4649083970763082022958) (lf 936826796409225230) (lf 4649083970763082022958) (lf 4649083970763082022958))) (node (node (lf 42882966872070) (lf 107214062059566) (lf 42882966872070) (lf 42882966872070)) (node (lf 417815) (lf 954857689472204828) (lf 417815) (lf 417815)) (node (lf 14967038103) (lf 1144050653250650184) (lf 14967038103) (lf 14967038103)) (node (lf 16712114389) (lf 130855037943876) (lf 16712114389) (lf 16712114389))) (node (node (lf 14429642899) (lf 126456924258376) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311925) (lf 9298167906335885885470) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161194702) (lf 13154803780) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 140204578824383)) (node (node (lf 999903581552427150) (lf 1008892088102420508) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953551032) (lf 1080969475228827712) (lf 12953551032) (lf 12953551032)) (node (lf 16712081639) (lf 84671522357256) (lf 16712081639) (lf 16712081639)) (lf 3522881))) (node (node (node (lf 2483200005) (lf 1080971123154092056) (lf 2483200005) (lf 2483200005)) (node (lf 7449468943) (lf 1144008873553674264) (lf 7449468943) (lf 7449468943)) (node (lf 16040714383) (lf 9150666026733141884986) (lf 16040714383) (lf 16040714383)) (node (lf 1974385) (lf 114359142055956) (lf 1974385) (lf 1974385))) (node (node (lf 13959831694) (lf 954870335063883822) (lf 13959831694) (lf 13959831694)) (node (lf 2023591) (lf 7084387479601361141788) (lf 2023591) (lf 2023591)) (node (lf 136353804877976) (lf 9372081019704308629600) (lf 136353804877976) (lf 136353804877976)) (node (lf 2023639) (lf 15972958318) (lf 2023639) (lf 2023639))) (node (node (lf 10268893321) (lf 1080981571400237142) (lf 10268893321) (lf 10268893321)) (node (lf 106115557138605) (lf 1080958479844114472) (lf 106115557138605) (lf 106115557138605)) (node (lf 6778806307) (lf 15838666860) (lf 6778806307) (lf 6778806307)) (lf 70926889590897)) (node (node (lf 95119098552483) (lf 95669055520814) (lf 95119098552483) (lf 95119098552483)) (node (lf 1026937276495052932) (lf 1008923975818674262) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8255283307) (lf 8707745983091911983112) (lf 8255283307) (lf 8255283307)) (lf 3514795))) (node (node (node (lf 79187223900077411688054791) (lf 1008913529384468508) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 7516717102) (lf 9298023787849274884120) (lf 7516717102) (lf 7516717102)) (node (lf 8855446076609906966672) (lf 9371900858127027437632) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 958547) (lf 108861986488346) (lf 958547) (lf 958547))) (node (node (lf 29139004497941) (lf 1116999922052169780) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622745) (lf 9298023790048298139676) (lf 12416622745) (lf 12416622745)) (node (lf 1126021967331868826) (lf 936823494652878856) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16980599003) (lf 8707755023276515573828) (lf 16980599003) (lf 16980599003))) (node (node (lf 8043618172539944263818) (lf 1117019164512288870) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564735) (lf 1134999473396187176) (lf 1564735) (lf 1564735)) (node (lf 13134604257418382180388) (lf 90168543830052) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3375385)) (node (node (lf 8412490009117514285188) (lf 864790094165835828) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120453641) (lf 7822230230848925761582) (lf 44535120453641) (lf 44535120453641)) (node (lf 61579966890084) (lf 81373390077966) (lf 61579966890084) (lf 61579966890084)) (lf 3375481))) (node (node (node (lf 324281164007260164) (lf 1144021518340046878) (lf 324281164007260164) (lf 324281164007260164)) (node (lf 103916265447589) (lf 8264852999531353325596) (lf 103916265447589) (lf 103916265447589)) (node (lf 5704818709) (lf 9298276011418640646208) (lf 5704818709) (lf 5704818709)) (node (lf 1859763) (lf 114360215797796) (lf 1859763) (lf 1859763))) (node (node (lf 117110136348821) (lf 954870336271843392) (lf 117110136348821) (lf 117110136348821)) (node (lf 105016045559963) (lf 9372080982320913285148) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701855) (lf 9932529684) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105067180221) (lf 8707863116264642429008) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 52228882915343) (lf 783709907710230552) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325087) (lf 1080959579624177710) (lf 12819325087) (lf 12819325087)) (node (lf 1892455) (lf 1071971072536854608) (lf 1892455) (lf 1892455)) (lf 3506485)) (node (node (lf 15503515783) (lf 1135023663994601556) (lf 15503515783) (lf 15503515783)) (node (lf 1794255) (lf 9150593962542034059310) (lf 1794255) (lf 1794255)) (node (lf 9298240007368016167116) (lf 9530507278) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 107212853870620)))) (node (node (node (node (lf 1597575) (lf 878287699444989976) (lf 1597575) (lf 1597575)) (node (lf 7114014754) (lf 774711505085333528) (lf 7114014754) (lf 7114014754)) (node (lf 7449862223) (lf 9298276004821570879540) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735759) (lf 8781713106670514438158) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 96216999387271) (lf 13087637576) (lf 96216999387271) (lf 96216999387271)) (node (lf 1515699) (lf 1116987276057837596) (lf 1515699) (lf 1515699)) (node (lf 16711868629) (lf 9371954912317672259668) (lf 16711868629) (lf 16711868629)) (node (lf 16980549813) (lf 129755660517446) (lf 16980549813) (lf 16980549813))) (node (node (lf 7895918115861830975622) (lf 139647305891912) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 558481542260146204) (lf 9298275992726942973982) (lf 558481542260146204) (lf 558481542260146204)) (node (lf 9371954918370892693662) (lf 13289021510) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 1148555360443547838)) (node (node (lf 319523) (lf 1144000076923781148) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 117659287601224) (lf 1630403) (lf 1630403)) (node (lf 16175112361) (lf 103363220307976) (lf 16175112361) (lf 16175112361)) (lf 3457353))) (node (node (node (lf 13221568645) (lf 878288799225069596) (lf 13221568645) (lf 13221568645)) (node (lf 104465350049934) (lf 6862999526919656341528) (lf 104465350049934) (lf 104465350049934)) (node (lf 61578087612488) (lf 9372062984415078187066) (lf 61578087612488) (lf 61578087612488)) (node (lf 70926084202577) (lf 9933160468) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1812111379) (lf 1035935128356700206) (lf 1812111379) (lf 1812111379)) (node (lf 4362543157) (lf 8412553052910864777244) (lf 4362543157) (lf 4362543157)) (node (lf 778331) (lf 9372081028500401651824) (lf 778331) (lf 778331)) (node (lf 1693419988264583224) (lf 8781532974780047196196) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 12416393353) (lf 1026943873429831776) (lf 12416393353) (lf 12416393353)) (node (lf 139101174472877) (lf 7084333443002902364200) (lf 139101174472877) (lf 139101174472877)) (node (lf 15772475619) (lf 1048627) (lf 15772475619) (lf 15772475619)) (lf 70926889525313)) (node (node (lf 125906229436579) (lf 116559776448596) (lf 125906229436579) (lf 125906229436579)) (node (lf 3763523143490488295490) (lf 1117015864433901664) (lf 3763523143490488295490) (lf 3763523143490488295490)) (node (lf 909419) (lf 8707754990291166740488) (lf 909419) (lf 909419)) (lf 3457381))) (node (node (node (lf 13355786375) (lf 1116999920441557020) (lf 13355786375) (lf 13355786375)) (node (lf 417827) (lf 9150593950447406153752) (lf 417827) (lf 417827)) (node (lf 14430150867) (lf 8855446067257749012544) (lf 14430150867) (lf 14430150867)) (node (lf 111830139851395718072385586) (lf 130852219371546) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3099179118368320012292) (lf 107214866546746) (lf 3099179118368320012292) (lf 3099179118368320012292)) (node (lf 16711688377) (lf 1144000075715379228) (lf 16711688377) (lf 16711688377)) (node (lf 8389402653) (lf 98415418540040) (lf 8389402653) (lf 8389402653)) (node (lf 17114816699) (lf 8781650085962545086532) (lf 17114816699) (lf 17114816699))) (node (node (lf 1946378261) (lf 1117024662070427760) (lf 1946378261) (lf 1946378261)) (node (lf 8523358271) (lf 9298167911833444024360) (lf 8523358271) (lf 8523358271)) (node (lf 130307497681093) (lf 891820486345408580) (lf 130307497681093) (lf 130307497681093)) (lf 3490073)) (node (node (lf 1368103) (lf 864793392700719162) (lf 1368103) (lf 1368103)) (node (lf 1477224663142137864) (lf 8265006131814288850990) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 132507057873125) (lf 84671925010446) (lf 132507057873125) (lf 132507057873125)) (lf 3473785))) (node (node (node (lf 92918464454791) (lf 878304193193394216) (lf 92918464454791) (lf 92918464454791)) (node (lf 103915996881045) (lf 6862945485923151052828) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916693) (lf 1144031961552699464) (lf 14295916693) (lf 14295916693)) (node (lf 8389599349) (lf 11006902308) (lf 8389599349) (lf 8389599349))) (node (node (lf 7822230218758660702340) (lf 1035935129564659776) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1126004373065261234) (lf 954857689606422558) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 3542202753600629358622) (lf 81372450807828) (lf 3542202753600629358622) (lf 3542202753600629358622)) (node (lf 139105000128700) (lf 1071971069114302544) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 10551960982613777367054) (lf 1008889889079164952) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325151) (lf 98967589814324) (lf 17114325151) (lf 17114325151)) (node (lf 13208400238163494748198) (lf 78074452492296) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3424567)) (node (node (lf 3825541157) (lf 1117015862554853472) (lf 3825541157) (lf 3825541157)) (node (lf 1925315) (lf 7896044232040197341236) (lf 1925315) (lf 1925315)) (node (lf 9298226494919463764140) (lf 7231970431693979353102) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 13087637648))))))
set_option maxRecDepth 524288 in
private def p31169 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1448134f2b853a197c795877c83bb083c15d41d583ba00540ea40ab8122018c11d80aaa10b1a6c381508385a60b7407c508188c2135a83fc181057541de10982baa0b708ac1284785853a1e643c24eeda0b63bb42089076a0fb059472c507b804603fa83cc5af0b5a14e42c750779d4e19147555075807a08440ee4eed9dda3ba43248ef49ddb19143238eeca0e70e7420483b2a0d30244268818720d141b60b18e52a0b7416c8368e88a0e314bc228506d87c641b42ec506f873a01141da506d8dda3a32817c093205d3c3e1328f0ea0d723ec486872d120d41a60aa801b0151419e36e871ea0cb2da45af872d16d9413e16e904f02810c0613283770601418e43c889d0492225a830c9eb13c61cb44f3505ba0b60e4c3808eb507121bbc1138b9aa0bf09ac07f505d8546090282dc6f3205541662b681d8a0a7003c82947d18fa2197a82bc0c50201415600e81d6a0a700740e9505187123aaa3b3c7b70ecd01ee624844f13c101e600f8406800301ec0008078a09f0ac41c6479d8fba1e72826c0bf02911eb63ee87aca09707a4120453b8cf614fc29d85aa85ff099417f50498122016405880a8a08f17342e5867aa06702448195045873a00fc1da504383b209ec15d4f9b844e2a4a3d2cf9b0f4941061178256a07f0094203503d824203ea81dc7190a3940e636c82fea06f0e8c33d50358a4e139a819c0ad015e40c602c80baa05f03142688154a05b05a4273502b87c61762814c6b70d66145a7f9c15f1fe5409e0158076a04b00fc045502380be0f32810c1f50481407e24180faa03b1bcc2ec501b87da0fcc80cc26904ce00a280bc201035940562c383cca02700d41d45011842604e4045500f83c63c1228fc045076d146e28f83f70a3540361fc84010a313e4630f8619080d259e35983791f211c7e359871e92bb00fc1db490584c603bc16b828a85fb099417e4901920224144b3873f12b9402e0ce8f38a01316e41f442fd86ee0bf2803c3410725401604883fb016d400e2d184b8a00312942904fff86e63ff616f839485eb09740a282f49ff7097417a4809816e20227fcc2a50542063a3f5c7ed0fd53fde2658177028d3fd615883949fe702fc0a34ff18c9e11427f7c33b01f13fb626281469fd7107402a80969fd304ec04347738fba1dca7f3c0db04e51e1e3f687868d831aa43604fe586f608fa7f1c10b12c13f860b18d969fbf156433d4fdd832a09ca7edc3490bf53f6635985050e3e0ac424d4fd781ae3e767ce82729fab160c33d43fb87f60fcc2284fd38c9219143208efc9f57096c3428faa9fa3125428c4f258d363c927e7c37107293eae35482c51f553f3610a82af07293f2e1be862e9f93069c11249618d521a0c78c86bf0f5325843d44f258bd21bea3bcc29d1e4a1da23a5c6a90e951d3e3a7877884e7096c1394fc780d605027e2c6b30da61c6a7e1c3d507a636923afc33b07251d363a6875f025d3f067d8812c9f7f0ce41c94fbd889e14c27dbc6a90ebe1d343f086be92c31fb43eb49098d523eda480c9090e761cdc480490992c21d14484476b8f9a1daa7ddc0911f73113c05b477b84ca1b7c1824751853a1dec3a88fb78fae1afa7dac7930fb71f743ed4fb38d361bfa7d8cf710fc10a3e131828e9f5f18841214fad8ed61f343ef47718bde089a3a5c7710e961f6435f4fab8d7e09c40cacf950fb106460c882b103293ea633786fa9f4f1bfc24280fe9f4b1a7c37f47978e9e1e5a7d1c37307293e267c4812e8eb71f743ad4fa1819e04aa7cfc7af0f931f343e44f9d9f2e04aa7cdc7e70eb11f3e3a887cf0cbd3e667ae87569f2f1d647cac7e70ee13e4e15282a1012602440c74f918dbe1c7a7c7c7510ef60a723e2c7ed0f893e360958f8b853a3c943ab4f898eb61f743c94f878bf61bea7c2c67305751d763b587cd0eb93e0e369867a9f030064008808a9eff0dcc7964f7d8d460a327bdc3d319a93de60e985749eef024400c80111eeb022c0594f7382c638927b8c74d0ebd3c461328f109edf099435986df0cf50a261318288851b098c1464f6d8166114a7b5c345044d3da636986fa9ecf00640088f658276022a788c6df1e213d8e112833703b13d861dd8db29ebf16e42ec4f5d8fda1ea2122c6d30e39090e12182af04891c160d081f8850f098c14347018e0a198c3804f5b84ca0bf21cbc69d0e050e4e1cb82a107253d666328cb10e8a32d27abcc7119761ca465e4f5586e61c7a7a9c49507953d46157838e891f1abc24743cd873e0f327a7c35b06c20da46154f4d84d204547894f4b812202aa7a4c3990a9a00e41d54f4783e207bc3174f458d3619ea7a1c5c5080d3d06266867a9e7f19342e285fa9e7b08dc04c4f3b89a2101a79cc03303613cde214864f08a93cd632885fa9e6700e410083d500a201da798c5bf045e086a797c2e304293cb616e83948f57122c32f87ab1e571f9c3e84f298c7a175a793c5b90bad3c963f6877a9e47015404c4f218422022278fc40b0c9a10a422a4f1d86fe1b4c78b445b885602aa22cc45907d6116a78dc29105320e2a3dac7b70f693c6622e848a9e2f1acc285871e9e2b039407680289e271ad40f682ba9e230de41824f0f86f21b7c1804f0d886e02ba785c6b30c4e3c260fa858e8227126c08984ba9e0f14d42a84ca78d5a1abc6534f058a6a15f235dc6a90d75) (ReplayFast.packedGroup 6 0x1af28d9c35f071546c630d8720a35f0d741c551ad9f221c728d5c409208946a61a38904a34f041c06d812a8603053418051a58bda1c027dac73b05961af47da838aa347191c04751a18b8a17f28cfc6d30e3d4676328919b8816114281ac4bf2069466629284bf09f9465e2359114a32b1ab4261519388d6445a8c8c3f9201a145c1bf871ca31f17142fb518da17a1f9a261c051097e130a8c5c76b0ee91eee3dd90b2a31310042fd518782c6131427251858d62169a88ac6010bf61b5488a5183833a06c28c0c4350a3145fe1168f3d22fb001c8b2517b8036022a8bcc4d1032d45de23f867aa2eb1714318502f830e40ba8b4c6a322d145ce0c580a8a2e314e433d516f899e13342af516d899e101a8b5c0390a9a0eb281ec49907951eae01783a9207a01d2261c4c3098200bc1ea83c100ea04243d5503d88da40f23d5c3a90faa0f041e184750a6a1eaa8b4c1cd0511459e1168218a2cb16e410d5163842207628b0c05f0fc9457e02f8798a2bb0b1435e515b8a9a43428acc2b50481455e03287e5873e1f921bcc6df06f21c723ddc37702b115be3dd86f48abf157c2b7867a8a8307c42a081a4a2ab1534794515382ea42ca794c5b31e5145460ce854d0b723ce4793824b0435453e23b84e4a0ef082c83b514d827e04dc15d514b85ae0a2a8a4c37505fd451e1d388fca28b08ec11e82baa287062c0c682baa2830924598513f886a101a2adc3b3076a156c86f513d837e00a228fc56d0a3d44ee1508192a27308f481951378b7e086a89ac06100c60aea83fc18520fd44ce34c86c7051144c6021840d21b144be00e81d8a25b18c42c88634a25704f409a82baa25316e410f4f6580763d92893c03d224b02dc043512380d20aea79dc49108d5026e11c809a85e717140498f3a85e30bc41798f2aa24306740d680d10019447e2c385a8a23b16b42f485aaa1f70e6487d50f5881a43d288dc0f90d4a03ea88cc36f071d445e2e491158b8e19ea7fbc0bf02be3fda889c3c3045615dc31750bb8b7e067485d5111897e107c87e4103820606b2887c5450fa944361ce840d080d407e021901e8ae310342b850af8b8a10bc32590aea1f3108487c510b818e11aa884c02303ad3cf62118f3c8ae315c483751078402421a84ad0950515040e13580fd8206004c07e51058402409a881c4d30cf54406028802b0786421c3ea83a90a6a078c2be868d0f8e1e242a850ff86ea1f3287ec5bf07d143ee23b9012a1f305dc04b50d5807e435287bc19d1e6143d62b29044a1e7171421785870c9643c6315862f06fa08fc0f983cca1df1b9c2fb4fdf8ac63f7a876c37d0e3943ae20f90b4a1d315443df8780a1cf0fe42fd50e58f921dfa854c4232151438e2e2864b0bf543862e485c721bf11f4240867a829313140a450dd8ace075a86dc03f21b3120c1d950d78d3a1bfa86ac05f010d045615d8115023200a2869c6a1090d434637686450bb9174e2e984e8a19f006c04350cd833a086a865c58707913cee2198f3aa193048c03950c78dda431632285d8a18712541e450c18016086a85fc3d5075142ae0d190aaa17b1f443e350bb8472086a85cc489078d15ce1f384e68ac315842b9867aa16f11dc1d650b5897e0fa2826c4c5209942ce0628154a16310bc857c5870c5d132e2658ff2a15b012c04b50ab8aba160c2a150a980963cf2853c43100ca02ba852c2110115428e36f837905fd428611b8f22a13f05dc7fb909d800a025a84dc5b3046e185a834c0650f3140ee2188065015140e60258098a0230264003821aa01f08b47914f5380963c661168098875700d41d541138d6e044a047c411011d3c1601d90108fdb10cc81d47e78d5a403a3f2c42d1ea51f763568f048aff1ab42bf45818d5a16022bdc6ad0af515f6356857c87530e641d443ad87320eb23eac3990755122e357848a8fa71abc78c46bd8d521af235fc6a90d7d1236357848c8e231aac38847138d561c4a387c6ab0e1d0f1e1cd83c6877f0e6c1df43c587360f121e1c39b078509be12d826e84e3096c138427584b609d21e0c39b07811f3613290388f7b10d48344799885e40523aac7990ea91db63cc876c8efb1f743be40578fba015a3dbc7dd0f791ec63db87b08f4f1edc3d347a18f6e1e823dfc7cd0f7d1e7e3e6879e8fa31f9c3e847bb8fce1f923c4c7e70f751e0e3f387888ec31fb43b0465f8faa197a3c0c7d30cbd0a763c1829c8eff1e0414e477d8efe0a723a9c77d0539015e3a980568eab1d5402b4f23883a3c8a4aec39d12b9091635982448a3f0e7428f4f558d663d520abc09302ad054e049815282b3024c0ac415b8126056a1e8c39f07a10f261cf83c8814f02440534f0d81223c32057c091015d1c6e359871a860b0994182430384ca0c0a38ec6b30e390556049815488d70e8423543b3873a0eca390c6b30e41033613480cc8517098c1454f098d6a3c222c7c6b50b1d0f3e1cf83ce87970e7c1e545438746150a1d8c39d07610ede1ce83b6876b0e741da41a584ce0692056c091015902a604880a888b7024422d449b8d6e126a055c437015541262159048994f1aa46535099885a3f422b4c55b0ad219ea84bc7090c2d425602081d6a11f016c84750938a8a42460fd85770b51423e02e82baa11b16cc30b508b87a610fa047c3d7087d0236046800f011d422637984e6a10f)) (q (ReplayFast.packedGroup 6 0x4ca61e991faa64f09fc0ea46338d0a18ca8dac2d12369469e16191a6a13718f484d5017805a405a95cc2c525714c960f18580a6471a0435f51d9807647628dfc2d3237d498601d9260a55b0d7c95651e5883a479292bc68524ad470e16291c2a3830d948e04f3b899a3cea826c16120994c8621a818d06fa02ba934c0b124d14ade19d92b6a4070b5c90151a98d3e46a2855c5cb2155087e12e825f0b7e087a98fca0f13d61cec5085095a12a075298ec25d04be087a98dc10f032d4c661698394a62f109404a93158166492a13cc13d04f14c4e236810104fe34426b5c7991ad5449e09d91268293058c130825d02913f2e7e5862aa61f00d4130825b08ee4c3a932c04124c942de01a90b6a623097c12d80330365354e2a2825f04b600d40d985671aa54c3e0b380e0a1b3010c86c530d88ee45aa80bc25f04b6405a8b3c25d04be459a904c05124114c2e20883d7248141260589048a61312fc8f453078aee42e428c5305846e0952981c17313194c0633286950b1e16a297fd14d01154bf621283caa5f71f6c3c552f9a2fa3c62073c0e700514bde02487e4a5df104c9775037874240da97ac42508a94bce2108f52a5e308bc12a52ef8a4a10f2976c56d21d14bae24e83caa5d312741e452e7873612fc20c83e8a5cb1c1c31552e3897e13a2970c40d0aca0ed296fc46d25bb10342b283b0a5b700fc1d952d9897e13fa96bc15702b603140b952d5892a432a8aec421012d43fe2eb819d2306092c8b2504980b241248ef92688f530ccc87f4633821245743d4848e8c5b18cc1fc862ca5734ae40ca91fea5a703140a94629892e1462312c6250c52101a37ac6870d9e175437a52d18d1e09ca836c16920d904c627a8130a59f079430587dca59b1a04965c2cf0d7948561689214a5930b3c36052c785961b02962c2db1f453e2608382c91f1246ba961c4ad01f14b06084812aa57f1e1c3b752bd86ea08fa95dc68b04e54ae63428270a56f0b4c95ac69f05114ace3a391fea5631b3c7fd52af86fa1c82956c7290d961c42955c3750c614aa606d91e89f6b19fc7da52a786fa467a952c2d50d46071c14652a38a8a0eaa950c2d90515444e20e91128ed31fac3b4529f801202628efc37b23bd4a76253882a9fd300ec7f4529b85c20aea94cc33d07254a5e12a82c704ad4a561008258a52714ac220529185ee0902947c41b21f903060608107028d41ee026907aa51b41a4770528b80ca00a2944c277041e074a943c4171e314a161ff8634a5071884329528185b60e5218fc389063d47162df91c4a4ff0b8410a527d856a085293dc2d7050d49e620a8440a18710b4861527780be022293ac3ff005149ce09d808ca4e31a64482526f8e6a312a82ac00f20a949b620d9240a4d71094811526980b2116a18fc6ef063d499e16a8286a4cb09fc0e9526382d640ba930c0c3026603fa92fc43501514976292925b8826110292cc41508263b7a8c4c3ef2311495e1628274a4ab16cc2ec525384ba0d8c3c2525183c615fe29a857ea49f0cfc380524d882a18ec220503f8126135417c903ea49719442058454a1d3102483745bd8b6616f4874511380aa444c04c524983ae07540d182810cf5491e01783d90751491620483b0a48714d42db90bd0fb9490602883c2a47f1b6c8d6523d8a9a175a91dc1fb04a948e62b385f8852314bc8ce40cb819611aa098c10b0fa504a609882910251448e0339122a46f0e247445235810a0b840a05233884a109c24d4f2b830e056a177c2ef1e5548c63f186be9fe310a47f8522f87b2012c20b8099012e01dc904810706ce07841668f8ca45b044c258521980a20f5403a507b809e3e3a0edc04120f6076a527d18b04e9290690c8a4101b2293a604c6490885293e06b8c089483285c52080dd149d48ae29a8f2aa453019421883caa19710bc8655227958e2b241d38acea44b113c2d752238d7e1e243ec503fa07e0562910c00f225d487e20a921d8c8610fa90dc04101fe008c0ec43c1883a0f0290cca171566036c5645217882e10f290ac6830d79484e34e86faa423142c907c37f0e41483635482d1020e1df25c5cb8b241a2a3c1848a92a41b2e2c185830f16f9482e03283cc97172a445bd831517152e1e9058b9b170e0c245c8520ba4162e2c1888b7ca4170c3418b8b7aa40703d4901410d82220434014520987b200bc03a5207882e026284fc421213d481608b8028a4071a941465201953a2a6c2ea8aa0a3ff1a148ae51fd806a0ea28fdc411087d47e620083f723ef1ad4359862aa3eb012c03b51f3808203e21d5c399075547c6847808aa3df16cc20a83e8a3db191c22051eb8c7a17627f6c1631fd947a60b384e4a3cf127c1e551e580aa0f0a8f1c37b0481046608c810f010d478636c8300a3bf021c04481e9229947762158452878301541e051db898a3fca8ecc13904f309e407c51d780a20f028eac399006a11dc0b383e90ba60eb28e9c5d104491e063b58780a3a3078c10246018b3a075a2fcc5f907e218028e7c5051ea91d6608482c302561d5c3ac8f5d1f2a122c32b8272a39b13440ab51cb805240640f782baa3931b5436b840686d30da438751c7801e00740ed51c5845e08728e1c6850d7d47063688ffaa37f0ce41c851bd80ca10c47a551bb8d961c3a8dcc6ed1d2946de1be8621048946d6341812b1f62) (ReplayFast.packedGroup 6 0x3a7a780c0591e424c44852431d89760c742d74ec3a76e4ec49b28ec320d24e247804ec39d864ddc3218ecd1de63ccc6e84ec3a6ee19249ba8603006a47f43ea868d1d863ccc9c05375a6ea4dde8fd8e9ea6cb4ddc9c493b126ee3c049b2538385a60aea780d1571e014d960d393652706190c77991011ba14e0e9b2843ea6ef4ec483493b90c92180c0d3803523fa1f54346938326ee36fa9dcd3291d3d4ec69d891612772191c90f843f082641a475753b9a7724e249d8916127723c0690f843f08263c029dcd06927634ec49dbc647276b47f421f844309b640aa9d9d07701193c8601e8f20a7633a7c9c691fa85db0bb48e253af890a0a1407f53ad8c42189c2d353ab8b66185296cc48902ea4b620b0c4c508ee0584272503b80ca40ec8de53a9a0d236fa9d3c6b70d66146a8ebc05123ad4dfe9b987aea3af00bc8eb8076a4131b1c15d51d7a3ae0f0c904810926fd16ee2dd85bca74b08941aa53a38d6212e29d0c36f04814e7e2d990eaa73b0e6426183e8a73716cc20d83e8a4370dcc39050bd80ea01dc09081fb2435031e23f80c68993132485e5399800e01247a5822b22c94e5e00e935ea72b124433d53938dc20c0a9c8c7e51d5d4e3e2958ea29e7714ac75a40c7818e3cea9c6c6491d694dfe3e98f9f0fcd1ece92987b29d874dfc76141a38346150a9c5d0130aee0f329c4c6490c863c0a9c3c1fb03b14e16236921aa7074dfc9c0d0691de94dfe2088051248201dc9bec1fd26dd4dee8638daca6f307640118100a6ef104484593758c92374a9b9c7bf0aa1482e218920aa07710c481d81f507994dc613f921a92131f14484536f9e0e1f743e287b8827301647f44133827204ca9b6c34303b1429601e90a4a2b30ac48ac536b862e4ae29b4c19922c94d9e131826703b10a1e0e082d506860a1a9b2c41508223bca9acd359041b15dc8094207841a081c15d535584564d529b1d0470c614d860b58158a6bf075c0ec827f044d4d760ec935b8a8a3c9a9acc6530b514d5e08782ba826709ec8f9411f8266030c08f53558b7243329a9c37504814d463219012a2e700f4106917283a7008c0e9534f882a1da29a5c23d214d0f4621883d0a6934cc41ea8eeb22aa3b026d8d1511b614d1e2a690ff8b7243fa27fc435030e13fc0ad5345874e13a299dc5b925cd4cc66d891551b911da631e85b3045e176430b861504aa095c94b92ad0ed24742997c22f0c2d4cb62d983e8a6573ba41ea8dc68e0b41fc2c48704a62310d49889033262708f411d914ca623084402c818d0142478c8a6523d8b7248f2987c0c502d603ea934c20b0b1216b2382d07f01421c1289cc4372271077610481dc819303240ad51398422016401e808b0422016489c823b23c716243825139827e453483f9138a2e709ec0e951679ff61d4e3c18752a27b1c2463a5137818a05ac8f9510989a24cea881c22f0b6618f420f8614a07740ec8f191bca02716fc11786149ee700f41124e6f82ce3dca6e7c1d12279366600991089ad705cc99d816e9aaf01848b94d53898a058c2734d3b830e34b67868d118036056a686c3ef080217f21e8c6b50d6e01941e84d0982d2059c7184cff898a12fc6cc4cf78a4a14ac6e74cf59cfa18fc73f4ce18a5636b2662c41508223a825c1c50b0a2612d209ac0610316125c0618135023d1fc6292852b1d611d562928eae8e1f1ad41e8465d833a44da32cc41b23ad0ef613f81db03aa0c7609081fb00010a5626284bf1cdd0526134826502b1015e8b38ce1077a097c02b814904ba088410c822b24d2343480b8cc6829319640a48d251a020a5401a839904be0984006804904ba096c79882190456344418e8d3b049a3c340c393468cb34cbc02b82211a4a197401a825f04ba196410c465da68e498c9a5465984be096c12581ad1a19015e8b3805719c113fe00d80a880af015c1dec29504ba344418f8d3e864314bc28e429582d2344202bc0570ace015c2a293111a19015e99786590642015c215826104be00d41cc800d261e0ef414a825d04b613fa1dec04904b605746868cf7018a010413f91f3020212841e58b83077a347232cc32107321964809846d02924c3c6848cf504fe07540ed81fb024204ec0008cc48cb30c8401a83a90cb211b402b82950dce4c3c32e90351a5a498c996465d99fe355c280c0c502d6140232cc30702ba4cb468680c500824c4a280c04104fe0402190c057202e0c8227fc4ff066a0d1c5bd44ff84ba096c547832f15210c86663829781624caa14ac6510bf10a4e26a910280af4cbc1908d250a8a459c32e829704c2196414a829304ba097c01a8399001a01243ea83d907a6015c3aa87f10f66123498e8f3104320f8c1f38d53045610dc0578175030e35ac27f85010a521c3a190cd25269205241908d01268a1b9c99c863704ba097c9a38187266240ca9a4d345269234929a6c3ef080217fa9a4c63702924d2c9a48d00a6974c3c67b534982d640bc9a3d25d1a594d162fc86e7268a0c8612e825b1a2205a419053459a4a05249878d3f1a0233dc324852b02d62ef48178530a687124c33d5341802e009c0e9533f886a02ba99ec27703a94cee062815aa6730fac1fc85fea66f1a8c14453358d6e046c15d5333869a05341aa51858d6a4612998c22b04314cbe0a48d00a12f107c84b532da1f633da995c42b2495))) (q (q (ReplayFast.packedGroup 6 0x24440449cd85520a7c1c6843905564e1c68f805f00ca02ec11f89cd19c54e1e689804905520a7c1c6843904ce098c8078ce300b202ec66489d7137600ac1eb80770be64e1c11153ed85520a7c1c6839f073a347c68b83d311e9355684589df8c9235024e6c22d1399275e132826313ae277c18889e899bb33741008d54a2f30f9c27449db81b6276a0a4c2a9055a0994134815322f205229f5c593096d4166133826320b13dee1ec8f7aa7d31b9c27344ff89a213fa9e8c05927a12ade56b8311156d4f9e01d813b20294f9629884baa6c311b41db42f9818a0be49b053e38eae3d7424553e18ada4f7e0218483076d4f7628e849d0a414f6e0c380aea30313440c39180a7b31f6c3b253d78ada16ba9eac4d1030e05529e9c0c526c14f461ce803f20314f3e01f9048a79b22640d588a4a7970fbc38385169aaf10d46ab53c99a6a34e415d53c782da26329e2d337256a17e29e1c10f03254f0631b843e9f0b06ac7d54a8f8cd63e123e6c7cd1eb62e2a2e7c6650b9d1f36547815915261f3418b8aa0933326644c88733133d4efe8bc8158a77b0d0c07f510383aa366488152fd80be4bf25bfcb2b03562dfa8e5d1cb03e60aea9ddc42508a14ee634986fea73b05a46f44291884e0a428ebc1690dde40d2302d1fb08224c2c8eb860527394dc620a8e1aa42f00d43ea91fd1dda4dc490b4db18b7e36c29dbd2d51c3d48be01a922e9b37427c6cd4fd18a5e10947e853b199021cfc6215397897e4e5a9d5c1f50b4d4ea60b18e5ca32f46248cb53858276263a9b8d37127094e662698fdea72f1c2427e5385a3ca0f047f58f2303ca1f747cfcf9f02614e0e1b98630a703017c7b2501584d24052859c16b21654dde35a86b10b594dd621a818701512b763808adca6e33c8c30591e48a7f0e8c29f8406a08701049b3801d00c2410a9b4c52f08b14d8e1319382a6bf1c640639362a3c7018c8f153598e464ae29a4c10f02814d1e38390610e5e1cd44ff533189aa0bfc0a9532b9ace0f5466c531d92ce056a989c42107d149b63768f00a4ab161c3cc842f2196447c2d684930ad61b1c8238fcb2245465602f83cea2a319c437d51398d361bea89bc6b30c59440e1978158a203008c00a8100a0671bb47af501187ee0fbc22a4f018c724952776c417087d37262d9863b0bad36c62118d75847240426b8c29302b5353e21090b49a97105c97c4d3b99b61a6c2d74cdb8b5e16b429c85748abb15ac2ae867a99af04f424284ba998b1aac3568610931f09fc89b478180b202c479042858d860a1424286a68ed315149c24103800e040a3aac27f217916f610080008aa349449568612899711ac82344c789a234ea0cfc13b2149034e26580d3017640ec83480d381a6067c2658755098e4cc49a48f491d82352c6a78ec70b66106c9ce44c78eaa3a6c3aa84cb01a6067c26383d5073216e498e8551248246541f4455188363aa2263c1a70732336c66b8dbb1b9216cc20d939b1e5247ac366854b0a8e18f411790130ed2095494b91d1098e1e02264c4bb08fe126a173c6c705cd11ce37685d885e316e4863427787aa421a0cfc19f01a61d5417882771e9239da178c755099636c20cfc19f0eaa132c6d2827787aa3a6a0cfc7550996034c05d8437075615140cf827703f636949cc902684ef010405d9397008210dc7a5935f04564da20cfc755033e38da10ec3370725067e069875509960eac2a3854b23fa00d405d84370c060e64239819f009208740fd90271b4908760308049003a003c2a280bb015610dc82a81d904c6369403a8d2b01b20874819823d04ed08760248603204e07f469280bb044e16e41a1832d05e2263a0cfc0a91e9608ac2dc931d22ca0874003819f1b4a0bc681380751a523a6c101812305e239640c38ea5083249041f484c90fcd034e26587552656371c77480d31dfa371c6ba8d71006a106c79991fd24da19643ea853508ba1a342de939c81a73ba47998ec500a200d41cc860323fa11b484380750faa44040fd81fd0242151434684191dda4dbc1e2845d0212122c3d787bf0aa214dc00680d31989132e3aa84cb1d4e41a475491611d4a10c402c83cd0aee440a761d07f214d132e3aa8ec31d36132c754841b0c7a3ca48aa85451cee08449ac44cb8eaa01647618d2b1a4e45449898f0d006a04ec71b8d2b1a4e05d47808ea50996396489c93469e0334ac6938f01268f4d1c73b51518eaa3b0c02c90a522a239da80ac26301fd09de113827705753b0e3aa8ea6998b4dc472646078c0e13f23aacec307a60f643aa86430c8e33149d48dd0998b33143aa86430c8e192480a8f02a6231a6c2ba50158862016480a4cc58eaa191c3248ec307a63bd23aacec307b24c443aa80bb198a019421883cd237a41a42bb822b1b564d3e20a93aa998b1d5476183d307b2368a3aad31107320164662843122c20f342bb934f20d24ddc209844126ea41a48b08754a6ef3abc8aa8e78a69f3b0c662843100b20f342bb916126220f640d39069269e104c220852920263ada9a7d34f1d5d4dd62d991ef09e218429b2d3471ce933166628ec307a63a7420984410a523a8a662c03526224d1c76183d326224d9427683d91d4233143b453659cea348c68f8f00a6233b0c1ec8da926223acc20a931126ca3acc218805927154d9676183d31d3d4c4676183d320d2) (ReplayFast.packedGroup 6 0xe5217ac36305e94a161fa9284a9231f6c9645443a90e510a053c059014d523e4ce899f0e46266a54bcaa1152e2a8c5488a8d153e29ec344872328da1f5c9654fad9f5a523616781e10409522e39c872715e952261088d98a8e702142d549f582ba27d4a39548787d60fbc28e548586e2064a57bc72d15ed2bae5738ae90e462baaa41d4790e6e1c8c57854818342075aa3fc6b10d6a16aa83ed07d1d0951f62b385aea8f71bb4744547995de2bcc3958af6a32717f46869192a8ef0dc49df53638d660dcc9b1547586de1ad40fa9362a77f29dc0c74ae392ba0502570c0ef02e529e63918b6094ef4efc0a949f589c2137c4fa45738de615ca53aca7514ee2b8427d8aea94ef13dc27a8ae294eb29dc53a84f314f12656a39899709b62652a39c99d13ee137450054718c164dbaa37ca991542136c54b545f879a126a073c0f301cd07ae0f5945ea4fb0b8491a808524f951b636887eb045e0da2a35c621048145b683b916ca8d350247465467899e15a2a32cfcb233d518e20b91eca53710dc02c80ab010e02248978111253551860e09434a8bf079c014545d8d021af2187c30f01ae4b42a2dc6db0e3551661089272a8af0e6488854558a4e47a2a29c64d23353d0e04884371e8551462048f368adf0d0438041b58d0a47fc2b787d8835f00b40394003836a000c0d7453d8a7a0692a27c6630cde15d2a26c10f2897142c0c9544987763702a23c2af05420852a22c5c508664432a0ed41d0fc9510e2138450a88316142a1543f893612e29aec40b26b9475625f842123a9156e1f7855aa2db0234044805d2299156e1ce916d0ab550f611e8f0ca877146428d84cf21d950e611d907ea86f06ac984543585aa4ad29ffc26305aa0aea5dcc1c122652ede3998cb6960f10ac2284aaf955e092c5784b038d0a3f748ff4b0196022edc58184fb17852c065dc8b0109e62c1a5dcc4f509ee2ee27abd3af1eae4ffc63a543385460ad49fa8140a32b017c01f90d5011212842ca9194a86302ec8de5401807e4ff602f808aa75f1c1ca0053678e5e4ff29aec42926b9478e10491e299af193c88f46c58d8a335a142c56b05094a2e02093aea137108c84d47bb818a1eea82cc04520b1490e348928a823f016c08f4d2780da349a6b9c06d1ae5152e2a59242a4934d9c924542f8db6101aa16d211255e02b29cbc41f272d0ea620d83a8a7634ec4642542b97ea4abc6585429840200aca13cf39000e01caa12c56d12b94d3e31d934ea7370e6c9cd542387a6485aa10c05f1e41424602883d726164244813541f8f32507600792e08b773f2c11f44c38c563f2c83343a9873600bc1ea83a90faa3ccc261846f08ea16ec1f4541b893a48a28f5c5b323d550661fc85f6a82f0f5488953f580864fd204dc4230135505637686f31d19433e00990ce9947328ca0a8c570e7e3292a0ac7250e663152651cca118a61ca4651541388ee47a2a08c16709cd4db69b681d6a1db1884876540f8d363ea42ba540d83563b2e3938ecaa817007400a8088a8131bb481a5407a25e0902a02d3ff1eae500e9ff9402a80350147ab93ff2801501639587330e4a31daa01c73f19814ffe3a2872f27fd5006395872318e54ffe39d8cbea7fb1c8c3968c62a7f71cac3998b98a7f32e5c5e5872917994fde01a83aca7eb120c83942f989aa0be297cc22d25f14fce06980b48017002c79853f19ad647329f7c05f079a165404453ed873213141f45375a6ea061c27f806326a602b29e8c5b30c7a40729c3c1870a394dae92987c30aa94d763268456a4f3190c93c533f80b24cfa2b9c5730bb548c6083925324614c2639d936aa31709c48c58204a5170b0c06d8274a31b1ab429a918ca48f491c9458c610e6632d2945c7310e9231e2923c7450e861cac6324111821e044405451638e4627a28aed3471405150e2e38542981314ac604512f9e960dec0545075807a44bc04545098a12140c203411788ce045c0665031809645727a9c06d1ac135561b9836d0dc926e601e89b880f3024421b80791e19343e20b903899bb00bc3ea4b7d84ce098c02081d893bf105c7a949d7840209524e6c09104ce09a41cf928a9373099c131856722c526ae292930880db01b469a806d087226ac069826704c6191c4dc89cd135a351c01e821126b9273621c80bb0c8e01b44d580d3012227341cf8065237a10c41e69019045615dc12a934f20d233740228d62939b275c68f49b9937227344ebd1a3199127369aa89ab087226e405d91bd1a3d26e603684391356034c68b89ad81224f424d5cce3045a01b469a8d4b19c5269e20b8440901310dc786903101591fe678585ac877b08048c140d1881a15942fb406d80da345c404826301a206a4687819d1e6234f48af8d1f082235520d4c2210ace41d2068c06d1a2e00d4404843904c602ec66483d9248e1f5490f846d0a8a34f432580d1044207541de89b903f633e406d800081a33324155829f1a1e0854799911f1a3d01b621c82ab053e0ab4131840d21b233e4018856521ea02ec66481410ae2343c10a8201135626b44d387f912e606a4068806d00192026689880907123502404cd1305520a7c1c6843904c620244e680bb007600f467c8d0f04da088c5be49cd9a260aa414f838d13ae26ec2f789df13c9202621c82a9053e0e34404826704d24fb44e680289013)) (q (ReplayFast.packedGroup 6 0x1a648a54bf38f7e1dd25ebc10902592f06084845d01b612347cc812c949f1a3c0d58a4f04092ece20a863f25252ec607d80ff04fe05ba5d6c3d524812eae21390709723099413484d11e552df62a2846d21792dce9d7940518f52cfe26c939a848f091c3288b3f05520ab4155829f27912cfe2dc863708e63502548c67f291a1c8c3b687e3259510168078d6c848f1014036824703f618dc9788d7694ef17bc391890a848f01b412344478a6a1f1c3c48554848f29dc202863704c635dc1238cd90402353482c8d61088e034c2b38d7903aa08841178e8508bf0e2412b444799b242a4676424788be033c53b84050cd20aac1548679048e33b422389ad137235846a6848708ee09042028d7704c608bc59f424785560aa42028095048e35dc11b8a7708be033c334867904c62a4487a89b91ac2121c6a68477167f2dcc5eb85eb03562fca548d17f1ae5117e53b840500da35dc67e8a9119b200ec59f845f016e49da22fcced046e117a59fc0591ec92a461008d4d16fa15142b38f291ae529de20282ab05520a7c329806d1aee35e4120822f21ee2c8c6a68221071e3a141c48b3e94eb0e246894995903a210e3978818888f034c4d68d60880b18dc325864f080a111a3a9c4130a521102223cd73088e1d4c6bc8ced25f20f8c86347538ea6210c8d1846319d5210e6618cd500aa210a3a9c7990092265420984170ea5265678c8f5f0dda33c2421d28719851d4e96a8cee88c7105c97c44479ae641a422390331af1111e22382f119bd111e8d190331add1016325864f1ae618dc223821120b210140698f52880b084482c915f08c610141168ceb265233a2231c4631ace33b42b4c41d25f1118e2318d4b19d5118e9948f2319d1111e8af864b0c9e18dc0368d67088e26b48078cec88bf359c7918cec888f35cc6a6923d1ac110161168cec8807144c1bf811b0e3e19c424d41d18f32003c86583f10b9a0ecc1da845f0ad106fe1b381071f1d045e2958e9082270b5c1c9833b06720cdc3a9807d028203d45d640cd8a56149c75240a787b21f52040d2fb0d7d01f6053807d05ae4ce408b8393172209fc3a9899501021a8c19c832504c60e54159837106e62a4401080cd022612c47378bb108ce055c8e6844709aa100a066c463037e0332053c11707262e4413f8a7501020ce419280a706e2074400d8a9083a3074404440a785ae029c1c983391722045c13f83251cde29dc00d8f20822f0e4c19b8339131a0b5c1c98b9104fe045c04086a3066e0ce403e84050ac2210c6e7456187420e742434405864a09fc351833904c6118c0668395037f0acc1b88157090e13542b0411785ae0e4c5c8827f0ea6265404086a3066e0ce4192833b04c62eac99c807d09621adc1ca837106e6210c0df811708ce47340ab84d5176248cc201d17128bd06fe0e881bf0d46098c20141138ea626541c9827f09621adc03e808103a206fc3518339064a0cec13190051762510c08984039b9e10142018b04822712c408b846702ae044c1f793ba976301f405b9493214e4cfc1fa849b08ce373a5d5c393066e0ce44c640a7814e0e525c8c08105ae04ec7be4b058dca40da3a9c0810ea64a9409d80810ea60b5c0e38fcc95ff1c8c4da4ae3873a0fb42fe85749523054c73749f585660e523edc72515e91d4e4ca8393066e0ce4192833b05ae1d4c99c8a8d14f62a445508a9f072a0dcc551872328da27d23a9c4ab132a0e4c19b832506760c1c16b875316762f3c5d98b910d060e547d1837117a62c1436887da8ea713843a947db85ea1e2c3ed8a97859e1afa3a9c4ab132a0e4c19b8325060e0b5c5968bb1171a0b3c3678753176a1c8c54b94910f151d4e2558393064a0cdc5c6825d132a2ec4354830705ae4d8c2528fcf03be2eac57f836305ea042c3a94a9785ea3f3c57f4a75810204ec95249f58fae4b224dfc6830d7526561c9833706720cec25784ad175903ce36e8f4081c710d44fa408181e603d416b814107260cdc07980810d4a49d2040c393066e03cc07a923524060b5c0a080812902366425584a108da04847e7936306720c9413581530a36038c7378a751c711c4605880d281e726541c9833706720c9419d82d7178226fc079923515c61c42422c1671c651c462d585af28ea3e8c54b8bad02ce113ca378e3281e726fc1c982d704fe03cc0428fcc81e703cc1db8393137e2f044ca833706720c9419d82d70e222eb40b18845244a51be06980b6908b39541ca837125a51c4654f8a9b15422a444228a7b0d021b3c16786bf1f461f5c55187eb0e460d9438891112375038e01880e2937f0e4c19b83390676271c4c684e1137d029e1b8836f014d2f061c984af178149d616b813b293e0a325e0c33706720cec5d6d46f175a49d45e04bad89c2137c5d654958e721c9c5e8527589ba2eca202c40524e9100e20183fd00513c4e78985aea69b01640574f139e26169299cc36f072926561c9833b066e0ce4a4e934d267217e416b8651072a0dc41b79493293e480c4ca5493816e01f4057534d87260cec19b85f9292a4d8c9a6933929260dc4328949aa93f084482a8f20a93b0b5c0a080f507260cec19b934d292a4d8c99c85f9067219441ca80bb06e22654a4dd0010a61526639c899aa92f0fb41ff85fe93eb018c054499593ea2652071c16701c55256157949385ae) (q (ReplayFast.packedGroup 6 0x37ba1d6c15f1bce0e746f5854d1be615141d683ff07da339c67185f71cba3eba730c15f1bce0eb41ce8deb073e37b41ff83ed19ce338c1e98def1bee0e246f48e610a8a15346f986511cba17da730c39f1bda0e746f583d51afe0f4c6f7815f1bce005c0129113217a07ec409808527ee20cc236800304d63982889c39d1bd60fb400b83f5004a42f40fd859f08aa02149fb90b708da375c07f826b000542f61ce8deb003e3d94889415f873a37ac1cf8ded003e057c2a290bd07aa35fc0cf9113a16e375a85ec39d254637aa730c0ff01b6375a0afc3ad004e005c0af8fb503b20a0434f8e6082bf0e8c1d08ce719c619ec0af8faf21533974110949682bf057c6eb8027002e3ed40ec827f1f5f37a41c48df682bf37cc7d7815f044d3ed61ce8deb073e444c6f64faf873a37ac1cf8ded004e005c88981d682bf45c41ff83fd07da0fd41a1832d068a070481f86e50752057c430885910821754124885d1f5e21221d6c3ff07da0e8c1d083f519ce338c85490bd1bae3ed41d69171050219ec44e834310a240fc0af83a8875b42f46eb839d1bd611dc1d64fb5a17a375c7da8df3073a37ac9868de6a17b42a41838fb51be60e746f583a3019e42f48ef8de70a9a23f444e857506860d2434a88cb1216241c3769205858a2c0a8efc39d1bd60e7c6f6801f033e35fc1ea88f4a2e30e746f5839f1bda009c00b9170a17b42a41ce8deb073e37b40138017004a42f413f810108da0eb48b8c1d9222707ec10882771afd0eb61ce8deb006a15141d650bd9f6a37cc1ce8deb0746005c0128de70a9a23f42ba86a10d460402854cfb50e023982484c9090fb93ed644e90bd21523ed285ed113217a3ed2889c3f50bde17cc48188fd1bee19246f7911311ee435c369890d233a1cac2548906a2270e746f59107874e23d285ece6121530e746f5839f1bda0ffc1f68ce719c6088472e8de712163ccc6bf864b0bee240c00b801f1bee1cdc39e890711f61684809c4af01153ed66fa8243045e22ca730cde91bee1bbc7304f3f87fe0ff4372890d206e1c8c34c89069cc337dc6f483930712242a72ec6f70df240da72dc1e50c1e1f723c6c7850fc6470a3b3c0ef24f505ee1b18ffb02f61d9c3c64e5986e2065a360c6a903fa3e3c3eb86c09caf0d6c7da4e5587ae441a302c3d925de1812729c6cf05e939460f482149c4b109c22684069b2f339c1e88d229a0f109c26684069a0b102c3288563217a17f2681d12f032534062058f3e8b1b01a42c683cc95bb193431843a99a06395c8898e51075239549768e590822341c6cb83d722e210fa3aad21f26de4c2a1d4c7552226340c72b8d071b2e09dc0fe802f07aa47f43ea868d1cba00bc1ea87d500a2340468283a926de4c2c1e18e5908320a4472d47559a0e365c0178d031cae0f543ea854523fa11b402891131ca22b7472990fb0eaa389256ecd071b2e340c72b83d5060e1744379816902de2b726efc78101a5341e6818e571a0e397487a8e55201e377c14b8e5922e24ca2683d1131ca2340c72b8d071caa4bb49128e5889b313648f54d079a06395c6838e591cbf191c9944d07a22639446818e570f024932681d1131ca2340c8af8e5f1a0e1e046d88dde9a0f340c8af8e5f1cb2190c20a8d071bbe482c2bb915f2026397a683cd032226394401e821124ee025405b4d03a3be3974681906922ae482c72f8e5b0aee18f42d9841f0c221c247304d03a40a365c8ef8e5d222639446838d031bbe02cc8548e5f1cc2193c2c390cb24aa19144e18459094648f60e285a4a40b365c8ef8e5d1cb249d472f92052152377a8efcd9723be396405d91131ca248f44de822102de41b44c9523d87b215c472a51df88161944212919b0a46477c72f92f50166455c9148e5b09124e5c73051df8ca2102c97a90690165444e8ef8e5d21ee397c32585c5250e396421491131cae42bc2c383cd20d23f2c034823ea22743dc72f92871cb210a48ef8e5d0b8a192c949923d052e444c6ef523da1ee397c9438e5923be39746cb84291a0e340c91e8f331ca94a4e87b8e5f250e396421491df1cba341c68192931b2e0f5491e8e54a5274a1c72c91df1cba0a5c9265287a1ee397c8ef8e5d00664a1c72b929307ae0f4c6cb90f51ca94a4e8ef8e5d21ee397c01992871cae45c48fd5287a83e457c3cc8e551b2e012410083d900ed48f6205856507624b84008839d0ca2438423e829101a244348e484d6a3bf43dc72f923d1b2e08048ef8e5504ee15349fb8e572852000c2368799024209ac06d801b001e03fc71251df9b2e49d472c840923be3fc293ac647011e395c96a925d1cb548f691e8e550a9a4344730523da1ee397c8af8e571a0e340c91e8e59279e49368078ddea47b43dc72f915f1cae48963238411088214ac7305205a0d2455c72f8e5b0a4a49328efce6121b214bc73794091cb545c63248e60a297477c05450bd8dee19ea7cbc2cb0d06469c7cb8fe68533036439d8fb5053246d2838c37320cd4166a4980baa00b09fc0209378822b0dec08a4f9986f64d5a795c68b062e09c26e7c2d90d3242548994d7988ba036c23d4d77899e145a6b6c3471f49359e084812e9ac349f40d392b8824f01c40934d4b8706501474642fd8d324a820a6c14d05f933be93e9235036e070c0864ced8d320b64146411d823a481266ac0ef0672) (ReplayFast.packedGroup 6 0x532510c1c124cd28561248ba9043a313a464cc13192e232464b8f8518252326a1b8c99061230bc5d487a910b709245f8484d8e8a1dc46494829849230bc3d48bf0904f1abc14e87b1091d1e36a1791ac8eb7008400880f88eb30b0c7d8474d8c9608920bdc14502f519be89a80ae8c6701c430f46198eb604aa28ac2c3257512d606e80d9104d0ebe0a283a886c3210442581ab10b101e61b9839505b60d8479683af1eee12d48388f5524361b6c3108f9100f2007c00b8f74896b0dcc97d8393067a3cb41b0839505b60b7c1d784b51eee1454286844f0971145628a83ff247d1456712801f002e14540458663016643b403c871c8a2b113c7128025002e12ec07c8560896b0dcc1ca82a306c202ec05b84b52436090499f44b58c4220221d7c36107e60fb41f783f1089a17c452180b71012194a1b0c393067a0c9c1b98395054a3e4c25a861906c24efc72c80250a22389405b4361896a188430d8373072a3e4c16f82db057a0a941d78f2d07260cf419392fb0d66027428a871f0a22144c2638ca70cde18cc310861b04ba3e44012801701f239bc42d8855103e21249de884b02120d843c6466f86e64bec1c98327067a3cb41ca82a505b612d404e85150e3e144c28884ed1f260b7c183866f1f22235c41c885f1272035c3ac466f813a0dcc1ca86b30c6711342f880bb1ee60b6c151824725fd187e34781ab2315145630f86190dba1c544148192896b0dcc1ca82df1e5a0e4c19e92fb24361c7490885150a26198c012801709690ebe33783af06e60e547c982db057a0a947968393067e0cf4193830725f618cc36e86db0e9a065c0c9809d014620a60ac903f0026113404580ba8e9b0dcc1d783950cde0af47968393067a0c9c18392fb0e2a145441488c926ae2132319c71f0e3a144428585130c6628fc4148f910be23f247d546338c662ac45ff81090e9918ce3428fdd0c6523b63ec91c28c67186c2768ac515822af455d87390c660eec55c466f86e60ebc1ca82df1e5a0e4c19e8327060e4bec6018a491586035c337871f09da144c3ac8c308cdf0e4c1b983af072a0b7c1938f2d067a23bc16d8f93054a1b7428a87151f22065c0c9844d013a056405d80130115145636d86dd06e60e547c9921b0a2a4e521d7c393067e0cf4193830706e64bec1d78a151ffe300c4778b0b158630f4476825b0586035c95d876f144219bc36e86db14862f6c50e8c3527460a8c7d14a438c42486c71286530be244fc1214a21a1da1c745ed861b186a28763568a20942b0e4c19383731e5a0ebc7ff8a488e9b0b447d88c0509be30021d7c3731e5a0ebc38e861b21da0e4c19f833d064e0c1c97d8395057a0b6c50a874d14862ac450e8c0094871aa412d9357158a2b045388abd154a4ef439c81bf0fae47fa510c1e5037d285650a874d143a29123a6c44f101202da1d7c393064e0dcc97d83af058a0b4451f43af8db61b743378393067e0cf4193830706e64bec3a6844f072a3eec15182db2746292c53f8a21147e1a1441486dd0d7e3eac3ec81a703563e54523916f0bd6513c5218653075e3e4253fca7f26ae2c2253fc1071f622d0c602867f1f6e04bc0388bfc94972ac450a8ac114e229fc0f1868504b61aa435f8fab0fae06ac0df8abf154a17ac941474d86e60e5416d874c943b2c345258a1c961b137c5868c05020e3ec63428fd68e9b1ae41c9833f067a0c9c183837325f64d8c7d88a4b15622b1450a8a7f0d0a1ce408386bd25721f84100874c94974de426f8a4a9f630e4c19e832706e64bec6008abd148a035c0838fb0a6f3041c9bc84df18094ef60f181e514f94eee0839252896b03e42b084b4a747186c8d8858f073e10b49cac4071c4a17c4329537981ae3ec68e18fb102554d8e5848b0b14e22874586831b26ad42f681b856b21794d5e3428fdd81ae3f748e152fb85a60cdc1c752cb8d6a07d415d52c98c5607d431852a5881a0eca93bc6470dda14ac93b52a18b8a192c3154655897612cc36193948aaf10248ee410f821e52122a9c5530caa155a8c1c03923054a4e16190e4a22700fc8394b999732444a919c49b24661472943c6b7274549ee1fb83ef08a53e660f48f98a4ef40ac8f65275995a32bc39d8c5e8a53104c29491eca49b192c8d040098b660fa40048f3ca44b08b412a43c98d6e1ad41e451df8ca210948cd4cb7996a32dc39d8c649e6b102c79a5171854a0a840cb516f81ba09ca5ccd16f17361c8c5cc516f8e5e1ca45e7511397a62e7439d8bd09f6b4ef407d43ada2de511203ec39d1bd601f4951839d1bd60eb46f9807d1f6a3d246f350bd85a60b6c0ec4fb59f6a057c013801703ae08740ec407d875a37cc0af839d1bd60e7c6f68027002e007c1ea8d7f217a444c2a68de7214a084409b807d03b1444e85e83ad1be637dc322839f1bda0e746f583d31bde25343278f291be942f61cf8ded073a37ac1e98def07aa35fc2a291131bce084485e43ad82be0e746f5839f1bda0ffc1f68ce719c60eb41e983d51bde35fc1c986511cba17dc2a285672226379a1d6c39d1bd600d43ea83ad0ca245c21d6c39f1bda37bc20883ad278245c62a2815f07fe0fb42fd85f71f5f0cfc1c94e619cba0e4a1d6c39d075637aa0afc3ad1cc20e746f5815f1bce00e43ea43ad9cc20e746f5815f1bce0e7c6f6854d1be60eb431b865123f6))))) (q (q (q (ReplayFast.packedGroup 6 0x3a64464921700f9181675583ff07da0e7400b801f004a0e7c04a8d3f1a863a8c74c88c9265200d48fe863708da1f542a2885b0bee43ec3028e3f1b5a04ec07f94611ec9290e16d8fcc942b138447b491fa28e23da44cc89d06122262464c39d073e3a8c1e98e9890b7034c7088e5f1c41213642888dd0626242a414c2a51fe91ece55b8309062e2b123d2c5c508522b7237ec4bf28211b0636086fd17861cac5df4797845a381a3b3c6b109611bf6398874317a11b065e48bcd0e5a2ef235ec9c31346092c4db43ad875a10341da444581fe3ed4899443b88423c62207c63d26090e5e1708f98870b1b4c1a090d686371b64381430b918a1cec461430189a210d49c3429b8a1614c214cc0d7062a09cc3bb8f951ee21e4478d812a824f0b0c34781ab04ea293c3bb829b1ee2049a147c37106de02b2143c6830d7d07ce22e8bd70f4a11ea098c2df02624ce45f84131975204c452d82df03e62d64166824b192616742cb8c89191a0e4c1ca9299064e0cdc1b88adf185e304c589825d061e28743b741f3975204c452d82df0b4616842cd8c9307260e546448c8d064e0cdc1b886ad03ca4b3c6178c1316261f2c16193ba836b0b0c06b868b06363e720bcc68f029b0794a384131895e321c0988c1319aa2b7c25684dd18f904c609884af190e0b7c256839118fa137456f84db06823262098c17916b20b042578c8706de0dc41b68bf1162630bc0f084ad094e053463e8c7f02621abc3d941798b46324c2578c8705be12b42d0859b094e31f46448c8d18fe0e541b7837117e22c4c7cf92ce829f09c45f98f06829b041c0858a5b094e31fa074cc97189e0b2c074814f029a304c0bc8c990692213458180cf02e505e60a68c13029e03a464b8c4f2612069c0bc8c2f0662088a0bcc73b2612069c36791d3036905360a7834301d204bc64b8c4f02f2053464c873b1d1905e60a7834301d2313c64982871a95053e074812f192e313c0bc8c9903e6304c39d867f05961af456f814f14b612ac180414f8e760b2c3f18797235e2c4c3f08f711242247c14c838b18fa0d5c1ad83590d4a12745f88c2f18fe0cb49608f5b019e053c147828b039606ec15180291fca02744f941f3992e04bc0748adf02f2326462781f30603138463e41f38e7619fc8ff82cb0fb23e5413980d70956296a0bccadf01d204bc64b8c4f02f2324c18081f318f90c063a282cb0d061af43ec8f9522de0c020f9c2cb03e60c066098287947e093c5ac417995be03a40978c97189e0b2c0a68c1302f231f40f9c4ab093a296c63f81091f6105e664b8c4f025e03a40a68c130d0a2b7c165874b22dd05362f786370a46248448f869f068a1bf48d291c9081e111421d8e8481d3313c64b80e915be05e464c830b185e1ea45f88315182628fc1248b5881d3325c627817919320c1c165884d01d246a46098309185e1ea436c8bf1029a32244648b590ee2324ca2e87d70f8a4b3c0b98c8d019e07b417082cb28ba1f647ca89f324ae02140d38214829b17cc84240e9992e313c18381791932213452d814d185e0c2460980e903e62c4c0838173019e03dc8da8c7c83e705e464c8a5b029a30bc1848c13147e2d644f9885b05420a8c050823e81d328fc5ac869f04c6296c64b8921123e45a495a828b1912072c0dd80f701d24b3401487e11ee209245f881f3050e2c4c1bd9335096d0a1e1658384829b0c1c0bc8c99109a1b648f08b13050e304c51f814d16b10a1e0bc8c99060e47fc3f08f71234e435c63e4179860e0b2c39d8319062e0c3456f8c13185e0a1c52d814d16b20b5451081c101ee0a2463e8663242a0c043f08b131ee20e120a6c307059605e464486a3039a0a3c07b8c7d242a1f847b8824917e205345898385820e3e820bcc307259a1f5c3b0838505460a841248bf1029a2c4c7ad835d020e050c0bc8095047d0e1696687e11ee2216c18382cb029a0dd458982ff020e198c524428784c6248448f82d701de1d9c8b48a21034e072c0dd8c8916b2043496681410fbe01ac3b591d1291a32345f88375259504be6278397182604bc5d48a4b060e0e1464c8319061a2b7c61780ef120a0a1c3318b59049245245f84385a35228fc56f8b59061620a2097cba91496291c5ac8c87189e296c64b83971826290c3f08f710fbe1dac3a38385142a093c5f88c93025e041c589814d185e0c3464c85ef14e105363d4814d19320c6456f412f859604bc360825f04ba0862538c30705960e1450a8bf113e61ea4617825d0452069c53886c1025d29c614d8107040a2c4c03580a10165292e6438c4f192e0e5c6098a430fc61e5c3a382cb07160d646178ba9065a3a32523c3971826291c0e08ba894933e841454a47872e304c16a8c87189e296c64b8a430fc61e5c3f08f710e8e0b2c523830705121a9425d4a4787163c6c1ad812f17e201ac7284a43989e321c3a392c6872f325c6438c4f0e8e47fc6278c87192e0b2c34283970fb23e5413980cf04e2069c5218a5b04d61d1c4f98d6116b2093c4648c9319122ea4522c5eb0449290e1cb86850e8e0b2c8ff87d90fc63e543cb8273235e0e2c06b8b1306b22b7c617814d17510e5e3a38921123e0c1c18b83091752326461787a90db22fc48ff87d91f2a092412689f316b2324c2f78229034e495c0678cef14b6490c1cb8c7c947f0d14a30414d8662) (ReplayFast.packedGroup 6 0x488c2a74ab987fe0fb42fd880512bd210643f860d04a601d42f48ab90c1a05e41ce83a10d660df4369919f10823f7a43fc25310fe2272525c2d1264521fe12988810c1a01d41ce83f5073e17bc481887f14e224342cd873111ea4a8447f88fb0c12128c76c83bb11f121fe129860d110228fc46585f311fa1a3c0bc85d107460e741cf86b31e160df436988ff233e14d42a787890fb2470c4838693206e21061488f528c1b05e412985d100ea21fc420860d157e192c2cf859915ba2b7c5258907113623f4485838f255e1a1c29a873910d213b42a788fb0f7214147ae88f90776042c2474a4b80ea094c43f860d1496210461a880518fb25ac3948968986b05e443f807504a6183455f864b1801221e1ce839f07123b3a43fc17904a6174403a83a3073e22044498b0317b61cfc3a08f0b111e2224446864b0b3a484495788831116219427685050d0e14d4443854f0776042c3dc8f5d091d05e61298075073a007c1fa8179110221ec43f889317b61cfc3a0888f1112192c9088bfe90ff094c0bc888110f621fc126888e90ff05e443f4bff815e2c2a53bc6d92771226e4838a71121a29dc48148058e761cbc4b785ef12c905e6129807502f22014459889b0c1a0c2a44dc0751136231c35983ff07ea39741548247048a230431787450b36230a44dc7330e5e23042d188c2900b05e4129807507fe0e741fa889b100a2ffc35885a31cba18c41178d62900b0e7400f83f50d66201472e80af045a33a25ffc39d14e22ffc481890d048e192c2cc8e5d11fe183c6b2480587fe0e741fa86b3143a3974325862f055620147a94bff94e22ffc397895f0bde22a25ffc9650bde22b250ec37f0489226e1298075073a007c1fa8bff0c1a2c2c057838f113225a43a3872f128e48444b7489980ea30bc39d8729242225aa1c7c0751216241c3918739121a484447d417984a601d40bc838e8c1b0ffc1f685a30b4217da1c7c39d003e0fd411187971082227445494350e8e1cbc3a288a3115a428c78e889b015e22649128dfe82f3094c03a838f04220fd450e860d262a0ffc2b383ed0bf6518410481a70ba20e7400f83f5015e20140bc8b1387123a020bcc903119622cc47e817911fd20161d183f5073e163c8ba8f1d2339183600f83f50c1a02d44058817049a201250ec2110ca217bc50e80b50ffd287600f83f50c190e3e108856707fe0fb400f83f50bee19442d1838f0c1b02ec7a5438f816a2c4a129c393071e1834420838300ea0e741108a1d0c0a2ffc75f8641045e094a618cfcf015d2ffe1ff83ed07ea192c31785950bed287650e838f0c1a210419382db07fe0ff41f6839d0742007c1fa839526720aa41b983710dca02bc7ef85f70c6e192c87b92251c0d28761c782db13e921061ff83ed0bfa167ca4b460d871e0b6c30683948f2f0ffc1f685a30b4217ea306c2b3055239821c7c84110fe0e3c44a8a1d073a007c1fa888f072a0dbc1b8917510f602bc3068796871f28744208373071e0cfc43c4a1d90820a9c14f8e6090ff17bc43c484180ea0e8c1cf88931862192c42088910e461ce444a888906e61c7490886df10ca21fc12e8fa305460af416e82d30b1e208443e888d23861f5c50e824110f5210603a8c3111260ffc1f685970b3a0b7c2ff884117fe0e3a420c33d1082137c270888909522212618c893111e1cdc39288911ffe22525fecc3117fa224a618c88f05b6240a602c6850a6a3012617c73b0e822512609c8390e7620aa602c54f18071e244764c0186fa412a5ffc88d073a007c1fa836f06e60dc443d8895250a02bc307879697fb1cdc4484bf385463d425edc8930e5222525ebc52f0e3d2d6635986d3206d2d0e15f8f2a8c6b0ffc1fa92c505b64ce431a4b139036206439d880a961b246c48e872312412c2e117879686170c2c4594b039606224a584c8c111861cdc4624adf95be2562581c8810e76224256fc9570e7623fa56ec8f512361cec48e4ac594e225944af872f12052b0e03a8fa522661b4c5384aa587fe0fb41d085fb154a1b4c7ef4ac187fe0ff416f8d5507212afe525896312be1cec4814abb957625144a3873712852af6430885d0e6e217a55dcabb12c61d0c4b44abb8e7a1ce44af4ab994e22594397895e956f234439a88da954b22b4453872b115129c653887330e8a25aa53fca7f0e661cfc4b74a7f92ca1ca44b14a71921a1cac4834a5b80e220ea525c8c912161cdc48348c98e8a1cfc4b4485b8e8a251203aca4b1192216c03a83d51b59293e352848680eb01d444f48c9873e3a8c46480171a8a3504824900f1bed232675588c9073a3a64208807507fe0fb4a11908b075637dc31b85450bf6034a302c2db267101f600b801f224901d61cf8ea300fa35046a2839f1d46292c00b8a4f01a601d41ea90491b5901d61cf8ea31496293c75a8605006a005c01291fd1e9211b473f8ddf1b5a014403a81211f6a43ec71f4a4f8c0a292c1cf8ea31a82351401a83ff07da088472e8e7f1e6643dc6d68eb7052e192c75585f707a6443a525c39d1d3129267ef85f68c0b1814524839310b60e7474c8a4b1b5a0f5413b824f11e9292e52580b100f9292e31b83ed07ea1152524c85b0c0a0e7452488171d3201f40588dad07aa246203ed00f00f929263028651044d291e0f6858e90b70e7c75146059d5618141ce839f1d46)) (q (ReplayFast.packedGroup 6 0x211440e8f7f01f10cb628589668653005c01280f9095604020bcc35306da0e52077c32d0c960ca412183291136158c2a7832d0c9603bc0bc8075073a2c2c45788c51186096c16086850e461ce446388bb06e61c7490d850524221b7c45c88671162042c1b183950d520e8c1cf82a30b1e22fc0f187508653226c3b6832d0ca203bc0bc81fb073a005c00f802506c20c9c1b68329072a0b7407c808b108a02ec4c64361865a192c07783610c1b0dbc82e933886c300943b680ef0ac60ffc1f6832d048e192c2a7889b00ea05e452d860d0bfe0cf432881fb073a005c00f83f5015e3d2c1b892111e5a02ec07c806b108a0d84430885f10922a44431460d87fe0ff41d0801f07ea18341ca82a705463f7c12086e5242202ba52dc6510c960e7400f83f511d20dcc7d182a304823d2c03c8117114523a64748a5b12921c8c4a34a5b8e5a1ce44b748e992d225ac393894491371db42b1832d048e03bc19b82d3292e18341ca476d872603ba306c3ff07fa0e84159837306da1b947ef45638a9e0cb4325824701de05e40fd83a3073a0e7c2f785e90eda4adc9e68d491cba2fcc2c785aa8a9f0cb412380ef0d62398419686b1048e153c36190368a9f0cb4077859d07fe0fb42ff82df07fa1832196c0ef0a9e0b7c45983ff07da0cb42fb85630a9e03bc16f86b10bfa0ff481b860d95820c9c30647c3873a21122a7c3ff07da0cb42fb80ef00ea0e842a788e90f86226c7ef47c38f860e4a474c0ef11670aa41ca489b87fe0e741fa82b3056e47dc6b28241045e2c223e1c3ff07da17f419383fd0c1b3e8c372454f87fe0fb42fe80ef00ea0e7400b802505ba0b4c1c9833d07bf03e44228abc865b01d419683df0a9e0a9c14f8aa48a9f03bc0bc88a704964ce444b43df87fe0fb419685fb02f207ec3b680ef002e007c1fa82df0b26229c12583df112e3f2c88c8f2d011618321efc0ef05be1ac40bc8075073a092c32088971ac6397488c432d9f5e03ba129c69d090d03be077817903f601d41ce82530f860cb444d86b307be240c55f824b0c8239742f988b3275a358a1efc17901de0cb448382cf0d5201d43e1889b0ba217bc2f5864b121623f41c787390cfe21a447d88e90f8243b495788ff0dbe14140f1853511ba23e42a7825d07bd23a61ce801f07ea2ffc459432d84a61f0c110830701de05e42e88075073e1ac447482470bde17ac3288597121623f447a88ff03c614d452d86870a9e232c3dc832d06863cfc3e2878711ba21449288e53077621a420188f894b70e741cf82c10d1606ac75d8ebd07ae462a474c6b104a61f0c11080ef02f20e74481824b1166296c72e860d05520aac4748f5294b703bc48182530f8608840bc81fb00ea0ffc1f6839d002e007c1cf890b0bee1cf447a88fb10fe12bc75d808b040236ca3e1c0ef1139094e077825311391db6013801721b9094e129822287bf0d8c3df810b0efd094e07783df1216094c0bc85d100ea0ffc1f681a7039a23f42fb85530f861db455c88b31016296c4838739291a23ec617c06b1587113c05d4a5b87fe0f7c1f68253039a17dc2cb8a5a9573094c0e683ff07be0fb42fb87c114b703bc12981cd11fa05e40d385d10aa61ee43e288ff24a21e243ec87c30eda0f7c485868707fe0fb42fb865114b62ae454b8906957323d41eb83bb23a223e4166929c94b703bc1ef890b00ea1bbc74247c187460e7c30e8f0887bf094c07781790ba201d41d1839f0be617bc47e8903049619043248a5b1166069c2a987b90f821f143d087e711fe3c2c44d890d0e6223d447d83df095e01c4415425382f207ec129822294b701d48998ac3157d21fe4858075157e240c2c9873d11fe23ec1dd84a311f1201648c859d15b9197652d891c81df21fc1c1817903f601d41d1839d002e0e8400f82490712093c7408d1b100a19742b385631ce63dbc1008da101de2afc4b18741011612bc4a140ef8ac6159c00b801f0bd6022c1a6835105ae03bc146465d873a345c1ff83ed0bee42a43258e730cba3a5a402c39d1a2e0e247408a7f100a192c63e8e970b3a42a432e8e7294ef29c44b78735128d29c63a087291291238e61789690e8e251a402c72f100a22b2443c24120c521fe1ce88411a36345c72e460d873a183472e8cd104023522420c39d1d020e2403a460d999e08046a34253804e005c2b381d882f301d41ce83f502f2183443f82530d621a4c55c88410952127c8ce8f531cba40dc53b86d3156e35dc4438a711111221e1ce83f50b46166c95088e31da23a1c320870912c9210655c86b1110e210444285a30b3624ac48789290e920eec49284a312452ae634986b1004e098c72e903722661b4c2b387971b9e22542f78733111d1e5e5dc879690831ac444386c70d260e741fa88410b46166c3cb8ab918fe40dc36992a107123b4432089651232255439a83bb1286128c49b4c7f8712356255cc1e9073a397411082a91ea60854474c297047d221e1ce839f1aba397444348e3860e0c2444388df11d20eec47148418d62005c012887d14e22224257882101fe036c1c4884094e31d2439a888f236e2252420c39d1c8233ec72e42538c1a05e41d1839f1082094c8db8f0b0b49094e420887f0c1a05e412985d100ea0e8c1cf8a711572192c2f78f0918fe22a2644c09502fd31fe165872f12a6256c61ac6810a6a) (ReplayFast.packedGroup 6 0x4dcc3ba48c981de01d455c89250b3a228e1d3893e8f8703bc2d085a30f4f25341d3892a8edb057443386b100ea1cfc1ff83ed07ea098c34c8ced05fa40dc81f86b10dda13840b1892b1c5a167485444dd873a0e8452744b5896a233c06b882e86c329dc486890b0e4e23ea094caa5121a1cc448140ef928a03bc26e812902ba005c0128c8c81df1374094815d06c203bc03a839d0f4e1c041a2884517e61db444e873511451db600b8025095e1db23d3c7c300ea1e9c46484dd14fe168c5ed8597073a005c00f839f12de24744ac8735128e12bc251808b0cba3d8449d47c380ea1e9c46487c314e123263d3836100ea243448587270f8623ea3d3c12906c223243d3890b0f86333e26f88fa991b4b0c08048c989ba03bc423489b89c224aa3d3c4dd025205740778075073a005c00f8025073e1f0c55c85a30b2e226c045884501f6127c464883b1276247444987a712b1226e09484dd01de01d425684a71192226a55ccab912c61d244a34ab98e7e1d044a148c98e8223244998913077625023e1c4dd0252057400b8025095e12a407d87c290ab0ca42434841957241aa26ec361108201d426e8855121531fe255882a908304a40ae807509ba238c40f8bff1e2231fc26e812902ba0d841a7884098ff04a40ae807509ba238c40f8bff06c203bc3e18c0310820d4463ec27f0449300e1d183a11e1e0a0c7b74bff87fa00940ac832d02a9207e63e873b0e5e25ba26ec4dd103e03bc1b080750e020d145f9872f11392fce131869f16b20d14456481f903e2512584c6b30da6091c81b481f8252057400b802502021a741b080ef00ea1bec19486d31572207c47d4945873a211409444dd80ea04a41b0890709ba0574077839d07421c044a2869d090e2c24194494581de1c04094894516130d14454494582ba005c01281010f85137655c89450d661b4c5848247206e1a7426e892c954b2a943a487331291216e584885b12852c263a4874712bd2ae655c89490e5e251255cc7470e6a25aa552c9650e6a250a4c6c93f0e8e253a40fc72d121904a640f812906c2263448580ef0e020d2444e4a91804e005c2ce85a326d9296e1a1889c825303bc03a839d237204a2464c39d073e1bb476b48b98776128c49a485581de22e23d3c0711ec104a640f81290f4e03bc380834900ea007c1fa88a90e8e1cbc3a288a3115a229c78e91b7015e3ee43ff47a78252207c1b080ef00ea0e744648e950f4e22ac42a839d004e005c589936d0a8a177242ac1a712d22afc0e081c50b3223644a88adf0d0a14d460185548f4f1e9c455484b803e0fd40548f4b0c4248423d3c0ef044904a640f884b14b604a43d3834322651e9e0948075073a005c012839f11b21e9c2d1859b12c6256448e8749128e12bc25484a310761114497893b01b60eec72347a791b203bc3ae8951112606ac1ce8e728ebb0e8c1ce8854825304a40f9c5a11126167412789628253069c013801712a204a446c81d90d1e07cc4a384a9125e12bc41d92430eee1e9c2518d79127507ce03a87490b46258a094c1a700ea0d0c0e082fd24e2224c06780f710760b1c497868d03e6251c3a489630b2e19744ac81290eba47420f9c83b094619740f9893a94b7212c45548558d2a15d2425c0ef00ea212c3998f5f073a3a52425c81f01de1c041a486930df61b4c456483f87460e742ba85a12681207e1b080ef00ea214441f885f103e1d0439a886110c6211e3498f68903f03bc03a839d103e46e4430481f903e212c41f885f10ae12bc0128017095203ec17e8345108d207e42b883f10be03bc1ff83ed073a005c1d083f5004a09ac42a881f01f2263443087010d26121c37d8853207e036c71384c509cd2636077807511730e748dc4855907e12bc42f483f86c22144077807505961cec3a3872f0e8a218442b886310ba3da478e869d107e214c3fb844f0a6213b42828fe310a922c64af89650e46258a44dc94709ba24ba433c6970ac11db625480fa87bf0dbc9c1436186c201d41ce8017004a0e4c3b69299066e0cfc433839505be0b741ef486787fe0e7400f83f506de0dcc1b88631015e2c2c46088c70e4a23123b6c36101de01d41ff83a3073a007c1fa839f0eda0e54157836f06e60dc431880af1616163c46088c7117e18243228ee08edb0e4c16e82d310ce01d41b082df0ea322ac4548737114d0d863a8839d00ea005c01283930eda4ce416e82d311364a6419f80f9108a218442f872310c601e41b0489b8eda4ce416982dd05b61f040778751072601d41ce8027002e4a24454886711561c8c45690ed289e16aa433c39d002e0094458476d81de1d441c9839d002e007c1fa80250eda3d2c0578371072a3cb415382a305b60b4c43388a9113622ac458c341108e03e4422489b848e01d400b801f0e72228c22792ff0175219e153824707fe0ff40138017064e0cfc03c86e5217a08923b6c751072601d43b69299066e0cfc1b080b700f2113c474476d873a225c585864f016e1ffa3a8c751003e0b7c99c83f51e96168c2cb859d01de0e74013801707263e8c9428b0b1ec6225a3a8c2df2672165c07783fd073a0e8400f83f5073e20a47d18395250a0dc432980af089e2c2c28e9233116a219c46388bf117622e427b83bb1da9158e430885f0e72215a2a7c73911450d861ce8017004a206440d87f70e46))) (q (q (ReplayFast.packedGroup 6 0x1c41dd8bc08f0b24bc392892a8e1b1c34392872712851c364b18731128d0d862ce836112a21c1c07783fd002e007c1fa839f123a0e9c49787e70b2e168c256849f128e2564449808b0cba24ec28b84f3077636f21b0c59d048e0a2c38380750e4e0d8449f84a90cbe12bc2ce88d3122a12a44938017003e00941cf883301fe036c2cb85a31296022c4458071117236421b0c0750e4e1c1c35583fd002e007c1fa839f06c21f0c3f38925095a127c41885a31266145c2cb8889011604244a08071059a0eec0f1925119a636f43e5870d0f091f9e123828b0e0e12a432f84af0952233c3f381ab10091f9e25484a3124616743f388058b4622123f3c82f004e005c00f839f03f601c40ec808b1b5e0eec2cb89288f87244c254890e86c301d4393824705160b7c38380ef08da0e9c48985970b46245c441865f119a0d84251891086c306ac16080ef074e1a1c365845d06c21d3c1aec35d04e1197e35883ff07fa005c01284af0d3240dc372836d064a46fc07d82fc86c314d435587cb0cbe396c12d825d116a233446f832522310d76183839285171c1c0af80ef00ea242c1b087250952240c47b81f38b3a441c47e415f81de01d41c1815f0e0e1ca41b0881f14fe12a42ce891d125e0e9c4a8415f82be25bc03a81f311c60e0c4b482cb0516254456e896901de01d41d3892f26461f5c3f187c51eba0d74908887506f223c43e1849d12751f0e354810b24a6077e03a83a3073e077c2c78adf03ca0eec185848f09da4aba1aecabf0c06188430d830b15be07943ee428b8f8601d41c181f302be25bc55f859115be238c4b482cb05162c0c1968add06fa1884876872124221b7c276850510ea23c449d835d04ba0eec08588268f8701d41c181f305162c0c124830a865b2afc0f181e115be1f04185428b80ea167c55f41f382be07cc0af80ef00ea2544145832d15711dd63e287e6865b24741d384a9125d0a2e0af896f0b2e25644a880ef07460e842d18893123a0e9c49786971ede23c40f186ad06b20974256883b059201c424f893b02123e2c6b341b58d2e0a2a0afc07507460e7c3a081b502be0cb43ba885714ee2ae478590ed0b3a250433186df127e168c4728889061a0b1c0f18913119212b441880710c3e2344145c2d901ee0a2c548828c8eeb0cb40af80ef09521dd43e187c11132128c1be862121da484439086c90dbe13b425785a3100a1db41ae889b110a24a4417892310e2238244dc3a71116252c419893511ce21c616381e302120eec12e8826900b220c4878915105a244446f8917058e078c34481090d5e117412e835924551f0e3ba80750e7e03bc3d389188eeb01d439f838307460e842d086950b2612bc2ce8a7f1256223c41b895509463dbc16386ad03c624dc475845d021209741ac829d0f6212341dd8804865b057c03a873f01de1dd443884a90f860cb453f859d11310cb603a873f01de0ffc1fa84a3065a484426e86c91136164c2ce862e9137180c44d89191106243c48a891111be186c344845d04ba22f68c689169137226c1d388bd0492222a44dc8b7049222123e1c5a30f86246244cc92112a60e9c498487180ea1d04438477582be01d43a0877510e32ae445d85a3049222223bac77502be01d439f88c1095224ac438894d0b420924447487180ea1cfc07783a712311dd60af801f07ea02bc43885a30ee921c67dc880c8eeb12a40778775101e0e9c2ce88128eeb113c3ba486b8b3a12a4425c8a5074e22823bac017003e404c05c476d90e20e9c43546eb922e166444143198662428a0afc0750e760e0c00f83f5157e207c18c815f11de1b7c87680af0706238c55f873b1f7220620afc31900ea0e0c39d815f182601d43b688e30706207c55f83a3073e1bac785837d115203bc00f83f50486412c054844f01a617ac2d546eb91c60e0c55f83f50dd51db6471881f07062afc1fa86210dd72064227905882bf09741c180750e76238c40f86eb063221cc1ae8abf0592041c0af877d0ec31d8430d862115be0794185476183be01d41d1839f0b1e2b7c0f281e30616300458146eb80ea2afc1d1839f0d5a1abc56f89390c36163c28282af0e41057e03a873b063221cc083835d103e0e0c55f876502be1884957824309da32220afc383003e0fd418580af045a057a18cc075103e238c1c18319157d18660c88fbd10950c6628588990c9e14c20dac0750e821cec1c18017004a057418c81b5019e251455f88e3103e2ffc37580f9107203ec60182c911de09741ac861910e60dfc44c849d0a1646c4310893915be329c44d4619820e394c30c878a8dd7057403a8741128a238c40f8bff07062afc06783190e761bac439876d06ba03d425088d70eea24e412d82bf257623bc357810b0ede1b7c4b38f8f0ec243b4276817f04620c2a4a2c945095a12bc4648912928b033c0ae80750746005c1d08025223603ec254849f14ee2ae4418900312663dbc2cb82c911121abc08488e51282078c095825d06b23e2a44dc30b021207947c64775819e0c640ae8017004a235c07c82bf25761dbc3c38e5310e61bae1bf944c89bb0dfc78b41b58dd61dd403a88e30e76137424e88d7095624e441c810903691dd603a873b0edb138449646eb82ce1db4433831900ea1cfc44d85970b46167437686eb09c2233c4948885124e0afc95d85350356) (ReplayFast.packedGroup 6 0x145406b8862853b0514098889512d619fc07b81e1053a0b741ca82cf0d520dc41b6887711e6129449e8a970216494c3f1429d802e007c0458ac310390a6e12380f705a61f9a102c247026203dc0a280ef00ea08144b5889912a62c3444a829b2672231c14e88db0d4a1c3214ec1ab053a0c2e255883c853b292c0388fac8537254c4b5889505ba0b4c41e88db149601c40d587df0b561dac3e0948d118d081600b801f01ee04c47d182dd01162b0c1c983071f460b4c40c87fb10263e14403417ba79a21e2098c17b095203dc0a280ef040a197c09888991262236c2d08593094612bc44a895b127a20f416087ca840b3ffc07b41f3853602ba0efc813101a0e9c407417b81ee0b7c0a2807502f63e8c19241b5914624920bdc0f7028a05ec7ff813082f703dc16f817b1f46167412386b101ee051407783ff07fa226446d869706262c120bdc0f705be16740a280ef02f612b47d1889882f703dc16f8145036a05ec7d1883c836b167412386b101de0e8c3318697113219547aa417b81ee0b7c99c859d048e1ac40a285a3206e165c5608307036a05ec7d18952836b3e8c44a417b858601c430f81e103c622fa07bc14502be03bc03a83a30742243407b88cb02f606d447d873d120616742cb836111fa23fc41582c303be0e9c47b86971ede168c46e88810622078c31941df82be23d20dac17b02be03dc46588f502be06d425188f9095223dc07783a711fa168443f8881095e0b044158071178106d625488f703e603ba0bdc07502be2afc483873911f605ec196417782ee0ea20bdc15f00ea241c39c88fb01ee232c3458145121a13b4282850b11f221a40bd882b15ba057c483825b058a06d446e81df0f621f848e141df82be241c08586a900ea2afc0a2890d091e0eec47f92310c36077a0dac10b02be241c3548075157e051448683a307421b7c7b7837921da180c30d830b15be0d9c0f2877f053a1f243d887dd0fa623f435088f682f7057c0a2890d00ea241c39c88fb0a0a23e42858869021613b407b88cb058a12ac4b088f681ef05140af890d00ea0e8c1d081b5120e19fc39c88fb01ee08147b7835d0a1605ea1aec15f028a24340da89070cfe01d439c88fb01ee2ffc55f835d0c3221a21aec3a1074605140af890d040a3dbc0da89070cfe03dc0ba817a865b3ef4405420582be06d4483867f01ee21443528a1481ef01d456e815f01ee081447b40f7873a0e8407b8a4e840b057c4838075157e098c0a2890d0d6603bc1d183a1074e23f4351859f206e3dbc58188dd152e1f7c3b582051056296c482420580ea2afc2cf8b03065a057c48382cf0d520e740389231040a21a40d3838f0c96513a0dac15f01de01d41c881b512061cf447d84a9094612bc47b88f9105623d41d3845d021223f42d0859310fe220447f848d03c61ebc3e486410b0106d6077859d036a0d7447e439187420e8c0a2815f121a1a647b7807507fa009442881590a0e23ec39e8903072223d2283c017004a12a425780fb1cdd0e460af885101de167447e83a711ee12a466743618b3a23f407784ad06bb441c47b412780e2049a192c9650e7a2522145c6ef28f505ee0af886911ba1b3c03a873911f6214442682f50f16138447b8c7f06c609740a2815f121a01d455f8761241905160af80750e0e0a2c474836111620d74391890702f601d4391814507260c9c454414580ea1c8c46b86cb0d560ff400f83f5004a23bc1b28393064a0cf442f81590722224416d85990c6a4ce41ca895711860dc43078873015e05141168de4872320a418882c10a0e230c0f08391072a0dc41d788728723096c15082dd1072035c95d876f037e0e447c7450785820c4412d836f0f824ce44ab82dd03c620e406b92bb0ede1e1c7c782f50723042443989390a0e064a192c0750e4622a20bdc28b02be01d41ae8723120e1c1c4748fbf05a60c4c03a872311de217c1ca882906e2044c4398839020e05ea189c2d306da0c941c8417b8d960c4c0bd84fb1272138424e892c86bb1c2c497815f12160d74169807505161c1c1b088b1048e03bc58683a712a21f9e351870d8cba0e52385c70700ea0a2c1b088b1048e057c485835d0d4a4c6432ec3ff07fa0acc1b68b048bd70dc49ee435d851625a40af890b00ea1c1c1b088b111b20b141ae82db0b3225642cf895126461f5c3e28e5b267223121aec893051623640af890b0bd6224c4a881ab12d21a1416293230fb23e541ae45eb8bd624bc145896911b21a14162825b00ea1c1c1b088b111d216444ac8b0d03c61aac255849d0d7e20ec49d87d702120eec3e28f8f0e1616022f5c28b12d2236434282c502be242c03a870701de1c344ac86bf0fae1f143f3889303c616ac58685eb07aa19742c082dd2672183c46247e780ea0a2c3838361116203bc2cf8951074e2c32386c28b00ea1c1c1b088b101de16443864785855e0a8c1ca470d92a20e9c48e45eb851625a43428a970fb23e543ef876b058a01d43838361116247440d388ab0bd61c34139830704511c360af890b01ba4a6443043618e561c944b4428b8e0e01d414583610e1a12a43c2865f0fce236407784a3095e24ec48e883b074e0b0c4a885a10b26224c3e589588cbf12a4131865e8fcf01d439283610e1a12a43c280ef11aa128c2578937123220dc3d382c30b42164c44789550f97)) (q (ReplayFast.packedGroup 6 0x24ec0858fab12c2069c49786a115c51f8e07b837325320c9c414886117fe23c41d7944b10e91db618a8abb00e91c2e07b88d902be0dcc98c4315862a1c2c123878b0ed91c2e18a80f7026201e438588aa8edb04c403c80f711551c2e098831500f2091c31a870510950c56123863502621c2c227815f236e2d64382878b1e3a19f43b681df123e0b2c18a8927116e22842f786530c06186c49481e512110c5631a831505961a7c33e8131074e1fdc35f8fab1f2e1f640d387f91f2a153c13987af019e123493e817a862b1a7c3fd83a7119e0c543f188a08ff71fdc18a88a50fc712343d747d38686089a3d7c853074e2162385c2470e161e2c0af470b8f5e18d412388fd074e1c2c47b47af848e18d403a88e316b21c1434d898d074e24943a3892c8f171a6c5ac470b8e0a057a375c2470e1518d63c582470dd618d43d787d30e171c2c0af47d38c6a1bac47a89130fa6246a3d7c8f51226248439a80748f171bac47a863512261f8c48c46eb8f5e0e4c19f889e8c6b18d448c878b12361bac49087c38e5601d2375c63512321bac3c587c312351f2e36783591ff51f0e03a8745258a23d23c5c6350a461f2c49080f709521f0c48e84af0f151f2e375859b122e1ab41718635123203dc48e84af105a01d42d084a30e66245448888f5021218143af8395116a23341ab81e51cb6096c94946eb8dd61ebe07b891c8dd71bac48d88830c6a246429184af00ea12a43e1878b12421ccc47a82df2672092c45a478b80ea20b4349891907da005c5ac826305524054466919f0c92036c5d58cfc8dd718d435c85af0c6a246403a80f70e8a1cac48e88f512421a6c1b98b590d2b0a7c1ca46358c6a1bac48d8131089e01d407b891d0d2a227c2f786530b56186c490872f1f5e23d2375c8830262113c291859d09461f0c48a89110d1a117407b891d0dd617bc44f46eb81ee2474358824707460e84349867b0db2237c12e86c90b3a245432986030b2e22f234bcac3026118d631a85a3123518d62cc8131089e091c07b891d0d2a245434b88f505b60e4c31a83950ca60acc72e46978d0203dc48e807503f61bac165872f0d7e24843eb91b70f8a22d40f287dd0c06227c2f786528d2b04c422785e928dd077e3d7892c82631a5c3c5869503be203c34b824702621a745ac87cb132a01d234ac4a90d291ebe48d83a7129d077e23680ef0f161fec25787af03bd1fee3c587fb09461ffc3d7846d0f9603bc03a881311320e9c397891a8fff1e2c09883a1073e1b4c7ec47af8f9601d4421869702621a6c3d747fb88da1a5c34a84b68ff320b41d388328fef1a6c34f88d28feb0d143b8469780ea1e2c34b8131002e00943fc880b102e201c3fb8745103212a434984af101e2d643fa80ff01b633e2194cfdb06511fe609882630d3e2d643fbc0750d2e202c40b873310391f9e131869f0cf51f8e3a480748fa71d1c03a478b8f1601d21afc35f06b223ca3d8c3a3073a17a42ba478b8d2e1ec4405878b10211f3642d88fb120e1d0c48147b182621a4c3d88810825304a455288fa8f971a5c40547b18d2e202c09887490e6a205c3d7cb0910391e2e3a388188eff1944380476b91f213cc4864761802e0094841475181f2121a386c29f11651c2e3498b588ac303c434e85608e0b1a745ac46df87aa371234bc1311f5e1ffa34ac0ef0b3a077a33fc1011cdd197e1d1839f148d197608d849a8cab0b4416489068c67452c7a5415f82be03dc485414581ee05144b7461f89ea24f230cc401232116361be946a8253148c09445818d2a20fa2b1c02f2431153e348916e8a970e84683451587364a3a079c6b301e5141e16892c0861f0b0c1874205870608120dfc733037d12361a48770850f0b4414343918ada41ba1c7c42507990d863418a9686bb10a4a29433d8476478a196c42f0b1903de37380f6864b0c1c3e64313813a1c12188c2b326bd0c2e9bb925485a716cc2a5429d80c6410a14dd37720f108169d79404837f18dca014131903603de07b8075026206fc2a788a881ef03dc03a8131037e23a41b983fd002e009494c92fb1f460e4c2b182dd064e03e40f9c1591cdd06fe09880f7028a01d41d1839f037e07cc1b98205072a0b6c14d87f911850a6e09880f700ea05140f98373072a057c16d8bfd0496257a102c1bf00ea1cdc07b8145026207cc1b98393072a0c1c16e82d3106e23548e187510fb20cf47ca8abd01ae14520f9c96b0e6e25920dfc13101ee05140778247037e0b6c962859926720e544b5895b118e0dc41b6865d0d5219fc0f2887711e6167c44c86a511b60b14918830a837f04c407b8205053616440f98891111a19fc354839d07423e8c1c9829d057a0b74169830710f6208443e81e504b61afc3eb87d9037e3e5443285151fce13740678885059b198c24341f383e6203403c889e83e73dfc0f98839059a01c42c8895703c63e8c1c982d3060e235c345918b1152069c52241f3802e007c04583f50cfe0b3c188822b1f460e4c16983130d7e1f647ca8325089e07cc05c4325860e201c3ff8515067a035c3fb4313904601e43fa4311859e19fc7d1839305a60c1c14e88af104a1afc3ec88971f2a0cf428a80d710910a767d182a306e651aa14dc205026203dc0a2896b112a19fc167829b11b60a74463933907260b74183883d0d7e1f644568f95067a) (q (ReplayFast.packedGroup 6 0x1b46a640f78dee088a05cc1b501ee247a013c10f0512009c80380270652043c34983ff07da0b2c05c86d30dd63e1a05cc2cb021e057c03a8017003e05142d1808b021e01d416581450b46165c05c414582f6043a05cc2cb004e0ca431a810f0b5202e443581448173043c0138329073e18d41fe83f50952127c28b831509f604c405c80a120c50b2e0af810f002e007c2d0808b05950ca6087834907260e7419485f30e010e761a480750952435c369877102510ca61a48393021e1a4c03a8635123e29d45ac848d00f9057e03a8027021e18d4256832902be12bc14485f30bde401c0da891f0e921e9a0afc15f0652043c01383ff07da401c2434315862a0f4c1ec8dbc862b1b7c773415f821e12b403a802702be1a4c2578d2716b205142ce8128828b051403a8635113206d439a9007123d009e013832882f704a4254807c82cb043c3498635002e009418a81010ed901f631a891f0f4e1ccc44c4027821e0b64349807d0d6218d41d18027002e0e841cf8d270cf639741ce81650db2168c2f485ef03b22e2c0bd8e8507a63ae20b2c075021e0b64349807d0d6218d41fe83a3002e0e84012839f0cf62d6472e86d902b20e7409484af095203e429a907d096a0f4c71481651c8514d642e88510e66218a1cec6b11cc10c561ce801707420094256875085b3043c144c1451ffe057a03ec07d059503de39a889880fb043c358826307460e8434c867b0c6a04c41ff83ed07ea0c543888289207e03dc369833b00ea01f4257813b095a04a4737859d0f5d03de08786b104c60e8c1d086990cf60ffc1fa83ed051240fc18a80f705b204ec73742d982621c4403e40f781ee2182144c131062a1c44087869905b2007c144912705f90c5608783150a6a0bf43cb801f1ec914d608786b104c60ffc1f68e5d090f17fc2ce85fc862b043c3588263090e397418a4487803e0bf45dc8f64862b0cdc0af41df849e2272087c10f062a04c41d1839d003e0fd403a81450d36077c562870d090e181416d839507260acc1b88e5d015e02cc1088574890f0c5403a81df158a1c340878075158a05149bb83930d360e8c1ce8027002e0cfc19d8e5d1ef1077e0878315028a17a40ef8329a8de04c20efc10f062a051434d85e90b3e1ec403a8131089e2104380924f06764d02087c31502620ff41ce83a1004a0e7c0ef810f065202c403a81450d3a121c09d8535089e210425c839310520cac1a09477246514d61f683f50a690ca608781df062a0fb41fa83290a6b11441ce80170742009403a8145158a1a741c9848709560d047f743298262113c1ce83a1003e0fd403a814510821a743bf848706821d8405993391861043e08782cb817604c2087c61f03be1a8418a8635021e0a9c159839502621ad42d580850d6e01ac34e839d0742121c03a80cf0595043e18a8535021e210403a410f8a6a1a840ef869d07460e84194867b0db20c5409883fd07ea00942bd84a10ac20b7428b8159021e4ce482c457b83be1a8434e83a1073a121c3508017003e022c10892b7004a401c07c453580d6187c0ef86a10d3a18d418a83fd073a0e8400f83f5090e127425580cf1e0a3d9432f859900ea0b2c1ca85eb0a610b2e38582cb12d620e449c89570caa04241dd8535025a1d5c3e28f5d0af61c2424742cb8d020b2c39786bf127a1a5441e470b920e23e4415810905a23f04525465f803e1a840ef839d0d3a0e842438f05062a0ffc1fa865f0c624ce456280748653077c350869d0dce11b418a813107fe0e7400b83a107ea009413182470b5e197c04286310652148c24380f902ba13aa194c2ab055a0c541fe83a107ea0e7c19487f70261187e0ef86a1062a253c30f80748d2f1ad4a3992868d2b1f840848f710259187e4a9869d07fa0e741d0801f07ea1cbc396872b11fa24fc4a686970a62121c7828fcf27b913ee27d89490c3e21da27dc4fb10de13cc43644fb89ee13ec49943298a3a50fa0efc315028a01d434a8329048e0c5444c81df0c6a04c41d1839f0e5e1cb448f81b5089e1e1434b86530b1e0e4c2d5821313ea3972350c31502891a5631a8329062a22640ef813100ea1cb40da844f0c9651ba32fc5af0cbe1692194c1df0c6a0c5444c87c30f4d0c5635083150652057c34a8fa28e0b3dec995469582be0b6c2d746858d0a0f541e98dc68d0b36fc1ec8ee8870b41dc2d743298d420c5435983ff07da0e741d086d30e161a141c2869d24261bfc1948486870b01d41c286a1062a18d43d3874503bd1a161c28383062a1f3403a43858d661b4c38586a1062a18d434a868511a6232c1d388cf070a1c1403a43858d3a1acc369870b073a0e841c288548e170e8c1d087e68e0b23543a188d08d2b1a840ef89070e0a0dcc34a46858da61a8418a86350d0a1c143d3891f06e601d43a181b5239e1c2a3b6ce6f0f5d1c2e79684b68d0b0b14342866905520a7c18a863500ea0e5438546a18d421e2c18a86d305520fb41fa876d17ae11423b6cd270f151c2e15486d3073a0e843e6871f1e3a1414276886911f2042c35f89610fae1f8447b8f5d1ee2123c24384ab07aa033c096882a8d430c54385876d0d42057a3fbc0a11fc91f8e042927e8d4303dc4b4839301ee0dcc13583ff07da0c1c3f185fd0fee3d5426e86a110e91fde1ce944f2682083c1ca46a1858a0ffc1d184ed0a0a) (ReplayFast.packedGroup 6 0xb2a008c6491dc90016008825f002200146f6938f134d0016008800503e102e69368ea2800b004412f80050022368c87a8e8f00b2348c92e8e9d01723d9471a8477271e04c205cc43500b201b421c81fb0426082c12a91430456049c05440a7817e05d47f6401f85d2056c1d440118022051c21c80b70172007c20880050532029c08c864726b5046620891ed087202dc3f8904507de0fac20891ed0a4600fc036902906ee046431487ed22d904660ba811923b645b40c483a886ef49dc71f40a7807e436424193df02763fa493983eb07e2433c02d805d0b3e165407f91f71f964ffa008c147087202dc05c801f000a01b41bb8011201e37ca008d0f5081a17142b2864b25ba363c1da85f708da059c4d580110dce369c05384e886ef44c486c93df1b5234e41f583f11fd249cc02d859f20ee16547e5433d8652135a0a3c01f000a02e40a383d300b200fc323806d07ae147c79082110ada42ac19e90a5208a12ac25683ef07e24f5c34b85ab21be4bfc30d943d06ee1b943738f5e87af007c00280b9028e0f4c208806d07ae47b429192770a4a38fc1f686b70d6634c4026851a87db38fc323935b0a4641144ae87f107de016421b806d08720134404943d290e14643148621093e0e121ebc059007e10dc04890db0276120c9ef8f051eca0fc4105859f0b2a16848fb8fcb096e0aec29e811c87a7104414ccce123d9051e00f80050172051c20890f5271a3cec22041479b5210341cf84bd25ba44c42368d8f19c247a205cc29901720a640a385691be90a660a3801f000a0a6408b90f5214237ca08bc1171b510a6614c8daa802f005c3c643a3802e389208ac01702290e8600b91ca823b005c08e41eb802e07aa086c0170219039e00b80e6873f005c7a142f3802e0bca1cec0170a110d9600b862486bf005c80c4329802e472218ac0171f210b2e00b840683ef005c78a4029802e00a20a3c005003e051c0fb8059059615b428f90a5033e411423684ab09420fac1f780b91c7a26ac757804d0a310b2e16590f724da39fa165d2771d6d07de05c8daa828f007c00281f700b2051c16542d982c60ea20a3c4110ae23acc0a3856d0422429428f84ad041a16aa165d0f51d6643dc73d41f79b5236ac08bd0f70ae2367205cc411073602e48f6401f800a0b2c00f83d3022d05e60bc8354803f104400f82d9087d023e1109238803f47ec04790fb0c6e104432491fd087a508c2368df700b2148c00f806d1c7e1fc409d8f651e0a04d425d820b228a07da047c08f23f50b2e6d083d3059647ea188c01d22e50c0e02c819e822f104416c8439022e110216cc6491d310b2e3248dac85871b8c1814299a1ea3aca146c3e70c2d0a26a3292a084c31ad489b4117822e3a6212ec373233d07de21b86c30d8e0c440d8d1430cdd023e32486431d6d0016002808f234610441eb938d087d051e3239388811f001472a8005011e051c2b2864b2121051e1eb857119ea47ea047c14700d610e405d8005011e192401583d725de3a6432580050b8a01441eb930b0aee01dc951864900da07ec12591850b4e481c7588df70d8e10cc6ab91450c5d051e0028e550ba2014420883d7028e337481391fd0d1a07f43aa4147a43a3a5a027c1692111001600283d91d1e013c75081f10c9615942e2840d22624b7406883b51c6a11b4373801102ce26ac2748e9d014f12f4a22404f83ee39d40358439017600141ec8e8f0402190c98280a704aa37b49ef822b1c6a497474e8435015a01360ba818723b60ea2002c1f71cea08040168d211a3a01ac21c825d017616f4813800700920014025804d009e06b40d88ded0d1e0b0c21b80a91e9605d41158255219a0864128864907ce170c1ac83090532051c8b3425f8c923a8a12ec1f71cea43dc75041f783ee3a3c1ec8c091d4507de2b881f19d3e49dc75140a78a8a029c6e48e9e814f00ac2a28565014e3a3a0f0c5bf045e425a0efc25f04c200320e3c6a505aa0a320b2d2fd24d646ac889859509425002098c44107c247a2096c7290e5e2832094c2d5038e4cda093c0b7269a02ea087c01703e207dc01440ef802e419ca17871e817313648f7407d832619ba03ac54509d211b4922402780ba07e2012c51120cd007e35b8766802f03bc16c810f03be005c14483fd004a493c2b7875f0b0205640b240178d26077c7b4828903be0ffc00b801f07ea0e7c03a8027025212bc25484a30c6a01f42c985a10eba18ac04581a7024e02e4440882b120623e447f80710c12512205cc6ab0e660d7c4758837126e2554447825d0171049e48688f3127a20f444a895b06be097435780b980e20b2408481e30ef24742013c0750512009c0988017003e113c2d1859d0c6a02e4256849f10ce022c067812d121a254c41e8895024e2adc3fa88ac825b0ff41fa85170d560b2c47288fb126620c4444825d06ca01c41648109025a1d5c7c781e103c622ec3e0894085970e7c39a8881105623e43b580711b7a165c1dd88fe817302e431a41df821e1ac418a8e5d0726009c1658131021e0c543498b59095201d4227807d0b4217cc45381df112a1ccc4404315804e04c4165810f095201d422783ff07ea0a7c15482ab05220e548cf807d0b42164c2f9862b110d0b2e01383f523390a2613286d90d621a4c81b41b5854e27d20bdc3070e01057e34986fa828b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10bc02f861f065a4bfa387ccad0e1e32ba382c7050f161cfc3a28a0c8f17279c39b89e8824f0b6c09346eb8e7a1baa3bfd0650e4e1ce45b547798fe23aaa3b6d061268e45743a38a0e8ed726744cb874113211d9e3b380df81be2bb43a38ad281bf1d2406f476795ce2b943a28acc8ec352644ce475f996232bc3948c5e8ebb448c81e82ba8eab1cb4937475197163a121e9c9e507a628220e9c01303a51c4653d8a9d049e2a4a387c72319611c2e4c8899b0e5e267a1ebc3d70e161d143998a0e8e17281c3978a0a8e0b2824503873b13c91bae3a1874918ed1b9664a874319211b7e36f8ad3150e092455546df8dbe09341258a808dbf29f41278aa68d7b49d435e8cb30e8a318a35ec73f0e7a1cdc63046af8e921cc463d46a58e4a1cf4632430d8f662ac455a830d156504b698f812d22c6279a350c9b315fe26c234cd06514f22d7234bc37f01dd1a56575865fa9162bdc579465593de1c8c4f94635890a03f2319c1852879189665b936719661ca4630461f8d6e1c3a1ebc9e513ce1cac4f542fb9ae20bec1eb461b82d23a121bdc37f06f618c2304c69d1f0517fe14981548bd7491c7ac8cad0e5e317a0dfd3af16e63d5c0df873718f114166428737190513f637182fe89f708b46fd44b5885e1714325858709850f5e85192ab05fd0f0e1e18b4883630dfc8cf404d87ae01340d844878a8a402a1ebd06921e50f0e5af872916c10c4e3a08b4a84fb409c21f824b1a1d015e1c48e86809b09f41898057009a36bc83483c31b01015e002831300ae41a4857941f0456343c6fc405786260f64977906925aa0f6487d80571aa248bc6fd431387ae0c4c002827d090e0f0e20b90af04560f0c04c4487885e161c950870725aa432c6c48489082646621f1c5050a610f5e002842f07ae149425f858725421c1c1c2c413070a432a1ebc313000a42bca0f822b07ae343c1f143d787b20f5a1f1d2d51c050f5e88283c380921e621c2c48909f90c4e834800485fb340c0544295a2be001213ed15f042d086e02f8fe8843300ec2f54217800a06c60268e9a835300cc9fb81b308da417a0b0c4bf2825051611185f8827b104c20b8e0a82730c5c648412784424cf208fc72f15e1038636184b681bf1d0c56a404d81c2013205fc54521dd013602684112262047c05f81270272033c2e8860301bd049e2088160817f02fc02640df87aa01448fe827719ba11bc23a81fd04064dbc1e183c50ac6106408493e3025502fe89884111d22047c20883b9017e098c0a28cd90e0a01442ff40bf817602ac32585c5086e47dc06f88091e9618bc8ba837f0036003c02480610b060aec09e8127017e064c1ea827719ba1eac0fd854502d61af414e822281bf047c2e88603045602fc028856307aa09dc66e91fd03fa11d4237936f24820f141f184190212122c06f821a82c3403c7004139a01e361a093c063001e006c21b80c70e321c540d8867b090a09f407f411fa262104474884111e663692070c0e10822403c6f740e1809a038402c8411033e39da070c19d0066069c01d809100b2192c2e2843723ee04e47b28f0503f63ce40d6854504d603843179175015e15041bf848681c30164782803b01220d7c05091450186047c9308029093e049a06fc53726fd032683b92fe809b403c1eb81670c961714208804d01c2037c7008de101a2131437380c881bf10dc04880de81c301341eb81670c96171420880e11c02103406882f30dce384c25f80c881c310dc04980df8c9617142088e9102ce034488686e7097a032696f84e8809b01341eb8fc321f502fe2088da4809b104487a8e9107ae00c40b38411216e15140d48e77019210446f78d27082200c40b390b70a8a11dc035864b009a0a548f484e90dce17e41d48ea5017e3fcc82692e70a4e038406f81ab04460c1c7c4821704a1013685b854502ce192c2e2843723ee11dc02683a9098a058427485230dce18242fb40c99a4e42dc2a2816708ee104417e8def033a192c2e2843723ee0c4c3738385045608f411d8219229a0ba427d80c907de17da064c0c9096a056a1c2c43723ee20243178181030a16249048384862713a425f8ea485fb10446f7864b0b8a10cc8fb82f3030e2024304822b0a4643341f391e8835311dc32589b9042200f40d4918528fa16a417e858920ea076409082e50046502c06f8173017e0ea405b831320fe0ac4998815487af104471b411987ae0462304c4330c960fbca4387ed0a3218a438a849120ee3f7c2d485af0b1248222ffc03523fa2df41d541db844209fc0ed42cd8ce20b322f5c093018a00a22ddc5bb0c5d17a68288e848b7b0ca437f45a78442438a2c0c10f0b1d0c4e8a2831310110a06a038f4a83530844325947d2156159ca3f803d044206a404790551b32462414086f7011619ec25384ad08d50ffe2e483fe8af716fc997456f86fe50f22b0c46d254914d6983862e8a13149476f44fb814206049d944d98c92497225ad0770311121e7a68028887b437c96e441187720012203c24b23e90f5e21983d687ff133c16543fd886a4f6a008c64300210fd6110932687db423c97f43d7899e173416543d38e52282a1dfc13b018a05ac80f437780b218ca14cc6ad0d5e0efa12fc43323f240a20f8c22f22c90626009917a828f3f7c877413184962dba093c5410b49046621991f71e82) (ReplayFast.packedGroup 6 0x8343bc8cf70881083621c804d0c92190c6ea40f788720134a0e80531b0636e43218237134e149441c8db4816b0194008883f02061e646e84037a2822e52008c43900a613c405a80f7002200dc10b84390a3e15b410690cb25aa161c24f84a1093a033416889fe841b10e41219389045a083210bc51f08da120c6ed89ab1c32430c96a83d90aee10549a8403781ee10e427880b5002208943fe89df1bfa0804805854527be43dc6ed8e1f0f32012401b40f7802215c4898843900a613c405a804d048601b4970856525ba003c3f280f70c6e085c21f850909f50b464fd897f13fa0b4461a4509845a10e4026822f103d13ee4e789a5038e16642d189cb13a230144ea443f84860804038843f24ba13ea21fc9cf12ee154c90184ad0f12272c47689d4842f1de421f40f7a5ba12042b292e1002a510400783cf08fa19ec2b8840d042e03dc88a44f180ca10e405d87992075110e5d280711461004602980110886277c70244438872014c00880b5009a090c58588030886142432184151b6243f4701844109e215ea284c053002210e40268443016a190c3fd8b0b048610b420a8803100243f44db84bd0bc617c416544439616343c703401180a600449468103882a190c3ff4011802210e402680530a12040c92c8442820710e4026809500a6040a284c011082a1ffa008c439009a014c00844438a1211021ecd1571c3d09f611582548207455c7034053820609f40298cf728c60f62029c5d304fa014c6d541038206110c417827d24ba3732221c27d020610446df805325aa37421ecc1030872034c13e83d91b1220ec6c58399097e40221ecc10304fa10e406984111b0a014c96a8d8c84fb110c025841707b209f2221c82d0206014c415882f088520ae21c80d31055110e21c80d307b2110c295c5250a563872416c64707b24ed2415c411276e20aa371c0491e79014e081843901a6190c41e84150dc616cc6628d7f198e014a371c1030872034c41e84079b62362a106c65313a5040e21c804d080e040c41681030822101c3714103887201342038dab080e040c67b92788207190c20a820d21850006100910502060002420c439009a3ada203c005107e20f41ec802f080e209e21c8826880f3bb42038d0e907f10e405d8439009a40ea41ec3d9243d20ee20b84131b11181e25f860721d520e697b92068ba74b54002443d8ba64d3a1e7c6b7079d085e2b280d1042e0f2421e483782ee40c2419c07116b520c63328fa8905f10e431b8649001120b62088dc08dc72ecc6e146e18b7e35d211cc239253e444227ec6e10dc50bfe17f86e109f9156e806855a9057383c0268e0c904f01346fa48258862019424c849505f9208e1f791528dc71b8c165482189a24fc23bcc4130ef1207e70d87531c4520761d385dc9037151486847fb96161fea40cc1670dda45e423948178e020be437d481584a61a748a8475d8eba2f32409d09d1fd9202e10890748c6b0a0c31a4809898a12fc7354779882e4dc21e5d0d500be0f2a1e7c6b5079d174e2bb920a881f00f410893fc8013002475a413d84ee092c7914009827a002400241d188da3ed209ec1d101a60e64004813d1d61074600481d11d624cec769413d8b7212fc973813d07d1002675888110ef2017c0e88eb11d22457c0698399097e103ca37842100124c4c2e98fe91c9d174e0b390b708ee174a3bcc1d11d623b7406993f31dba372c25f88090732385c2109039262608ac2d890b11dfd07460e888131d56104477a4487890e4f7a217c34102a50e161f593df2702165481141d190161de475588131ae63ac425f86431af63c0c217858703a24b941c2480b9d563ac43bc925a8797202c8ca84a107964112409ceb110223aaa1e5c3eb07952046209852523d9203e91492d9214d20365bb8249172d202e96d83eb007e4fbc1db475186961d42404c63d0b66205487541038242040a0d7c5a5148e16ba01bc037035d201e1f885ba881f103c70a46a588424be230ac2251791103e20f932c86d7008c23341e388f21f3a04dc22b2161014e31e85b3046e108c794840f1e7a426c850809b252e18540f1925100a60dac872443d8b8e172421e463f8d4a2edc63144d989b23a9426c804d1d5e105431f80cd0881136626c804d03c23aa2402d45b0e361b7416547ff80ca10c49c541e18c8207823fdc24313a51fe6377902c8fef29640388b508fdb2f243aec72f172d17ae92385eb0eba1d1c39a8cbc8ebb17ac9238c750e5a31c230fc61f0eb91f9e6248c8f0e5e324a0aac15502ae0cbc0e9411f95da047c56947cd991e324c3918c908273312409c8c108f8731243a08c908f830a4c0ab44fd89fa3d6c04982ca842f0faca0c404d809a085a261c3d11d850fde1fb84c288cf004c23346af8e7a1aba352c73f0d49182635986088b4f159c2d345598ab234123d9c041176100de01b9120829f1a3c0a742d38d5a0b4a3d8c6b929050ace15b82b2827b04f477384211c110ace159823f04c1192e2cd85ba8513192c2e282888eab11fc885412f825e1d546418c430e5e04ba3d7c0051d351eae35986dd0cf6119423084b688cf119c08e46558caa27c23d3cc87190a1c8c641411d823a126a026c64b0b8a01342b3842f0b0e41a42dd8209223d1a9e37c86a6819b03343bc47979d2605dc6f5478d96322c5c3918b148f17)) (q (ReplayFast.packedGroup 6 0x4ec01d907723e21b1c3628cda89f712142808701050910ee1cc90b4882b05ac0a4840121661eec0cb931b0572046c31a8755208d08de26a80c50292446c14986ff0a7217da0a3c5830525026e236916a8133026c11b80988137026c7198415013602642e28649009a10a48fb840b108a3a4c68b84211fee42b41d486470596134c26a8e99028e40d220ac09b1b42403c04d915f1d1d026e04d809900d6013404a80b31e3d026e04d8d8f201e457c71a42378522013205fc47723d2148c1ae409b8132013420586490b8a0d742918477216e059c05f84ea8133026474a82370132105404d92d50c9e13ec7234237846e026c04c843b00964b544208d5f1ab63b6c3f390c721a211c423c85b50b6e1f3c3cd87b907b644142aa443ba5aa15a4216409b846e0264025843b1d25026604c882f0c51026604c8e3b046e0264314864f00d6025405990fb1e6e11641ea83f10a46504c1f084bf2072026c7774629813208dc314844125aa01ac34290fa8c5308dc04c92f308c5026641e80988307060c314409981324b542b487ae907b0264417c23700d60254416c0b3104d10e61ea90fa8133026421c8e38903f0f544f64099846e10e440f804b012a11dc87d83d5013201ac059409982ce193c79b845907e2148c8f484eb07c21bb404c822b21623bc240fc2370096207c21d8412903f475423b883d103210fa21cd2f3046f10e440f8237105e36da11bc81f087208dc8078dbe846f207c21c882d046e21046c884770fce370a420c64f09f520b640f8439201e1a946de4237a01e08da415c64f1755209e3279368903f10e440f8439104e403c71a4827905610e48078e9f1a3e348c4138477216e45ac2a28e750c9e2eac9b483a307d913ee297842917560fbc1f884fa905710e42c4d00f0f5d14d60b98d0907262b4a27dc055083a3fac7918175045614d21f6c211007a16a42d785890d8e0fb221cc43922be13ec6db92d5105913ee27d8d9510564b546e6482b897e504c2938dd289f74b5427d47e78c8a206227dc4fb0d4a364a27dc09525f20f84a098523105510e68af84fb25f2108496a843881d303a43f387330e56312a144c04d08520a2241fc29304ca054a161d39305860b2a41ec6370c8a002241dc66722a120e62278b5c879b10a4204864f08a2161c1e648359cd63bc440481630dda139a417c5691b6520b63528db4865b0cb42c3864f19ae3cbc2d2482b8c9e3fc41f884290b0e43c2403c0b30c9e10a42c3879925ea01a4403401f833a40240069129098a02f400f48278d4a3a7240fce950ad23a3a408cb93174a09345b8480382de2006026840b0c9217143a883490bed0cf619e82ca8fff1b7c2278acd1552092454243a38e320fc41f783f308520e8c225837b290d1ff68078eee8ff73f9495e815a8fe3194410891df081e12bca3e4695a91e113c34a44679306297c2278a64805b18dc7e98008800300b40004239884608e21fbc40107ed008601084668b4f186c2d347a58c3649323bcc61b2341032e26980ca86d700841b547538f4a01323a8cd0100990e7e30d839e86bb0d7402642f38c360bca370d35d0099193678f804c8c93193402646478122024c3cb45598ab23cd2321c3290df518ee0bb843c8c37102c02643cd884a0f34974800f20e518460df8b871d1917c65f58b41049e2f722f4c5652489178e41a880514d1174e1008052800b00143a8457f800a186a2b8c0050bd1156e0028efc8aa70014742452d800a3aa2295c0051a4914a60028d288a4b00146954509800a14b227dc0051b8d13c60028ec488c7001477b4447800a3a9a220c0051c990f7600283dc87b700141ed443f800a3bea21ec0051d4910e60028dc4885b00147694417800a3a4220ac0051c91104e0028e4a882300147274407800a38da1ecc0051df10f2e0028eaa8793001473342d1800a38aa14ac0051cc5090e0028eea846f00146dd422d800a3b02106c0051ad1040e0028da480db00147644053800a39da00cc0051d8d00466f78005802210e4029805900da006402680052722104c29284410c922102029c06d00a6209c00c40f7a6a6056a036c06d02060012036c439002202dc0298005284208bc2df90cd1bcd014e008800500be10e400c804d00a61f9426c8eb680a7105c37040198872004400c946f00a6034c6f980052842457c73d90bb1d65006600c8e9500a70044029800500be10e4069846322c21e646fa87790c7614ac22040538022006400291611d26191c3a98e988033004414a8005002243d400c80531d5a3acc292927880a7014c0088439016e0f2a029c019020620447574019a2c2004600c84111b46004420980191b4e004420b801922ae35fa008c01100323382008d1ed002100de01b8b748033001400884f10032191c02987f1134d014e323927724ba387200cc4f10022014c07b842d0792191c3f292d5092a003c00c806d1bea105c4d390ad0a4605d42ad909881ef004432384150b66372493c85450a4610b43f284952186003c2bb83b52796184205ac07112e1014e008805301ee02d4029801108c637aa05ac01100a608348ab80b4842f111c2bf420d802210e421e822b286103de20892771db502d68348edf0a523b92008c00501ee004405a8dd101ee004496a8dcd105e497205ac0f7002202d420340f7802210e405a804d01ee) (ReplayFast.packedGroup 6 0xbb41d4407f852a08b403ac4c50a29002e20f84bf001643f202dc5672911012e03a85dc803f012c00f900f25aa1eba025c01f00aa10244154031a012111a00fc05500b64fd400f81671c7200c49798d8e806338fc8d585650a8a434471d401f80aa016c9fa804b1c723ac4018807f00aa102421480950166369c32684531d5a148c00f407f9d6246ac2b2854521a23ab2025c09500aa016c03f805500b64fd48d591130aca11b425f86a51d6a515471d401f8096015437684e709d60f841f284bd08da42b48398175008a007c73c4099a48a12a42d7407f8166514202dc05b0c7610f408e83a880b70134223843d00aa01fc04c810300b60574818882321b10266062813b203e0574241895d0a8a0efc2a980cd0ae501fe203816700b70134223843d28120f2a02ac07f00aa016c04a880680ff015496a805b02064bcc21e405ba2be015602d864f0b1100d602a841d006a0e648fe83ab1e461a342a3823103be0a641e091e508ba1f7416987c70bb20fa436687d080bb1bb49a290d080b7025402d804d0522017415482ab0ce61c7c11f875280bb016c026840b1e6e3fc429182910b8a026404a80b3007604ec063805d00fe05bc836803b10121394273846d0dce03ec07e85f70252062203fc5c5009a10a48fb840b0126031416584d509a60fdc7ef82370bee35b47d3405d809a102c04c8f37012a02cc02a841d027600ec026840b0b8a10a48fb805d02de3c8c11587530c5e15dc2c183c7091201fc7c081890596446c07d86dd22ed017602685c505220172063c05b009a02542e2842923ee0a4404c85ff01c21e5c0638ed51cca04762108812818f013420580951e6e031c05940e180b60134214840b0522171404a809923ee17fc07082cb07ee12f479b80b302760b64026840b1fe2148c9f4803b009a102c2e287790bee15142ca93f703120742070c04d08163cdc059813b085217147b3820b0b7616543a888030bee0d143ad40c780aa107404a8099009a10a4148840b0b8a47dc2ff813b00763c8c11587530c5e15dc2c183c7091201fc7c0818905961b7426b90810cce3ed49f5919680ff166c2ca84b70bee11fc304405b8b12016c413882b07460fbc29783fb0852026404a80c704d2098c156866901c2063c28c882d007604ec9f3835f01f2127c03f816f19b6132468b40e184ca44240ba8feb1a3d031e2c4805b104e20ac1d1852f04be0264063809501c220b401d813b086642ac10883ed0ad647c433d8ff90e2a510a070c82710560e8c1f883ef0a5e0fec12f8429018a060c416803b027610cc9c2907703f209ec1c982e680b705242c4805b04c6099414f82a90cd219cc1c687030e3e0384836816f061a3a1c84f8d0a81c3025415682a9032e0994134842902b61004318822b1e46347a02dc1490b1210a404a805b032241b40b780e10166116479b89891326148c1f887970c8e192a070c14900b605bc836809503220e4c0708e890ffa05dc53983891d6903860a4805b0132025441a8701027600ec0b7880b0422067c1428189003a04cc07d846d27ee1514113909480b705242c4842901320254062805b01c202cc74790111e6e0fc47918feb045605d498e863081c3052404c813b0b12016c0498429012a3a3c08e805d0b9603841598684823b162404c814900b63a3c09d80c5085242ac108928b26ee1a1202dc429012a016c744811d01663cdc74f83f1282e374c8eb8dcc823b047409d809308523a7c791805d0456172c07082610d09047609d80c5085242ac108928b26ee1a1474f405b812a016c114811d01661ee44de411d8276016c08e805d0f7504761cc8093085202542d885cb056603843428d4f218e3bc2070c5cb027600ec33384850d8649a425b81a50239017621491f7083a0154791822b0c5e15dc2c183c70d0a122424280e080b710a404a90ab00b602cc79b84fb07e247dc34287ba80b742ac0628429027608440cf928b26ee017402d81d71fe20e841f8837b05f5075e855821126ee031409d928b0526067c02d805d003a51640358041012610a4301809508961c043428393059616c482382270ff611fc065831103ae204425183570a8a0f742d693f70bb61e6c3d086230fd61f845cc91bb137e2f420a4c5890132105468b8095029210a4202882f0166116479b852307e2191a417c13b0992202a0a4c16b0291105604c8589105e10a404a8415106b1e5c7f58e8e905f10a404a882f0166116479b8523082a0fc40c886470c961ff40bb89a08c8f20f441a88370c8d20f6a0b8646905f10a409d8095082a132440593a90ffa05dc84f8feb1cd9202e4058ea322b639d2405c055075243e473c915b1d61132613f8211101606242a284c90f651ee63dc83d50f773a7475191d71d051ee66d387559b5a475c6cf4685818a107402a8feb1e4605d41158d7112ce18c431690470aee11fc85c80ca8c974ea43258d9b1b99192e41b83d51ddd105620a91f70bfd191e7f08cff09ce1bb46d645ff818a105417c816b0c521c7c31592c90b0644ac31a85ff0cf645c499a847f019518a617b837b02a5132623693f687434a1c15d86c7099212e2103c3d50c8a32420fcd1f7040e0aec84783a1021e3d1c0fc4433827600ec413882b07460fc4297864f04be10cc31482a5056a125c8f8864b09710c4609d8041040e3d9418891f08c53))) (q (q (ReplayFast.packedGroup 6 0x10ac1c681f887232cfc8f5438f8c82275a1c6c14b0a4e07bc21580c683df03340a5c435084e0042052d159014a0bf4140814b03de00a21c2c37d01dd0dee21a83fe86ef0df4056435f833e29a2188cb6716c61c8c5b242ffa0964eaa17dcb510e4e2d3a176d4330fc50b9e34e864285a717143248779038a17da129d0d304a617da168c44f19050ae6324918e85670acc23b8230856708c414cc7e703f10a5650d8adb00e22a1a106c3d104190016241800485070c1c11340d381a6004213dc6451ebd007e00f8d968487007c9ce417d803e05f20bfc01f02fd08fe00f8df28473007c6744237803e376a118c01f1bad08b600f8de28437007c6754219803e35fa0fcc01f1bed077e00f8dea83af007c6ec4199803e377209fc01f1be904de00f8de88193007c70340c7803e37c203fc01f1bd901d600f8de680db007c661405b803e3392019c01f19e5009e00f8ce68043007c6784019803e338a002c011003201340698005082d006600c90f70a59006600280190aa614b40108027000a00440c384d1238a0ba40ad841700a60044069822100b5008629680050032154c0108027882e515c21e4021a2c2001403f8021085a01d41e440218022034c798819900b2024401e822100b600a200cc52d018e0c1c0088059003210f421a818707fa20841ba935321460bfc82581ef019208640b9818927a90066a2b84168013059c2034005a84a00fc004800512ba0ecc95283eb07e200442a28021003200cc87f90f70ab500662788f29003100864d6803f00b244b4050929b03ae0222002c00906fe1acc09b8011135a41dc00880090d6626b401f83b307d60ddc05092a5044a0fbc4ae837f026e01648128f65229a04fc7be80050326008429884b106fe1c843c58402804308941bf8593233e3ffc01393330046154c0b98d09064900161bf8011030e142c289877b02da12c47ff80048013004401f8059004225742a283b3254a0fac1f780af001201b40f481f5204a07e428c84a703bd07e60088021007e0ecc004805907d602bc4ae8545254a01b40f4902503ea12bc0efc6530b5903261f783eb2002521a036c01107d6016405783ef274209041be94870a42128c2528653204a07ec0368fd3019101b6805806c819308943ae86148013004402c803f00420ecc1f580af254a089406482af0ca6183439080088193004402c803f00420ecc1f580af254a08949d0824106fa194c004c0090a6203345e18b950e662ef2010c95d0022013411280591e1a08ec29e801100b2024401f802903be3c3411d943d026e26b41d9808b07de41a40109377019100860088059086e3c34a1e859d0c42526c796851d004203345808bc3177e2e54397843e83bf004402c8f0d047610dca1e8137135a00fc1d983b707e2084c15d81d78b3e47da09bc01100b2257409b90250b424f9409b8497096d004600f801081f3006c00780f883a311bc23a87ce83531064804419f94ce1c8c532418f816211620b0c741190d04f615c82a702824a1a05bc6430652173a04bc4cf0db60b2a025c04b1b41019e15282b100ce187a034c0690b160e3a04ac641227901562d981d0809716fc21d403587aa1f5200fcdb1003e01546d5803503ae012c71e93f5046d00d601a8055012e075c3f280670036430c24a852f084e012c04a8e3d0166116493d85971fa2145c1bc84b109720dfc07893be806b075c02a8097052208fc75983d5027a00d202fc38521b501566d8805502c208e202ac19f04720e9402a809500be02dc10d900f045a42ec121405f8472017c80783a500aa07e202fc1a9081604ec0cf805f079e4e04935818f25fa150424982190ca2477c2c28f050b3612749f381df044605bc9e280fc83bf077c88b867b0dee17da0efc2830d4d067e118805f033e08c40d487f104720e9402a804b1b6210420d4cdb104f608e41d28055035239f409d840f03bd06a611c83a500aa06a42a68eb2835306a48c18238835307ec13d813b007608e40c4819d035109ee11c8db102c30e9402a8160847336c400f823904f60f648b0900f048509ee13d90f5003e08e476f9161201e3b6213dc01f047209ec76f8ee122c215a476c427b803e012c9fa8e3c8473012c04a801f047202dc203852d0dc63fa211cc6a504724fd46d882368473012c71990f51c75063e9c0859524d5025e6d8801f0a5a007c04b818f047208dc1cc8421097e40247594239a62e077e807823e831f007c7574097803e025c0b0c04b1c79025e9fa852c8097007c025809702c2077c204839122fe42ec73d404b83be025c0b08eb31d6e19140b386ed218e0f9c0254097831e3a5c0b08eb302ce475423b8eaf012e0f8427486ed1d6d063e0b0818f22fe3a5475684bf2826149c75a418f8846025e11887e50092077c2979161012a02cc0c7809682c3077c1188161052a10948ef829104f608e47494295884a3a5c8ef827ba5c24b7400792ea82c308c40ef8db123be0a4429181611d5d09862f1825f80e22d9a11fc01f1d4108de02a8e968463403c00f81f99b623a820f1c4091755077e6d881d7803e14b20e8c639212d065ea348e868323102c8ce86510ace439a0c7c17524f63f420c1c6ed0df905de1f385b50b6e13a423881e28293059c0b182d0826718f412b92ad2119047619884ff02d903ee21a937481c343dc02940c78a5a) (ReplayFast.packedGroup 6 0x9c0fc80670dde1bb43738073000e04ec01d801127ea077c11f8137081619440f78291011e031c03a84bf09ca11b403485fd0bee3ed42a2818903f6460a034c01103f2019c376823f0522031c03993f503be0e642d885c521d604fa013c1f900ce1bb43738073000e04ec01d80110032057412182d90c6a08fc01382f9261e102c328847f222e2922033c073000e04ec01d80bf00ce01a412182d9047e263c987809b00e901a60338073000e04ec0088069018e14bc943823f002201a4063852f017e001c0fc80190c8a17642d990d1027e15142a6864f1fe2209c1d183ed00e901a681a81f880cf0044148806703f204fc0f080c680cf004414881ef0ca2102c0398007027600ec0fc801908520d742e291f700ce139c0ae824305b2024c062930f059618a48ec84a9028e0e5402d4067897a12fc26282cb012608b2003c00700ce02cc326406783f2001c008823f01663cdc1f88067007202fc3278645103e01fa033c011000e10a432791f700e64fd400c806925aa161c033862b1f960c2c38f944f065902fe039801127ea077a039c0bf002201cc148823e817f02fc118816502c6077a0b2c011222607e4064c46d0fcd02fe0088073105a001a039c07303be031c06480bf0566059411b40bf897e02fc0b1823e82cb032406384bf017e08c2099c1971d11032606380730192075ca2b8198819304cc0648b0b0b7e4304888413388ee04ca0b1c477053101ce06380730022058c003816500fd058e0b1807300fd058e1e6801080e701cc2368133897e08c48f4852703f101ce0089113000e01cc20c839b0022102425f83b10aca402411b40738022444c20483b10022102403985230aca07e40c1823e80e700442148f6c80b706fc48080ee806709245aa4007827e0efc2d98039005618f480e85d90dda175c1198133202e4a541008255046a00cc02d81ad000e18f494a8201005601cc164902704aa08d42d985d70a9245542ec86ed0dd21bc480e838b07921e4c260879d27360f6a02dc02b057e0e2c3c9878f0ee64b4402d877d20f64322099c3bf027e18f42d985d702c604cc29b81f082c71aac356822f0c2504ce09f83bf0c7a410410f83bf027e18f42d985d70bb21bb4378901d078e47141ac81330f061e240b14233846607f412a4163898208bc8e292970f9615541c5816308de1e5427287b50a1104ce1e3813f077e16cc31e85d70bb21fbc3e3822f0265087e09f83bf0b6618f480e821f0bb21bb437486f10f9e1e3c1e741338c7a16cc099825704aa106c2a843cf845e4714820929706b20e2a1e4c02b202e4a5410087cf00e609543c782c9046a0e2a1dfc3bf078f002c09f41ef8a4607bc8ce43bf877e031a1e0c277175a424c01a43bf847e0a4400843b7a09e043491a8a80814b10ac04880a908b641fc11d80a4806f0e0c115824d049200dc59b844f13450ece204804307650e36948815286ef0a9c15b821526ed0d9e33185ce860b294450c846714c60e4c1a082ff8e46298217dc2a305b60a6a168c4fd060909ce2e4823884d3113c643426785a2323a132c1870602428c410424186523d1211cc09108560b2a0bfc2f326e9041e083817e8437106c2bd421986ce05fa103c2ff048107fe3ef879f07b5074617d87410e6a2db20d9c4090596152ca3341458856024420685e90aca12042de814483531714324842b012210342b285f7248a11f419e419d881a0ed4324840d0b8a17dc3a8863300260114111875110020ccc8cf815301421d4a0c7c2b500c20a02081c4ff06f20c02025c40b0a96292201cc039009636aa01cc0391b5216e49bd403984320e7c2e286490c3633346648039020617dc2fd818f0446051e17986f9028e0a220c7c03905e6369c2d38754820708641cf84d309aa063a01cc1031b4e0ea46d6852700721b9c6a94039820606a41d4864904320e7c6868da71b5a149c2a284bd0b8a331c66584b501a2159c6d18da11b3a088c20c8039033a402c18393ed230e504c0ff85c10b8611d40e8876f04e606ca0d4c61b0c9217142fb81031b5a1b9c6d383a90a4e354a0c7cccd19923f7a081c2910205045e38e818d06ed012e08b81031b5a49b46d4840b031e2eac025418f820636b493686511b51012e6d3841f0095045e6d6926d022d01b62158091285a112c402402195de31cc94c8bca8033091c0d48bab081600640d4852f048e078c339866926d21bec13492d5071a063c0368239043600843768206831f19a420586730df60fc41f78427048e0aa414f826504c62e4413383951a2e063c28c8227044a12241a7816d0082406c024809f0c5e15dc1788cdf1ade0f541e2438d881634d2134c24703524da41f78019084e19cc154871d064202cc133c669081619cc37d83f305520a7c133826504c609a40c3809d072a00a40c78227044a0d3c020816c831f0a7c15483950cd2102c33986fb04ca098c5c3834d1a2500660d4852f048e063c00c41a980320edc1c6906903523fc429180b1077e19cc154871f012219dc33482ab053e099c33c866d055a09a469793c91a8212fc3a9839f013e028426b883f0ff200a468985a7100205ac2b28046877f34bc99d8d1e8353186c20481a8876f0e34834864d28a206a668b8d35073234bc68f84bf03510e36697838d001635f21d0c399273d0e360f08d3c8617077418541ef83de)) (q (ReplayFast.packedGroup 6 0x80473f4165967229ec5988b3316761a040b987390d760c1c3eb878702c903de003800f0026061c1fe84d103ea03da0b2c011028620147588b3d09ee470457c810b164d054600380110b56482c24f84ad19da05040b69181100a05940a88b31166a2cf459d8b2f077613cc3938ef082a301c40a8416597462dfc5d48ba7173e2e842798eca82a328b45178a37144628d451584f32819050653d8a9500e2284a08dc0070856113c23e93f505da511c0e385990b46412c5219003241602bc08d840309362e640c3850f02da0c941aa8e8c8253001c00891ab27ea1024922848121d210ac0ae8d090252071c3218a43274904a69fa91ab00ea113c09e8007002249149fa84091a1239bc0ae807508fa12041da800f002643a400c842b0c8604342d58ced0d8e08940bc410d800e041c0578185021608941a8931906a5042e00884fd02a214fc33d4107800e02840fa838c80eb001c9228409076a003c215845b0aae12a403a8105820a16aa03ac00708120ed4007845b21d246ac03a406f800e49142548409076a003c215806f0b5e113c327845b020b44bc810406f8022001c204924527ea05b40b9842b0902190c254847d076a003c87480192356290ca2381c70b32089400880070d6a0d3499984fd015e3f54103400d800e49148d5803908122b1c0068ad5095a12a450b8b0700e2168c540400d958e491487493f5235600e41d2806f156600340ff91c281ab14cc2aa406f80de2b1a006cac7248a43a49fa91ab00720034559806f81aa071c037400d800e0044204842b0d7246ac5679245090243a41d291c3058a1f847b88105142e00344c88ad10b4a30d422786510c9e2b343218ad70e720e4475b4105800e0044204842b090212ac2ab919d159a0bb43218a8115ae06ac39c8e7e801b001c0088ac70812003401c842b00e22a042cc8595288e2b4c22892450a4611b424e8acb0a0e2eac0778ad90e563ac427c91e881ab480c16b83b31efa491205ec007007e016420480b1222647742558086801b001c976878100722b1c00680d5017a00642978291152613b45668197020a041c0c6818b02162a040ee8d1b07aa348a085c0070f0200e40388991142e02842568aa715aa0b3c08587e10f6a092c2848ad30e5a1bb43278ad9143a2b5a085d32323862b3c0e68ab2820f001c56584ed0a5e006456387810072069c2158a730a324e9c08583ef08c2133c5d5855d28762b3c55382190eca1edc3d6848b091e196c32b83d50aa9041600384ed0d6e128424b849f142e2b540388a810412083c0e081dd22862acc1ab8a7323864f6408340d5800e455c05ec00d01aa059405e40d5800e4bb43c08039158e2a4c006846d020a3a4c0868a8104b2071406a8ace821b001c4c88e8f158e10ac0fd8071142e12ac250919d159a2b2c0cb84f509de29cc9cd80a11d2e193c36f4105800e0044563846d08560f5474e93f71322035412c825715a607ec038822b089a19443278a170ffe065c7508805095a3a8ca4591ea81ab12fc97184e50baa07bc0cb40bd800e1e04006842b233a2b1c01c80652452479c2508a1700e22a045498ad5034e070455982831f5501be50b807115010036008800715921e0401c92ed158e0034549806f017a2acc0dd81cd04fe07049138e81150201c44c88a1701ce027c19184db0ffd02f6003826b001a2b243c092ed085601bc07e91010082040400d80bd018a0ea406a81d903f63fb40ba905b015d03560038691158e00e40d38567038a2a0416082750ede3e543e287d906c22b542ce8593094e2b4c568920b15960eec992863d032d01be0038ac715921e0401c92ed1c660f5491383a71c6a159c03287991c763ca471e400d800e00445638781019e2a4c0378ab3148200340e281bd039e2a0408681c3028101be00380110f0200e40dd81c103962a0403881c3142e04340a0400d800e1e0401c89911526033c1358a41001a0af4101814115020ad40db400da5da06e45498ac908f2345468c81a7001a09c4740876f04423a5474c86ed02ee431a006c00704d6290456480d5159e1e0401c92ed037211e468c80cf158e00ac0d3884f060e04a403781c303fa00340a093491d3214dc0828a7326d60c7a0e1c0070f0200e45638071142e01bc56492ed0056069c42782bd0d8e0b5c56a8ab30d520d847d5868304b61f5c3ef87d90f7e3e5413a80d5037200340e18acf0a6e15520e1c5450ace3a5437981770bb506e623b8ac8825305cc0e989910022001c1048ac70072070c1ea9227025207240dc8595076e482c5208e34838738cc5498a21148206de00887e3246a06dc0e1810c83a705cc6848a80835b2f445e987391785067e392819e833313641e541979d2a0f5474f41898f6251e43ed8aec8307001c412922880ab3a2c74380551d1901f603e800683030a9489d4165a836001a0aac155066a0d1c0e9815a82c71f340b18c990e5632520b1c7250e6e325a09fcd2d000d04de35e86eb026e1d0439c8c70826f1bac6398747197503ee31f875e818f001c21b815f0da6173431840bf800e0a9415881810cdd02d64c980b5131502ce0038061030202a204dc007081613541394093865610ba048c3c50cb21dd203fca6314c21ca45284075a88e51448254073930225ec127897280d303ec0034067a2ae001a013c00722ae3a7a008c091000f) (q (ReplayFast.packedGroup 6 0x4b2217fc12523cd0bf6091919a85df048c8ce42ed830e18ba175c1870c550b9e0a5851685af052c29042d182961472167c12308ad0b2e0918454810f0164043408980b20222164c14b0a3106ae0d58038812f052c04b42c5830e47da161c14523990b060028440847b0014209420d800a1042103c005080d022e02c808a802b005413c40c38036030c11f41b3812e045a0ccc5030a1606cc05640d3852601f202fd20f255e02b2021c0430e821d1c5794043808626745798ae90e8a113c57740438e7e1cec576899b089e2b9a016c1232495001601680050f5d00b6033802d082e0664069402d805a01940928005041a010c0e482070b16017c9ef8039017616542c881ff135e27b48958071130100b60168067033100b60d081df092a00b20f1c35118fa0d3a0bfc00b1d6104260a5817e80a7034c20b40058212105c002803903c6014c2e9848683c704249f08416800b042400284168213078c01c83d501a60134296841b0a5214ac7998cdd04ee47f402985450d1a07ec10181fd07ea19645d685630aa64714175845d021215e417741e381a60134296823d01c107460f1851a81d707441e140a581d600a2003c0a5000d0046008869680db01b400342b380220b42081c103000d045e08b8006841b083400342a580220e12140c281000d08e611c800684cb0994003404b8022012a120c01104810a76008837b000d05fe0bf8006812f004404b40b7802202da14cc0110b01047608e8006852f0044161428f80220cf213ac011100909ce407800684db130c003426ba696001a121c56f000d08fe17e8006847b0c0c003411980220462077c01101dd043e008810e84770c04003423780220eb200bc011002d08d6337800684670a3c003411580220452071c0e3000d07ae00881ea81cf00440734231873e001a116d439000d087e5838006843350f400341118222001a107c0110739081e4e6800683ff44bc00341f9a4be001a0fbcd57000d07d6931800683e30a7400341e3a286001a0efd229000d07668a2800683af40ec00341d387a2001a0e4d20b000d071e83f80068387131c0034135826a001a0dcd0a7000d06de9908006836700441b241ab852e001a0d4d1bd000d06868348006833b0044194419ba05e001a055c0ab000d06563de8006831f004418a418d9e96001a0c2c185000d062e7868006815f02bc003409f813e001a031c063000d01860308006830f10dc003418180220b2a0bcc01103ed05de11e800682cb08ec00340b18162001a02cc059000d00a60088028815b02b400340a98152001a0a8c45b000d05160c38006827b0634003409d813a001a050c0a1000d028e0518006824b10c400341238856001a032c065000d02f64bd89e100e226a2001c0bd000600e2006c0110c85000e09280070022000c03593f50a5e04f40f18637003200342a2842b024605149768e7a824b00ac00685450779048e2eb85b10365000e97681510c6e05149fa800d0a8a3c9c69b8d331c763ab473d8167097e0804a148f3904aa4a5400181250246066c1ad826d01b61df427287930a4e0e2a0a8d2ed000e10ac20484510a4605149fa800d0a8a054471d8ead02ca39ea0a8c007081210ac228852327ea00342a281511d6238fc73f8165897e0804a1492a90005054640d800c828b159400641298dda4e7c384896c823f38e40058e3c821b002c750407f80fe0434537874114b10436393873514ad041e53182ff08cd0416003912f2096041206ac00703b248840d0828081a3063c0034099800e018c0f4845a80eb00440038697070a02b2037c01105cd0036204924509020034037847d21d24fd48d582250c9e001c008842b0c86006422884a900ea001c1bb85a50b06411c149823880eb05b47379201153a2a7c55087371d6901be003800d08120ed4007864d0c922eac0ce81a8801b01bc3288007002210ac0378075248a11f4240846d08120ed400990e927ea00648d584511756148c254806d0132071c52183770b4a0514870911503da0c1c11c80d1067a0d241998215097a050c08382bd001a47a471f400d800e4914215840908a2127425584a90a46003406a810d023e32a45348cbd183a04243ac411f8e5e306c2338cb9021630da086ca5318ce302c6388c271496065418740d581aa1cac3998c6914aa3034614810b861e4afc8e040d581aa30ac63c8c6d14b2303c18786810e9503563a2824d17f5003600392450856102422884a9001a047c399874515e90266003842b08120264228406f800e4914204842b01aa114425485af0022001c20483b5001e10ac09480af248a120406a84510c862eac03684a900ea11f400990e927ea00648d581c714860ddc2d2806f03da08540c0810d021608a43084129800e1024922842b01aa114425490e9235616bca23904a8237001c050943a81ef189407b87390e5a1d1c63d40f781ee1cd43a08cc081ef31dc3938c78817f456405f40d58022001c8748225025201d42278637248a120420483b5001e004c9fa91ab00720e942158643023605442cb80f702da29ec54d8aa1153e050434382cf0d7e50cc25087df24521efc10080d50b1d03de008800723564fd4204813d248a11f424083b5001e43a400c8039085603dc402816502ee2e641c1860d015e06147968179292a2e9c0388a3482f32e84038830482ef) (ReplayFast.packedGroup 6 0x3344e0408985e2111a005c089001640cc223408980161914223400b809a02240a4810902ce08f4005820c8113013429680a70442022432085d325e1029e053855307120e4c4c840a7814e001408e84d8814f029c002811d02ba40d421e40a7800a047402986ed0582118c29384bf23d211b418b408980b200140448531023a029a044c0050112057408e81f9819a10f410384bf2822504c376841709ca111c01f85608113016404480a7832a07e410380a70751022606680890aa615fc1c4839315990226044804d04420386070852c8113014c01f808904490c5e28f822486130c2407d87410e6a32fa184c0fb18ea1c9c63943059f563062168c72718850b1e2c281c8857f163c17d85750b5109ee74a827b1d31084e18380c102060b7c19b833f12e6260c4bc898504024d62105c20b04260aea141c73714bd066e414860d290a02ba04ac09514823912095c5670445040e1198394818308cc9404051818214bc01381030a5e009c02893688183209c013c52f004d02e60fd81210ed1009e05c823b01820a4401340c189a20514091844d031e005c1bc8d11036d009e01380c11755009e1ea802700ce066c09583e7218e3a8a0cdc15d02ce066c71a40b980060ea405c840b05b2131403380c107aa065c095c06700ba3a8a060c44d00ee47f466e846d0a8a0c743638fff1f9e521a05cc21f00a3019c177864f0006024487d805081230f54048819680a3193c8fe846d19ba0ea416c84c500a23a7c048c0b91d4101460288563210e04840608203096604ac24480910ead096e23b8e348453276406b897c83c302f44da87290e5e26cc4d881bd833a057a0bdce7d03c239e20a6c55d244104e609180590162085401e806b015102966058fab18e101de225844d07de01dc01980a104b60534052817b161e2e4c09c87a9158e30940ab83ae82f7093c5958afb02721ea45418157075e2d120a6cb53049e310a052c40b04b602c4226844b034e01dc019809f01420fbc0bd8203049e08045c98c4d029a029426f8ac6814b2c3c18c8c251ad60d8c1838343180e1a2c138876f0e9e1e1c3f492b10dea136c0a18c45188208940b681bd039e02920bdc40b00062d5c0bd82291d29096e2268077016200cc050844b08160fbc6408c4916aa2c441638201174a096c64881a709be2b6c14191af0f261dcc5a187d31821096e5d28b1102721ea456d8157075e30b20a6cb0f18860b4462784f71d6104e63d483491ad501de0a6825b00ee04e40fd844b089a102c05880031d6a3a542f5827706fa009c8cf414d84b6102c03b83f1089a04e4050814d07de166c423830505d60afc16ac6411d650afe758800b1e05096e0fd8139029a082605880030c8a18f474c827703c9069e19193b080ef02c409c844b081605340fd822b04a2069c64287491d6a00ac8be807683cb3adc0d08ea2838b0b540e0808a834f102c0fd813904560534128873f1d6a05ee05880030baa18f41d58e970342421c747414d845648ea09cc44b089a102c1f880b1000605346408c4902722e9451f8c11057e096c5f5835b03f600ac0bd8c8f0d5201dc83d87d7256505ee5f581fb0b36211c17681c91916324c3078ea1029f09dc74b413998922fac1ad8c81029e323c2cd8c8b0d5a07945d2822519220c8c62481a70382304409c825b057e2d0c3b78f951f1e1e4478d414f974a053c5d282090449053e35c8c911892053c04582d50649053e0d381c1261230420a6c44b0816000c0a78c43029a312c3a1817b189a2e4c18485d5188a071411243099dc608a626d91fc82f7053c5c9814f0006102c2258c43029a312c5ee874302f6311c0f68a3f180e089c18383492572481456381a701ae1f8c526417b8c1607945c98a3f180e47fc3eb87c5259e15f46228533038a4c420a6cbdd0b36311c3058b93029a31344238c4f0e6205ec96785a1188905ee3e487f306d21b441138333184905362cd8b93188e08940d381c1038a301c622868f0baa05320a7c44b089a102c1268be502f62fa45b88229044a2dc43a481a7038207145ea8be7057e1a3c184814f04e217547ca8bef0f22211c8d98bf086130c1c184831717b22fbc349831a84532dc491e822516e105ee225824d17ca1d2420580b1000607b42cd8bed16e205ec045822905aa0c1c5ea920521f63a620bdcb71034e07045ea9309257205ec5f74325827231245f58c911cae323a019c5f1064a00cc6244325849609345a343238f861d2439e8c4c8643295c0388b4e863f2d2c3a08b64858b20cc52e41a9835218740e4422d816602ac15d410f858a35c411681c7021e0bb218aca31144e093c50f430f807a02c4044c21101110856091805901620632035c089072e021a023c06b008d02ee03580ba811701ac10a4039811600e2043c087007102260448038811b023401c4213842600e2105c20b007108461088038810b021401c4083810600e209dc13b007100fe01f8038807700ec01c40b1816200e201ec03d0071016602c80388617107c3034105820a0632025c65100950bee980829a828f051c11840b787f202da08ec11d02e5062634a8188855b01949c84125824a187a08dc14b0235067e373819e818b0b7c17d40c3818a030a0d9c1b304e906660a58198817f0ab405f41178296045a182c14b06410c0e0c383de829300140a44301830e))))) (q (q (q (ReplayFast.packedGroup 6 0x14bc257807b80e601ec043872904c2324a043ca67192201c45b2407b8e7e093c3998b6c80e7001c22780b100e601d43fb8725064101d66268725189d01ce03d8a5300e22d2a035c0ef012e1c72034c10927f22e7439f8bd280bf44e40ea40558c92171408c82eb0a721d42016c77f0d31002e25784a901fd001e0058007014e048c035807300be01a4061802d022212bc256814908b21a4c24687f50bde205c080800f047d00b6003800b024601ac039805f00d2030c053802d0596116420584a900aa021c07f40558016001c01d80a71ed6041404c81c4805b001c0058123007601ac039805f00d2029c31b85a3017a0e2403a814909521124046802d0c9e0784124820100aa09fc73c8e7b025239f202ac055246d0236003800b0246030c01d80fd01fe0574007804102a208ac12a82011cf200b4a048e7a80eb1a4c24685ef102e0b6405a4069800e029c005852f26d2052493d848d0fea0b9c24f84a701f9017e005806b000e00ec053808d00be14bc034845924f602cc2d180750152129c09e82c88153168c3588019024644ac05582250b3a09fc02080d480eb002c0018051237227c44c280711365017e35880190246030c03a805f081602ac0f9912b0e3e089c11282f90f6612a424f84592006167431081f1031901ae0058007014e0064091806b0d66023405480c300ea017c20580ab03e644ac38f8227044a19c417c827f030647cc94c87050892188425c865d015902a603586b3000e029c0058019024614bc03480b301824a641198785066e44ac07c84b90a2602a2060c007001601ac03480b303ea14bc22c80a7011a048c78881e30182144c25c80f109610306071858d015902ce11380a6811b048c0d9852f022e08f2035c00b000e029c091806b1f5e1db41eb852f091a1fd42f78449018601bc080808780820892035c00b000e00ec053801902461954096823307261e140da80c1225602cc35040138206030416e808c800f01ac009800b0006048c003808700ea017c0f9871f0ce20b3406887050352112491640d1824620a408182dd096e068424d4087800e004c05383170016048c09692990f0a06d408180c1064e0cdc0c482dd0d42023404386550c9e01c44c2819f130d02ce0388213130d021e737801902460a0400d808709aa134c016814d0449001e0358013014e0c5c00581230d6201cc363811d01a2052409d84af09520cc41a1816d000e06140ff8381003601640bb815b2022168c05e811f01b61ca44fb89db1309001e005812302da02cc1a18019000608b415d80630132023405e8007008e073c110811f01b61ca450289f713e20e9c13d40db93ba261c06d89f881a30474363800b024601cc358806b0026029c18b801900ea017c20580ab03e6089411682bb02da018406881510152072c0dd8114823b1b1c358806b001600640918e6f023a017c0f9822c823b002c0918e6f016601cc358801300320524257811d00b202340ff820a823b002c09180a7062e39bc059815d0d8e01cc35880130032047404c81c5038e0aec1a7837501590476005812300e6004c0a484a303be12bc00180a7062e2114737815d0d8e1ac403580bd020a112408e834f19da088479b809113e21ca44f9411d8016048c00c82f7045a059c08f410585820b3a068c34f12ce04ea039c2df020501ae00980a70016048c297811d032a39bc18e899702060b7c3b04013814e0c5c005833f0692004c29781951cde26444cb87350e8e267c4cd8069108d004e18b80a7068a0ccc1a4833f0016000c09181b301a20fbc205820d102a004c4cc83d71cde021c0af80b302ae006c0c2815100d602641718a8e80d7002c22c84af024639bc059801900e61b1c0ec811f01b208a2009c00b024606cc1f7840b041a004c001881508921db42d1806b02220b947e3406b816a12cc043836b0b2e0722009c00b0032048c02c8215015207fc0358013010e05644cc870b2786168c04640d18016029c18b831b0bde083400c80d102720892068c123033a17bc037815f1e4a3cdc2f7883b068a048c0eb8225020a034424d9221063212da18dc2cb00150c5e053800b062e1dc4380840b05950c5e18d8393014e002c0918d0902e60c5c18ec00b0a5e1daa18dc3931a1205cc09d431982220b847e3431780ea102c11342cf87a626cc12789e885830f4c39f872513d5085e1dd8216847b1dc4380840b059d07de00d800f0889045e1a2834903ee006435980690da6045c37d80ab0e321a7434d82bb044a03f41709004841b198433586fa83e70dfc0bb80ac83674a9c0d880ac833306640d98c9f0e5232720d9c7350e8232920cccc5718aa1c9c6284149829227ac4f4872713c505260a48a110e82280a0a4c7290e6a280209dc99f13221ca44ce408782ba07ca01dc13b0076021a084c70727f21c943998b9a819b4fec3f640a7814e272408489bb0e661cd439789c3138227142d184af0199042600581230206030408440a78016048c0a480a700e905260058123033205244dd4199801606644e184491382102c3a3874103650666005840b033226ec3a2873f0367271442389c68333002c0918149a58a040c084c2dd019b25d44d189bd00e20232053c1230366066438c82cf002e188428880ac80d3048c20581b303321b82005c089009a002c00280a700d205249e340a78a62) (ReplayFast.packedGroup 6 0xbd205ac383004a01e4005921b06221e140b1807106be0b7499c80b383720a6a051c383004a01cc03cc00700b202c403a814b015e08ac12b86450c82111c026852c804b001c0508025042a01fc03a4025800e0094617800b004a00c403c83111f9e0dc400380a110521c340da807302c6028c0c980b30ea6026c2d780c51fbe124c0ef40b38006029e3228641032e068475940a3800e112c5d54079804a00c4005807900e2058a03cc0311f9e0b7400380a106be092c51c8a3b0e4628f2018c0070146142c298844b002100967e782dd001600c403c8071014e0094056c6e50e7a1ce4647402586e2001c05180a9004a005a054c0a90e4e1ce464b40a9992a1cb464c40a79f9e0b7403c8071190a3f3c16e807900e2001c05080a717ee01cc1258266814f3f3c16e807900e2001c3918737014e1c3c1348072814f1cdc7e782dd00f201c41b88007014600946408017800e005c22680ba80f3001c0538a6114be1c8c39b8a2d14c601e452e40a7800e029c53587430e5a299c53780791469029e003873d0e4e1ce45328a6d00f228ca018c00b005a0dc40128fcf05ba001c41483930176000c018814512ce1c7c9e982cd097500c60c985130971002e0058075001600c403fc175028a0ea48ed8206806301fc0538707001600c4026852d0c82019c10d87ae8063002c03384470f5e19143768473073640ac1f38030814f01fc00580a9014e019c22383a90f5e191437684c5073640ac01840a982960014003804d0176016405782070a5a08ac320845f0aa6095c1c180a702da0ea482682e906a20d3c1108cec814f134411d84a305ad01fe005807580e6001400481f880e702ec003404b85be3f3a010c0a70611002e003800b00e6193c010804b0896164c00c81230a5e12a41fb80ef0302090c00d807480970084005807f0c9e012c00380b10a8a000c0d082fd034e3c9c0cb4021801601fc039864f009602b411880b3015231cc0d081a70dda0082054c0a9049202d431385a8816b2fd43a08bf88167193c003844b0472188c2d440ad801601fc039864f0096001c058800302460fbc20086dd057202b410784dd01de0a9413584af010e00cc3768196815b002c1f78ff081530c7c5ad40998486009405740738016193c03f804b061212bc0038309016201cc04387291926097c534407f80163ff403f864f060501fe7fe800b05be3f3c10c801b00320fc4327807e8097002c00c863700960b7c7fe8fcf060608641f8801b00ff087c254807588021ac436184a30995012e005808d0c6e00643588075057208c42e2859305d60fdc04b804a80eb002c0d0864500160234001807f1d2a191474f8007016209dc1278637024620ac01982a500e901fe00380b1000601fa046c0070162000c20580770c8a06840cb4021800e02c400181968017002c205807b004101fe32281968043001c005844b089a00845ad809916ca3ffc1894021800e002c205844d089601fc0588021195e32040388a5d095a326c046929909c22b92046c0fb18be1c1c12480ab28550086005840b000e1134225807f016200841c1874100ee021c25384ad03be02a46504021800e102c113844d07de02340108c7302ba0b7c7e7832702ae2c6c1d78c38811b001c2058227089a0fbc0588727011a01dc0388a53095a136c629408d85be3ffc7e79299064e2c740ab8af1075e30ea03fc07b17962ef43a08727172e3ffc5e6407b8c8a0b52005c0070162048c358807f055e023422784a9001614bc25784a300f6486c0ef860d06e20db4057801b015a0bec059929903ee054c7378295155e092c3928aac8167001c05882010032464c22186450c823b32056c0ad167a2cdc3928b3a815b006c00380b1253207dc0a98e6f052a2a2c3928a88801701fc046800b00f7001c22780b1024614bc257827500f5002e003844f0162048c306837106da0e4c057801b001e12bc056905300164a640a98e6f052a191432082211d6502b61c9821d04fe0ce40a98e6f0281023603f8123011a18341b880af001e0074056821f0b3a180410e9220815b01fc046821f000e18341b980b10b2e194411280ad01662f0c5988b751776080430786ed1d9902ce003822501621c9c59e82010dda39ea056c007044a02c45e98b3b16f22f1c100860f1cf902665b38b650e4e2d6a046c123011a18dc04c80a6811b048c046830901332eac13a408d800e02c400185970392194404c809101190266091809904ea02ae00380b10006009c046d1b904f501fe0918ffd00d6023403f80a78c6e1abc07d407f800e02c47fe812300d60234075800306120264038807f094e12b40ef81990b3a029c32880a90e521d048dc83a7195502a600380b1000609ec40e8196814f001c7fe808d024601ac18480b101d60264038807f0b3a12b40cc84a7040207f40538c5b18d60e9c3468597042e31ba053c08d024601ac0038ffd016203ac184809900e201fc2568199014e136c63240a7811a048c03580071ffa02c4075809900e201fc25681990d12129c17280190d621c9c3658c5908ba029c276823b03a2046c15982b517be3f1c7a780cf0b3a31741d3847b0f461fac1178712814f01fc25681990e4e0264001859d18ba0e9c74b87091d25026604c8c4d05a2313a04cc099190a1cd464c40998e520582046c12300d6001c7fe80b1089e)) (q (ReplayFast.packedGroup 6 0x76008800b003a1684012c053000e02ec2238207010619149b08818803b004400e800b000e081409b80bb07c6111c1038085019212da00ec00b003a18dc00fc1fb04b10076008801d18e61bb4223401d8c8a111c008c007016200fc01280030246007400581fb00223a3c843801f005a010c415864f1d2603bc97382af054216e4045808f1d29010e00180070162048c13a8e97052249b40cb401f80063a3c2d0859b0b462eac74992e70b6208e42fb83f7032e16cc74b4011800e02c401f8025003a002c0fd805104ee3a74008802d0b42043415c82f11d3d004600380b1001607ec13b80511d3a149c25f94131c6a007c00c80030246259c008827501de0abc15082430116006c024864f011e0a148558d71204e065c16c805c807f009400380b10246002c0328031005a068413a81b700d500c62cd81c8804b001c005844b089a04dc2cd81c9081601dc1f881fb0043001c0588003032e082412a822b05da02449368e96803b002c0fd8007003a00c4010816f20da112c226840b004a48dc104828b15dd00c600e80050aa60e242bf8171007d008600e800b03f6001c00180b102de41b401080251626010c2cd827707120724741402580162b3456b87390e7a2b542d18ad2804314bc0108007089e009400e906d02de048c01882a5044e3e6c546824d153900c6003844f003a41b40b780b1001600b403484a9095e070407e8031071204ca018c01d20da05bc29a8ad70e4a2b62010c007089e009400e906d02de02c40018123001607ec169806d052e00b42d084a3095212bc2fc81df1946070418680fd1d0e0254589827704b50076003801d0042112c0184021804214c400e403f8dde2b5a018c01d000e02c401f803100b500fe010801d000e113c01280b1007e016e01686c3003a008400380b1005a12a425180cb0016166c2d086b1089e009400c812300b6060488b822700d1016e20081a3052500fe00c812312ce01b407782a5027e090c38b82a108020fdc00d800f002e160c087828502e5009600380b10246002c01280ef00670abc150808a804b088c0344021803a14bc0a28020803b099400e4021800e15c405d8078803b01d400e800b000e048c0108137089a00ca010c01912ce1acc171859b0b46087c1f783f10042071c96b4021855e07a41768720803b002c07b85a30041005e4b3871b0e3e054c00d82428017002c003801700b202c40028075029601fc69382070a4a01e405780090456007412780250e521d043768447009a14b401f8417229e0f84146403f807e4a9420683b508fa0a742af4025800e02c4103805900ea052c03f80af045601e41c383890ae2001400485251a4e13b4012872f0e8e139c27583e107ce11dc30b8473082e14b4223803f046d009665d8bcf15e62c7c0b68331028630f40be87630f063fec8e086c921da330200ec01700b2001c0588075029601fc057822b00f2002c12a873f0e8a2da200bc0250016001c00b8073003a016c5b487470e8a2d7c2278b6480b7001c39d873f0e8220e45b1401d8016001c5a68b4f0e6e1ce45a5844f1691005e00380bb004a002c00e8137005a1acc0038123089a016c0338097010e08e400b818f0c3206dc248801b001e026c33282990b56177c1b3409b848e14ea043c00b004a00b400e8137000e113402d809721da048c26885110a1a02bc25c84b100c2193c03582a11f8e03d4078808706f20d3c83640878016001c3ff804315ae1ce456a405b800e113409180338c9e09d200ec00b004a00b4003803100e6048c001844b089e14bc02d806d054a09ac1008033003a51f473a83d51ce50076003800b004a00b4039844b024614bc036844f0b5a188c0c085830b5e0a9402d803104d600cc12182a10562006400186b3010e1a8c3d58cdb05263f1c0e6801c810f026c0168967010e0c1c1138b868137092c1278be10e6e2f8a043c2010006029412481970dda2fe200ec01d20a64994570906d0dbd00b600380f7185e06fa012c087005a026c05180250a5e510a043c02d0136028c1c1802500f2002c00383731e5a2eac2258087015202b405980710a0902ce0058b5f0e6e2d72056c28314c1021e00580ad010e1d0c39e8b6900e229aa043c00b015a021c39c8b6300e22992054c2c5190100b600380a30706009403c844f0c6e002c0168007089a048c1b9864f00d5026e01280a30152026c3c2800b0ca21834059409b814602a4205870d036a002c11887a5057241c494c818905b2026c9cc40a981520bc475640a9804a02a41c180790146180c001812300160bc405a80af0456094412b82010c6e39ec0d090ab032e16b47858162816b012403281971d2a3a7c88291fd204e337423a841926fa2eb2054c07b2436001c0518383004a01e400580b5089e00b601680bd015201c406080c314de1ce453640c38e4e1cb453540c1870601e4100820307260c1c41482dd02263cb47e3836d019e030c393872d163e307c61e826f0da203045e740c3870601e41008393060e030c6118fab1981030e1c180790402080c1c983070e72308461f8b210d1609c436781ad01831dbc94c878705ea197a05ec38300f208041018007089e0e4c18388290f1a1e9c038810702263cb41b680c1017a0c1465a40c199663eac60b40bd87260c1c39186cb182a2efc619868b04e24a643b78ae70f0e) (ReplayFast.packedGroup 6 0x182436986fb0d3e00dc4238015002200fc0c38007003601340b5806f00f6022c15080ab233d01ee005883b0032016c304884700c60ad4157818b1706064a037c0ed0fc603940f5404d8016001c3b380fd1e3a1f8c03180ae806f002c1a083731e5a03f200dc6df06920204041880c801f005400e8019002200fc0c3800b0c9208c42e282ed0132006c007806100c6013480383491002165401b835c809b09e4011c6b30576022c1b986de802b007400c8011001601bc03d82310b8a1bdc37c91f900fa118433d80150b060bb200ac011003a002c026806f00f6000c118807d08c2102c2e282530df247e400c86f70cf6023c2f9815d254e189c09a854303b2008c00a408f8b8a160c175407d80de004403d823123f2013400585f30df217141998345000e007400c807d011e1d4c1808177012a051c737409582ba0064049d12b01f9023e118815d030e002c04c92a70c4e0bcc0798e6f2202150a03ec15d0036003c04e81530cfd01ee112804c80df01343a68010809b057400e8011009a01ec03e8085010e01bc3a885c50b260baa037c011003a021c04286b1000e006401f8187001620ec02d86fb001a031c82386d900ee027c0b282eb069606942cd8ced01ce01ba043c1870016001c2268649001902160c3800b000e01a4036800d089e0d7203ec07b009a007400c801100161b4c37d86490ea201f414492a70b2a0bbc01bc5230102020c5cb803716ed020e127813081032cdc591824d165101f63a8823100161b4c35984cd1fbd01ee026815d003a0044005869f0d261be41a5807b0156259a03dc64f00db03345ce8bd10e8a2f32026c15d003a0044005833b009a39bc036806b0d3a03f416e801f0036003c080406d803a013473781b500160cec0ae80190022192411887510b8a1bdc1818f2d01fa11847ef406b800e06d400c8187001620ec37d800d208e1b4c226806906063ff2026c01d036a002c195815d003200440a3805b009a1a4c02587c0809b002c008801d003206d4195815d0586051c12e818700d201340064069800e112c22686c0809b0074001800b281e0cac0ae82c304ba050c3c281b506760064183867d0d3a01340e382bd05b60b740348bd1178a2e247c28b3c80d301a40358a29171a042c5d7406b8a9e1dbc7ca87870fb247045128287171d01a65bd8b8501024702026c00b06560574161825d02860cec00e8011007e0c1c96980930036062c10c801f0c0a3cb415e806900d6288c5928b8101b20132035c06b14522cb406b804c80d7153c3b787770f0e3dc48e08afd234e2892034cbb517122cf406e804d840238ba00ec01d002100fe00380b1003b01340444011800e004405880e0802301cc036800b007e1be437b8011003a01a4035807d010a000c04187091cfa3a5c799807a810b2d9c2f78b3c81074bc4757407d80da00fc00586f90dee0044034864100063a5c13b807b805a3a82036c20100d605ea01fc05b0006002ca078011003a001c0348019024601ac01f844d0b5234ec349806d00ee01ec2c78f09056a0a8c157807d00de205c7e3407b801634ec0ef84a700dd01c603286c7024901be112831500e22ca459e8733166d01b63c2804b1ffa0afc1b781b8807f0044001800b281e048c00686930b561a7c037806d00b620ec00c806b0dce01ec04280650b16007c041826d007e0a3c29385b1218a3ab2042c00b107648b2041c1df00ca12ec24c81251f8e0dd411281a502f20d2a00fc123003d01ee001800b281e048c006806d0d8a000c00586e700f63c0471d8ead02ce40d203dceb31d2e39f49868e3c80db048c0058007089e112c0de85ae80d70164039402d803200b2034c00b0d6a1ac488e820c80bb052c00f405b9062002a02cc2910155007e7e79339015d007600580070d663f143698245055202ec00e86750cca1bec20585c7041e156420585ef043d00760058245055e3f140db80650b1e001c05d80110522000c005940f108e16aa008c00b00223f1412281b7055e0a840458058802307ec003801d0176007c0fd8011054e0a7c00586f70df200b402d864125e1016e7508003029e0072016c2c72686077a008c1fb002208ac00e802d1d66191412a402da4da0e3c73d40118022007c17182e1005a166400580070bd6112c09182a3005a0034332858f03be1254291803f83be122401f8eb3272e3ab201fc00b0dce1914936902b04e60ab2016c0030016503c00381230b4a113c226806f0975007e0fd801d0022002c003808b056a0adc15582af03ce07b40f480730246007c016803f08961134024c07b00872ef45cb8735179900fe01f80030016503c41d81fb003a022c15b82af03d20aac0918235000e07b415a819d00de06040af8f130392113c258850f245900fe00583f1016d00b6091800b0df2194401685e5222e3c4c17e82910952128c065807c805b102c0918559030219d426680d2803f08942fa85e70be61bdc37c81810a860a4c33d84cd00f9007600380b1005900461c182db0f0a3f3c045807880170074008800b0706007a00ec0110f0a0e4c00582db07063f3c03c808b0c0a06e496281fb000e18dc3228641011e02ec001801d0c5a166c0cb8162803b3bcc13b8ee08023002c0fd8011003a0134016c02d0c8214b2016c00700ea02ec0a5805900fe09f4057401d8022002c00e859f0049))) (q (q (ReplayFast.packedGroup 5 0x54044808700190056002800f0016006c34f86fb0da61b5436b8007003e005402980bb008a147c10884ad00710056005800f002a001400d869f0df61b5c36a86d3068e09fc1978263041a001c0918239089611340108e6f220602fc0ab818503b9008654c8a9d0e622a8a00fc011000a01b43298239003b001c225844d0bd5006e00d800500161b9c001827b01560014003801b0246003c00a81d503f60044005801f0daa1b4c0ce801d089a01dc018859b0041007e0078015238e0014005815f003a1c6c121919e803b001c00d80b1000a000c007801503aa0044036844f0c9e166409781c90121006e007801503aa00140124015800a003c00a856d00a50056002800b0d361bec36986d50dae0044003823908961134034859305d60122008c00500b6002c106883b001e001c1a0833b067e0cac00881230032005400d801d0d3609041f7844b089a055ca4386c100d61684829819a803b471c0ea8605015d006e005833f0676001400786d3258a017a00ac0110032048c005833f0676001402d820d1076003c7e7804b05b6075434d82410df61b4c03440118706002600380bb00ea01fc03c40058016001419d800f0442002409391c700ba007c03a40098ace003a002c0050522001c00280b100161bdc37c8009001e159c1108f350b8e19448c4840b0032000c2d386e70322148c0d786b1095212bc251911503b6032c2358e6f1b3207ec27384bf098a202413b8e688013074c0164005801600142f685e1001e159c110800b0dee001c05d8075042200f40a5947f030213349244005801e00142b382210016462426c807300fe08440aa800902da1c42007c00b000e004400e80030032003c00a86490462171437b86f90ea60bac04f817700360d141a4858305d6150418091f9007e19ec23084690052024c023401b8036003c00880150c921714175801d00161be43a885930109006e008800f002a1d4c0bb86490b8a08c48fc801d0816002c37c86f700320cfc7fe8f2d00aa051c2ac908108ca12da00ac00f0022007400a800b0c9e0894006834100d62a7455186930e562a7a006c00b030e001c0368693001a112c0468042801f004400e80030016003c00d940f108e189c31085a480370074007800b05224a9a007c00f0d66005400e8019002200fc0c3800b00361924118809900c2018c019919f0542008c0a3816c806719242e282ed0df208c400c858301e5006e0078015000e00740018011007e002ca0788470c9e006c9628033233e00dc3b3844b041e188c2d24037866a070c0b6401b80220074327800b108e000c69d400f803a0044327800b001e20ec00e801900b6) (ReplayFast.packedGroup 4 0x1c1c180090002180c0018e9903ca193c1ea845900ee3fc2004c001000a3adc17793d11d69001e2b880b1000e089c01d80050ae205a40589302800f06ac2b840059d1a0006003800b0dce00143808001001215c4091840b033a3ecc37f8fa521ae1a4c32885af0b4a40d40f6815d1a1200343f180fc8013001400080070ae2000c0588b13004e015a000c00900160014380800f00023a1c091840b033a1bfc3498fb30ca216bc0f781fb0ff2096425e864104623aba000c009000e02c400580050e02048c205819d21ae3e9401580030dce12fc29391d7206a50442718e811c62057400680fd1ce204841009427074e0002007c059001100360ae906d1a12010482b40058016001400a815f000e003404480b10006004400786370c8a190400b8eb30342065c074400f800a0224055800b0dce003c81a90331d59003e002800f0016005437d869d0dce0b640b385011ebe38ea00bc00d000a022400586e7015600540af8349002206c400b83a905b2037c6a94015800e0014006808901620064001812300160ccc1a4834500221b9c36b86d3033a0074225844d00ee09ec0538015003602440e481df094e019417f80fd1cde055c0c2858b00e1006e003800b018e02840ab82d8802b2b4c578873515c9003600880050016006c34f86fb0da6)) (q (ReplayFast.packedGroup 3 0x32010c2910019007e328800c800b00145cd401d800a26ea001c00300023a6200dc0011c7d00660028256802f0004751401580023ad2001c00300190046091800d80020f2a004c02b04ee00d42b180b9217d001600083cb000a0022003c22b04e500160038005001a004400a80011d6a07942d38f331cfd00560008eb680230144006800f0b72000497381e4801f0004758400d800201440bf40078356000475a8007061e002e0008e7e800f4d5410a40058ae20004003800900a23ac4000800500120e648888eb6801300040018e98800b002429180050a5e000475884bf009e40b475a86e708160ae409587a48013) (q (ReplayFast.packedGroup 2 0x3c00385d1282a1c041138004801f0e4c004c27f0006000400480168003019c1dc800f000e000c1d08000800f000c003802f002a007c010800f08320f02003c017073200540ef80670912003c01280010616107c003801880230044009400180020792006c30f0019009e058800c804b07bc00640238356) (ReplayFast.packedGroup 1 0x1001a000c00080110046000c112801c8007009c000c0030002001c015800526ca0014799800a800b00040028003003610e400b40058012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31169 : (runProg 6 (evenMask 217) (s31169,get4 s31169 0) p31169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h16 h21 h24 h38 h46 h52 h70 h80 h85 h100 h108 h116 h128 h134
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u134 := posOk (f:=f) (i:=134) ((endpointIff z 5 (by decide)).mpr h134)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u24 (R u21 (R u6 Z1098 6) 21) 24)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u194 := (R u134 Z3372 134)
  have u195 := (R u134 Z3373 134)
  have u198 := (R u134 Z3375 134)
  have u199 := (R u134 Z3376 134)
  have u201 := (R u134 Z3378 134)
  have u203 := (R u134 Z3380 134)
  have u204 := (R u203 Z3613 203)
  have u162 := (R Z3641 u204 204)
  have u163 := (R Z3651 u204 204)
  have u165 := (R Z3670 u204 204)
  have u168 := (R Z3696 u204 204)
  have u174 := (R Z3749 u204 204)
  have u202 := (R u201 Z3756 201)
  have u175 := (R Z3757 u204 204)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3415 u197 197)
  have u141 := (R Z3441 u193 193)
  have u146 := (R Z3491 u197 197)
  have u149 := (R Z3517 u193 193)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3602 u200 200)
  have good : Claims4 f s31169 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3994 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1001 24),(R Z4887 u8 8),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1901 101),Z5591,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2805,Z7129,Z2805,Z2805⟩⟩,⟨⟨Z178,Z4272,Z178,Z178⟩,⟨Z1351,Z5077,Z1351,Z1351⟩,⟨(R u108 Z2157 108),(R Z5770 u100 100),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2948 57),(R (R Z7434 u16 16) u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z510,Z4538,Z510,Z510⟩,⟨Z1496,(R Z5214 u22 22),Z1496,Z1496⟩,⟨(R Z2408 u175 175),(R (R Z6233 u16 16) u80 80),(R Z2408 u175 175),(R Z2408 u175 175)⟩,⟨(R (R Z3208 u110 110) u128 128),Z7846,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z761,(R Z4747 u8 8),Z761,Z761⟩,⟨Z1603,(R Z5434 u22 22),Z1603,Z1603⟩,⟨(R Z2619 u52 52),Z6734,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4060,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1139,Z4940,Z1139,Z1139⟩,⟨(R u37 Z1973 37),Z5651,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2841,(R Z7171 u128 128),Z2841,Z2841⟩⟩,⟨⟨Z334,(R Z4336 u22 22),Z334,Z334⟩,⟨(R u91 Z1379 91),(R Z5100 u22 22),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2253 108),Z5812,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2980 121),(R (R Z7459 u16 16) u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z565,(R Z4588 u100 100),Z565,Z565⟩,⟨(R (R Z1525 u22 22) u158 158),Z5311,(R (R Z1525 u22 22) u158 158),(R (R Z1525 u22 22) u158 158)⟩,⟨Z2434,(R (R Z6315 u16 16) u80 80),Z2434,Z2434⟩,(R Z3262 u128 128)⟩,⟨⟨(R u65 Z859 65),(R (R Z4774 u8 8) u100 100),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5466 u22 22) u100 100),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2688 116),(R (R Z6783 u16 16) u80 80),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4128,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4980,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u168 168),(R Z5708 u100 100),(R (R (R Z2035 u8 8) u38 38) u168 168),(R (R (R Z2035 u8 8) u38 38) u168 168)⟩,⟨(R u24 Z2868 24),Z7238,(R u24 Z2868 24),(R u24 Z2868 24)⟩⟩,⟨⟨(R u1 Z417 1),Z4408,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1396 27),Z5133,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z5872,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7531,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R Z612 u80 80),Z4656,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1542,(R Z5330 u100 100),Z1542,Z1542⟩,⟨(R u121 Z2529 121),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3280⟩,⟨⟨Z920,(R (R Z4806 u8 8) u22 22),Z920,Z920⟩,⟨(R Z1787 u163 163),(R Z5492 u22 22),(R Z1787 u163 163),(R Z1787 u163 163)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6854,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4184,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5040,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2096 121),Z5735,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2930 121),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z484 u138 138),Z4480,(R Z484 u138 138),(R Z484 u138 138)⟩,⟨(R u91 Z1428 91),Z5165,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u46 Z2348 46),(R (R Z6109 u16 16) u80 80),(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨(R u121 Z3149 121),Z7766,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u46 Z678 46),Z4714,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R u27 Z1564 27),Z5402,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2577,Z6538,Z2577,Z2577⟩,Z3460⟩,⟨⟨(R u27 Z941 27),(R (R Z4849 u8 8) u100 100),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1879 37),Z5539,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2781,Z7060,Z2781,Z2781⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4006 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u116 Z1019 116),(R Z4899 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1932 101),Z5599,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2811,Z7137,Z2811,Z2811⟩⟩,⟨⟨(R Z190 u100 100),Z4288,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1355,Z5086,Z1355,Z1355⟩,⟨Z2170,(R Z5778 u100 100),Z2170,Z2170⟩,⟨(R u57 Z2952 57),(R (R Z7441 u16 16) u80 80),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4546,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1501,Z5235,Z1501,Z1501⟩,⟨Z2416,Z6237,Z2416,Z2416⟩,Z3219⟩,⟨⟨Z766,(R Z4751 u8 8),Z766,Z766⟩,⟨(R u24 Z1621 24),(R Z5442 u22 22),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u116 Z2627 116),Z6743,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4076,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z4957 u22 22),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u101 Z1987 101),Z5660,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2852,Z7179,Z2852,Z2852⟩⟩,⟨⟨Z348,(R Z4360 u22 22),Z348,Z348⟩,⟨(R u91 Z1383 91),Z5108,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2261 108),Z5834,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7466 u16 16) u80 80),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4604,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1529,(R Z5316 u22 22),Z1529,Z1529⟩,⟨Z2443,(R (R Z6319 u16 16) u80 80),Z2443,Z2443⟩,Z3268⟩,⟨⟨Z892,(R Z4788 u8 8),Z892,Z892⟩,⟨(R (R Z1734 u38 38) u162 162),(R (R Z5472 u22 22) u100 100),(R (R Z1734 u38 38) u162 162),(R (R Z1734 u38 38) u162 162)⟩,⟨(R u116 (R Z2696 u100 100) 116),(R (R Z6790 u16 16) u80 80),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,Z3716⟩⟩,⟨⟨⟨Z88,Z4136,Z88,Z88⟩,⟨(R u24 Z1206 24),Z4999,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2051,(R Z5713 u100 100),Z2051,Z2051⟩,⟨(R u24 Z2879 24),Z7249,(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨(R u65 Z443 65),Z4424,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1400 27),Z5139,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2290 37),(R (R Z5970 u16 16) u80 80),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3105,(R Z7545 u128 128),Z3105,Z3105⟩⟩,⟨⟨(R (R Z643 u5 5) u141 141),Z4672,(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,⟨Z1546,Z5366,Z1546,Z1546⟩,⟨Z2548,Z6364,Z2548,Z2548⟩,Z3284⟩,⟨⟨Z925,(R (R Z4812 u8 8) u22 22),Z925,Z925⟩,⟨(R Z1812 u100 100),(R Z5503 u22 22),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u101 Z2734 101),Z6861,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4212,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5053,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2109 121),Z5740,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2934 121),Z7357,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z491,Z4496,Z491,Z491⟩,⟨Z1447,Z5176,Z1447,Z1447⟩,⟨(R (R u46 (R Z2354 u38 38) 46) u174 174),Z6130,(R (R u46 (R Z2354 u38 38) 46) u174 174),(R (R u46 (R Z2354 u38 38) 46) u174 174)⟩,⟨(R u46 Z3166 46),Z7773,(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨(R u46 (R u6 Z691 6) 46),Z4724,(R u46 (R u6 Z691 6) 46),(R u46 (R u6 Z691 6) 46)⟩,⟨(R u27 Z1571 27),Z5415,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2581 116),Z6572,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3508⟩,⟨⟨(R u91 Z967 91),(R Z4857 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),(R Z5546 u100 100),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165)⟩,⟨Z2790,(R (R Z7071 u16 16) u80 80),Z2790,Z2790⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4024 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 Z1031 116),(R Z4903 u8 8),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u37 Z1959 37),(R Z5613 u100 100),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2827 u183 183),(R Z7144 u128 128),(R Z2827 u183 183),(R Z2827 u183 183)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4304,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1365 27),(R Z5090 u22 22),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2197 108),(R Z5784 u100 100),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2956 57),(R (R Z7445 u16 16) u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4560 u100 100),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1507,(R Z5273 u100 100),Z1507,Z1507⟩,⟨Z2424,(R (R Z6305 u16 16) u80 80),Z2424,Z2424⟩,Z3234⟩,⟨⟨(R Z772 u80 80),(R Z4757 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5452 u22 22),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u116 Z2674 116),Z6755,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3615⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4096,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u24 Z1154 24),(R Z4962 u22 22),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u101 Z1997 101),Z5684,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2856,(R (R Z7191 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨Z386,Z4376,Z386,Z386⟩,⟨(R u91 Z1388 91),Z5115,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 (R Z2270 u100 100) 108),Z5849,(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7482 u16 16) u80 80) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4620,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1534,(R Z5320 u22 22),Z1534,Z1534⟩,⟨(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R Z6332 u16 16) u80 80),(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R (R Z2485 u80 80) u110 110) u128 128)⟩,Z3272⟩,⟨⟨(R (R Z906 u22 22) u146 146),(R Z4796 u8 8),(R (R Z906 u22 22) u146 146),(R (R Z906 u22 22) u146 146)⟩,⟨(R Z1759 u100 100),(R Z5478 u22 22),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2700,Z6798,Z2700,Z2700⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4148,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u24 (R (R Z1222 u8 8) u22 22) 24) u152 152),Z5005,(R (R u24 (R (R Z1222 u8 8) u22 22) 24) u152 152),(R (R u24 (R (R Z1222 u8 8) u22 22) 24) u152 152)⟩,⟨(R Z2058 u100 100),Z5718,(R Z2058 u100 100),(R Z2058 u100 100)⟩,⟨(R u116 Z2897 116),(R (R Z7293 u16 16) u80 80),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z462,Z4444,Z462,Z462⟩,⟨(R u27 Z1404 27),Z5143,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2317 101),Z5992,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3118 57),Z7695,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z660,Z4688,Z660,Z660⟩,⟨Z1550,Z5372,Z1550,Z1550⟩,⟨(R Z2563 u52 52),Z6383,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3341⟩,⟨⟨Z929,(R Z4821 u8 8),Z929,Z929⟩,⟨Z1817,(R Z5507 u22 22),Z1817,Z1817⟩,⟨Z2753,Z6881,Z2753,Z2753⟩,Z3835⟩⟩,⟨⟨⟨Z161,Z4232,Z161,Z161⟩,⟨Z1329,Z5061,Z1329,Z1329⟩,⟨(R u46 Z2124 46),Z5747,(R u46 Z2124 46),(R u46 Z2124 46)⟩,⟨(R u121 Z2940 121),(R (R Z7400 u16 16) u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z498,Z4508,Z498,Z498⟩,⟨(R u21 Z1461 21),Z5189,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2385,(R Z6166 u128 128),Z2385,Z2385⟩,⟨(R u46 Z3175 46),(R Z7790 u128 128),(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z4733 u8 8),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R u91 Z1585 91),(R (R Z5421 u22 22) u100 100),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2586,Z6617,Z2586,Z2586⟩,Z3564⟩,⟨⟨(R u91 Z977 91),(R (R Z4866 u8 8) u100 100),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1892 101),(R Z5550 u100 100),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2795,(R (R Z7077 u16 16) u80 80),Z2795,Z2795⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4040 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R u21 (R Z1063 u5 5) 21) u22 22) u149 149),Z4914,(R (R (R u21 (R Z1063 u5 5) 21) u22 22) u149 149),(R (R (R u21 (R Z1063 u5 5) 21) u22 22) u149 149)⟩,⟨(R u37 Z1969 37),Z5637,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2834,Z7164,Z2834,Z2834⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u135 135),(R Z4320 u22 22),(R (R (R Z323 u5 5) u8 8) u135 135),(R (R (R Z323 u5 5) u8 8) u135 135)⟩,⟨(R u27 Z1372 27),(R Z5095 u22 22),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2205 108),(R Z5788 u100 100),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2976 121),(R (R (R Z7452 u16 16) u80 80) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4576 u100 100),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1516,Z5297,Z1516,Z1516⟩,⟨Z2430,(R (R Z6311 u16 16) u80 80),Z2430,Z2430⟩,Z3257⟩,⟨⟨Z830,(R Z4764 u8 8),Z830,Z830⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5461 u22 22),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2680 116),Z6774,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4112,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1164 21),Z4976,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2011,Z5703,Z2011,Z2011⟩,⟨Z2861,(R (R Z7197 u16 16) u80 80),Z2861,Z2861⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4392,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u91 Z1392 91),(R Z5128 u100 100),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 (R Z2274 u100 100) 108),Z5857,(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨Z3052,Z7513,Z3052,Z3052⟩⟩,⟨⟨Z605,Z4640,Z605,Z605⟩,⟨Z1538,(R Z5324 u22 22),Z1538,Z1538⟩,⟨(R u121 Z2516 121),(R (R Z6340 u16 16) u80 80),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3276⟩,⟨⟨Z913,(R (R Z4800 u8 8) u22 22),Z913,Z913⟩,⟨Z1765,(R Z5487 u22 22),Z1765,Z1765⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6846,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4168,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u152 152),Z5011,(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u152 152),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u152 152)⟩,⟨(R Z2062 u100 100),Z5725,(R Z2062 u100 100),(R Z2062 u100 100)⟩,⟨(R u57 Z2925 57),(R (R Z7299 u16 16) u80 80),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z472,Z4464,Z472,Z472⟩,⟨(R u91 Z1424 91),Z5147,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u46 Z2332 46),Z5998,(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨(R u121 Z3138 121),Z7739,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z669,Z4704,Z669,Z669⟩,⟨(R u27 Z1554 27),(R Z5381 u100 100),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2568 116),Z6494,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3433⟩,⟨⟨Z933,(R Z4829 u8 8),Z933,Z933⟩,⟨Z1831,(R Z5522 u100 100),Z1831,Z1831⟩,⟨(R (R (R Z2777 u22 22) u38 38) u182 182),Z7043,(R (R (R Z2777 u22 22) u38 38) u182 182),(R (R (R Z2777 u22 22) u38 38) u182 182)⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u132 132),(R Z4256 u22 22),(R (R Z166 u8 8) u132 132),(R (R Z166 u8 8) u132 132)⟩,⟨Z1345,Z5072,Z1345,Z1345⟩,⟨(R u46 Z2136 46),Z5751,(R u46 Z2136 46),(R u46 Z2136 46)⟩,⟨(R u121 Z2944 121),(R (R Z7406 u16 16) u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z506,Z4524,Z506,Z506⟩,⟨Z1483,(R Z5193 u22 22),Z1483,Z1483⟩,⟨Z2394,(R (R Z6174 u16 16) u80 80),Z2394,Z2394⟩,⟨Z3202,Z7810,Z3202,Z3202⟩⟩,⟨⟨(R Z745 u16 16),(R Z4738 u8 8),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u91 Z1592 91),(R Z5429 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2606,(R Z6626 u128 128),Z2606,Z2606⟩,Z3570⟩,⟨⟨Z985,(R Z4875 u8 8),Z985,Z985⟩,⟨(R u101 Z1896 101),Z5582,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2801,Z7085,Z2801,Z2801⟩,(R Z3987 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3995 u8 8),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z1006 24),(R Z4888 u8 8),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u101 Z1902 101),Z5595,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2806,Z7132,Z2806,Z2806⟩⟩,⟨⟨Z179,(R Z4276 u100 100),Z179,Z179⟩,⟨Z1352,(R Z5078 u100 100),Z1352,Z1352⟩,⟨(R u108 Z2158 108),(R Z5771 u100 100),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2949 57),(R (R Z7435 u16 16) u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z511,Z4540,Z511,Z511⟩,⟨(R Z1498 u85 85),(R Z5215 u22 22),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2411,(R (R Z6234 u16 16) u80 80),Z2411,Z2411⟩,⟨(R Z3209 u110 110),(R Z7852 u128 128),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z763,(R Z4748 u8 8),Z763,Z763⟩,⟨Z1606,(R Z5435 u22 22),Z1606,Z1606⟩,⟨(R u116 Z2621 116),Z6738,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4064 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1142 u70 70) u85 85) u88 88),(R Z4953 u22 22),(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨(R u37 Z1974 37),Z5652,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2843,(R Z7172 u128 128),Z2843,Z2843⟩⟩,⟨⟨Z335,(R Z4344 u22 22),Z335,Z335⟩,⟨(R u91 Z1380 91),(R Z5101 u22 22),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2255 108),Z5813,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2981 121),(R (R (R Z7460 u16 16) u80 80) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z567,Z4592,Z567,Z567⟩,⟨(R (R Z1526 u22 22) u158 158),(R Z5313 u22 22),(R (R Z1526 u22 22) u158 158),(R (R Z1526 u22 22) u158 158)⟩,⟨Z2435,(R (R Z6316 u16 16) u80 80),Z2435,Z2435⟩,Z3265⟩,⟨⟨(R u65 Z866 65),(R (R Z4784 u8 8) u22 22),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5467 u22 22) u100 100),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2691 116),(R (R Z6784 u16 16) u80 80),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4130 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4993,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u168 168),(R Z5710 u100 100),(R (R (R Z2037 u8 8) u38 38) u168 168),(R (R (R Z2037 u8 8) u38 38) u168 168)⟩,⟨(R u24 Z2869 24),Z7239,(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨(R u65 Z434 65),Z4412,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1397 27),Z5135,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u46 (R u37 Z2284 37) 46),Z5958,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7536,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z618,Z4660,Z618,Z618⟩,⟨Z1543,Z5340,Z1543,Z1543⟩,⟨Z2537,(R (R (R Z6347 u16 16) u80 80) u128 128),Z2537,Z2537⟩,Z3281⟩,⟨⟨Z921,(R (R Z4809 u8 8) u22 22),Z921,Z921⟩,⟨(R Z1788 u163 163),(R Z5493 u22 22),(R Z1788 u163 163),(R Z1788 u163 163)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6855 u128 128),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4188,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5041,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2100 121),Z5736,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2931 121),Z7312,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z485 u138 138),Z4484,(R Z485 u138 138),(R Z485 u138 138)⟩,⟨(R u91 Z1429 91),Z5171,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R u46 (R Z2350 u38 38) 46) u174 174),(R (R Z6110 u16 16) u80 80),(R (R u46 (R Z2350 u38 38) 46) u174 174),(R (R u46 (R Z2350 u38 38) 46) u174 174)⟩,⟨(R u121 Z3150 121),(R Z7767 u128 128),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u46 (R u6 Z680 6) 46),Z4716,(R u46 (R u6 Z680 6) 46),(R u46 (R u6 Z680 6) 46)⟩,⟨(R u27 Z1565 27),Z5412,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2578 116),Z6562,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3462⟩,⟨⟨(R u27 Z945 27),(R Z4852 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1880 37),Z5540,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2783,Z7063,Z2783,Z2783⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4008 u8 8),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 Z1025 116),(R Z4900 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1934 101),Z5604,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2813,Z7140,Z2813,Z2813⟩⟩,⟨⟨(R Z191 u100 100),Z4292,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1356,Z5087,Z1356,Z1356⟩,⟨(R Z2193 u44 44),(R Z5779 u100 100),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2953 57),(R (R Z7442 u16 16) u80 80),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4548,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1503,Z5255,Z1503,Z1503⟩,⟨Z2418,Z6250,Z2418,Z2418⟩,Z3220⟩,⟨⟨Z768,(R Z4752 u8 8),Z768,Z768⟩,⟨(R Z1629 u16 16),(R Z5443 u22 22),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u116 Z2630 116),Z6745,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3593⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4080,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1148,(R Z4958 u22 22),Z1148,Z1148⟩,⟨(R u101 Z1988 101),Z5662,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2853,Z7180,Z2853,Z2853⟩⟩,⟨⟨Z349,(R Z4364 u22 22),Z349,Z349⟩,⟨(R u91 Z1384 91),Z5111,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2262 108),Z5842,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7467 u16 16) u80 80) u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4608,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1530,(R (R Z5317 u22 22) u100 100),Z1530,Z1530⟩,⟨(R u46 Z2449 46),(R (R Z6320 u16 16) u80 80),(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3269⟩,⟨⟨Z898,(R (R Z4789 u8 8) u100 100),Z898,Z898⟩,⟨(R (R Z1735 u38 38) u162 162),(R Z5473 u22 22),(R (R Z1735 u38 38) u162 162),(R (R Z1735 u38 38) u162 162)⟩,⟨(R u116 (R Z2697 u100 100) 116),(R (R Z6791 u16 16) u80 80),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4140,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1208 24),Z5000,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2052,(R Z5714 u100 100),Z2052,Z2052⟩,⟨(R u116 Z2886 116),Z7267,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4428,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1401 27),Z5140,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2291 37),(R (R Z5971 u16 16) u80 80),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3106 57),(R Z7560 u128 128),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z645,Z4676,Z645,Z645⟩,⟨Z1547,Z5369,Z1547,Z1547⟩,⟨Z2558,Z6369,Z2558,Z2558⟩,Z3331⟩,⟨⟨Z926,(R Z4813 u8 8),Z926,Z926⟩,⟨(R Z1813 u100 100),(R Z5504 u22 22),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u101 Z2738 101),(R Z6862 u128 128),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3792⟩⟩,⟨⟨⟨Z141,Z4220,Z141,Z141⟩,⟨Z1307,Z5054,Z1307,Z1307⟩,⟨Z2112,Z5741,Z2112,Z2112⟩,⟨(R u121 Z2935 121),Z7365,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z492,Z4500,Z492,Z492⟩,⟨(R u21 Z1449 21),Z5177,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R (R u46 (R Z2355 u38 38) 46) u174 174),Z6134,(R (R u46 (R Z2355 u38 38) 46) u174 174),(R (R u46 (R Z2355 u38 38) 46) u174 174)⟩,⟨(R u46 Z3170 46),Z7774,(R u46 Z3170 46),(R u46 Z3170 46)⟩⟩,⟨⟨Z703,Z4728,Z703,Z703⟩,⟨(R u27 Z1572 27),Z5416,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2582 116),Z6581,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3512⟩,⟨⟨(R u91 Z970 91),(R Z4858 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1889 101),(R Z5547 u100 100),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2792,(R (R Z7072 u16 16) u80 80),Z2792,Z2792⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4028 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 Z1035 116),(R Z4906 u22 22),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 Z1960 37),(R Z5616 u100 100),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2828 u183 183),Z7147,(R Z2828 u183 183),(R Z2828 u183 183)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4308,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1367 27),(R Z5091 u22 22),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2198 108),(R Z5785 u100 100),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2973 121),(R (R Z7448 u16 16) u80 80),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4564 u100 100),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1510,(R Z5276 u100 100),Z1510,Z1510⟩,⟨Z2427,(R (R Z6306 u16 16) u80 80),Z2427,Z2427⟩,Z3237⟩,⟨⟨(R Z773 u80 80),(R (R Z4758 u8 8) u100 100),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z5454 u22 22) u100 100),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u116 Z2675 116),Z6759,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3616⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4100,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u24 Z1155 24),(R Z4963 u22 22),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u101 Z1998 101),Z5690,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2857,(R (R Z7192 u16 16) u80 80),Z2857,Z2857⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z4380,(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u91 Z1389 91),Z5116,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 (R Z2271 u100 100) 108),Z5850,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7486 u16 16) u80 80),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z593,Z4624,Z593,Z593⟩,⟨Z1535,(R Z5321 u22 22),Z1535,Z1535⟩,⟨Z2488,(R (R Z6337 u16 16) u80 80),Z2488,Z2488⟩,Z3273⟩,⟨⟨(R (R Z908 u22 22) u146 146),(R Z4797 u8 8),(R (R Z908 u22 22) u146 146),(R (R Z908 u22 22) u146 146)⟩,⟨(R Z1760 u100 100),(R Z5479 u22 22),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u37 Z2703 37),Z6839,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4156,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R u24 (R Z1223 u22 22) 24) u152 152),Z5008,(R (R u24 (R Z1223 u22 22) 24) u152 152),(R (R u24 (R Z1223 u22 22) 24) u152 152)⟩,⟨(R Z2059 u100 100),Z5721,(R Z2059 u100 100),(R Z2059 u100 100)⟩,⟨(R (R Z2909 u88 88) u128 128),(R (R Z7296 u16 16) u80 80),(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨Z463,Z4448,Z463,Z463⟩,⟨(R u91 Z1421 91),Z5144,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2320 101),Z5993,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3132 121),Z7733,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z665,Z4692,Z665,Z665⟩,⟨Z1551,(R Z5375 u100 100),Z1551,Z1551⟩,⟨(R Z2564 u52 52),Z6393,(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3343⟩,⟨⟨Z930,(R Z4822 u8 8),Z930,Z930⟩,⟨Z1819,(R Z5508 u22 22),Z1819,Z1819⟩,⟨Z2758,(R Z6882 u128 128),Z2758,Z2758⟩,Z3839⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u132 132),Z4244,(R (R Z162 u8 8) u132 132),(R (R Z162 u8 8) u132 132)⟩,⟨Z1330,Z5062,Z1330,Z1330⟩,⟨Z2126,Z5748,Z2126,Z2126⟩,⟨(R u121 Z2941 121),(R (R Z7401 u16 16) u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z499,Z4512,Z499,Z499⟩,⟨(R u21 Z1467 21),Z5190,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2388,(R Z6167 u128 128),Z2388,Z2388⟩,⟨(R u46 Z3178 46),Z7794,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u110 110),(R Z4735 u8 8),(R (R (R Z723 u70 70) u80 80) u110 110),(R (R (R Z723 u70 70) u80 80) u110 110)⟩,⟨(R u91 Z1586 91),(R Z5422 u22 22),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2587,Z6618,Z2587,Z2587⟩,Z3566⟩,⟨⟨(R u91 Z979 91),(R (R Z4867 u8 8) u100 100),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1893 101),Z5553,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2797,(R (R Z7079 u16 16) u80 80),Z2797,Z2797⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4044 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u149 149),Z4917,(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u149 149),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u149 149)⟩,⟨(R u37 Z1970 37),Z5647,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2837,Z7165,Z2837,Z2837⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u135 135),(R Z4324 u22 22),(R (R (R Z324 u5 5) u8 8) u135 135),(R (R (R Z324 u5 5) u8 8) u135 135)⟩,⟨(R u27 Z1374 27),(R Z5096 u22 22),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2222,Z5798,Z2222,Z2222⟩,⟨(R u121 Z2977 121),(R (R Z7453 u16 16) u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4580 u100 100),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1519,Z5308,Z1519,Z1519⟩,⟨Z2431,(R (R Z6312 u16 16) u80 80),Z2431,Z2431⟩,(R Z3258 u128 128)⟩,⟨⟨(R u1 Z833 1),(R Z4765 u8 8),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5462 u22 22),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2682 116),Z6776,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4116,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1193,Z4977,Z1193,Z1193⟩,⟨(R (R Z2032 u38 38) u168 168),Z5704,(R (R Z2032 u38 38) u168 168),(R (R Z2032 u38 38) u168 168)⟩,⟨Z2862,(R (R Z7199 u16 16) u80 80),Z2862,Z2862⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z4396,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R u91 Z1393 91),Z5130,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 (R Z2275 u100 100) 108),Z5869,(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7522,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u108 Z606 108),Z4644,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1539,(R Z5325 u22 22),Z1539,Z1539⟩,⟨(R u121 Z2519 121),(R (R Z6341 u16 16) u80 80),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3277⟩,⟨⟨Z914,(R (R Z4802 u8 8) u22 22),Z914,Z914⟩,⟨Z1773,(R Z5489 u22 22),Z1773,Z1773⟩,⟨(R u37 Z2712 37),Z6848,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4172,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5020 u100 100),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2063 u100 100),Z5730,(R Z2063 u100 100),(R Z2063 u100 100)⟩,⟨(R u57 Z2926 57),(R (R Z7302 u16 16) u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z475,Z4468,Z475,Z475⟩,⟨(R u91 Z1425 91),(R Z5153 u100 100),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u46 Z2341 46),Z5999,(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨(R u121 Z3142 121),(R Z7740 u128 128),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z670,Z4708,Z670,Z670⟩,⟨(R u27 Z1558 27),Z5399,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2570 116),Z6533,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3434⟩,⟨⟨Z934,(R Z4836 u8 8),Z934,Z934⟩,⟨(R (R Z1839 u44 44) u52 52),Z5529,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R (R (R Z2778 u22 22) u38 38) u182 182),Z7050,(R (R (R Z2778 u22 22) u38 38) u182 182),(R (R (R Z2778 u22 22) u38 38) u182 182)⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u132 132),Z4260,(R (R Z167 u8 8) u132 132),(R (R Z167 u8 8) u132 132)⟩,⟨Z1347,(R Z5073 u22 22),Z1347,Z1347⟩,⟨(R Z2141 u44 44),Z5752,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2945 121),(R (R Z7408 u16 16) u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z507,Z4528,Z507,Z507⟩,⟨Z1489,(R Z5198 u100 100),Z1489,Z1489⟩,⟨Z2401,Z6194,Z2401,Z2401⟩,⟨(R (R Z3205 u110 110) u128 128),(R Z7811 u128 128),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4740 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1596 91),(R Z5431 u22 22),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2615 u52 52),(R Z6708 u128 128),(R Z2615 u52 52),(R Z2615 u52 52)⟩,Z3572⟩,⟨⟨Z989,(R Z4883 u8 8),Z989,Z989⟩,⟨(R u101 Z1897 101),Z5585,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2802,Z7090,Z2802,Z2802⟩,(R Z3988 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3996 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1013 u52 52),(R Z4892 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1903 101),Z5596,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2807,Z7134,Z2807,Z2807⟩⟩,⟨⟨Z184,Z4280,Z184,Z184⟩,⟨Z1353,Z5081,Z1353,Z1353⟩,⟨(R u108 Z2159 108),(R Z5772 u100 100),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2950 57),(R (R Z7436 u16 16) u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z512,Z4542,Z512,Z512⟩,⟨(R Z1499 u85 85),(R Z5220 u22 22),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2414,(R (R Z6235 u16 16) u80 80),Z2414,Z2414⟩,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨Z764,(R Z4749 u8 8),Z764,Z764⟩,⟨(R u24 Z1608 24),(R Z5440 u22 22),(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨(R u116 Z2623 116),Z6739,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4068,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u88 88),(R Z4954 u22 22),(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨(R u101 Z1985 101),(R Z5653 u100 100),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2847,(R (R Z7173 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z343,(R Z4348 u22 22),Z343,Z343⟩,⟨(R u91 Z1381 91),Z5103,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2256 108),Z5816,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2982 121),(R (R Z7463 u16 16) u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z579,Z4596,Z579,Z579⟩,⟨Z1527,(R Z5314 u22 22),Z1527,Z1527⟩,⟨(R u46 Z2437 46),(R (R Z6317 u16 16) u80 80),(R u46 Z2437 46),(R u46 Z2437 46)⟩,Z3266⟩,⟨⟨(R Z878 u85 85),(R Z4785 u8 8),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1712,(R (R Z5469 u22 22) u100 100),Z1712,Z1712⟩,⟨(R u116 (R Z2694 u100 100) 116),(R (R Z6785 u16 16) u80 80),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4131 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4995,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2045,(R Z5711 u100 100),Z2045,Z2045⟩,⟨(R u24 Z2874 24),Z7246,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u65 Z437 65),Z4416,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1398 27),Z5136,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z5965,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R u108 Z3094 108),Z7543,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z621,Z4664,Z621,Z621⟩,⟨Z1544,(R Z5353 u100 100),Z1544,Z1544⟩,⟨Z2541,(R (R (R Z6348 u16 16) u80 80) u128 128),Z2541,Z2541⟩,Z3282⟩,⟨⟨Z922,(R (R Z4810 u8 8) u22 22),Z922,Z922⟩,⟨(R Z1789 u163 163),(R Z5498 u22 22),(R Z1789 u163 163),(R Z1789 u163 163)⟩,⟨(R u101 Z2729 101),Z6858,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4192,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5051,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2102 121),Z5737,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2932 121),Z7353,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z486,Z4488,Z486,Z486⟩,⟨(R u91 Z1430 91),Z5174,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R u46 (R Z2351 u38 38) 46) u174 174),(R (R Z6111 u16 16) u80 80),(R (R u46 (R Z2351 u38 38) 46) u174 174),(R (R u46 (R Z2351 u38 38) 46) u174 174)⟩,⟨Z3155,(R Z7768 u128 128),Z3155,Z3155⟩⟩,⟨⟨(R u46 Z681 46),Z4720,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u27 Z1566 27),Z5413,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2579 116),Z6564,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3463⟩,⟨⟨(R u27 Z954 27),(R Z4855 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1882 37),(R Z5544 u100 100),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2784,Z7066,Z2784,Z2784⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u129 129),(R (R Z4012 u8 8) u100 100),(R (R (R u1 Z18 1) u5 5) u129 129),(R (R (R u1 Z18 1) u5 5) u129 129)⟩,⟨Z1029,(R Z4901 u8 8),Z1029,Z1029⟩,⟨(R u101 Z1937 101),Z5605,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2815,Z7142,Z2815,Z2815⟩⟩,⟨⟨(R Z192 u100 100),Z4296,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1357,(R Z5088 u22 22),Z1357,Z1357⟩,⟨(R Z2194 u44 44),(R Z5782 u100 100),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2954 57),(R (R (R Z7443 u16 16) u80 80) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4552,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1504,Z5256,Z1504,Z1504⟩,⟨Z2420,(R (R Z6293 u16 16) u80 80),Z2420,Z2420⟩,Z3221⟩,⟨⟨Z770,(R (R Z4753 u8 8) u22 22),Z770,Z770⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5445 u22 22),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2639,Z6746,Z2639,Z2639⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4084 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 (R u21 Z1151 21) 24),(R Z4959 u22 22),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u101 Z1995 101),(R Z5668 u100 100),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2854,Z7185,Z2854,Z2854⟩⟩,⟨⟨Z350,(R Z4368 u22 22),Z350,Z350⟩,⟨(R u91 Z1385 91),Z5113,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2265 108),Z5847,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7480 u16 16) u80 80),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z589 u44 44),Z4612,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1531,(R Z5318 u22 22),Z1531,Z1531⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z6329 u16 16) u80 80),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3270⟩,⟨⟨(R (R Z904 u22 22) u146 146),(R Z4793 u8 8),(R (R Z904 u22 22) u146 146),(R (R Z904 u22 22) u146 146)⟩,⟨(R (R Z1737 u38 38) u162 162),(R Z5474 u22 22),(R (R Z1737 u38 38) u162 162),(R (R Z1737 u38 38) u162 162)⟩,⟨(R u116 (R Z2698 u100 100) 116),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4144,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1210 24),(R Z5002 u100 100),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2053,(R Z5715 u100 100),Z2053,Z2053⟩,⟨Z2888,Z7269,Z2888,Z2888⟩⟩,⟨⟨Z455,(R Z4432 u100 100),Z455,Z455⟩,⟨(R u27 Z1402 27),Z5141,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2313 101),(R (R Z5972 u16 16) u80 80),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3111 57),Z7564,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z647,Z4680,Z647,Z647⟩,⟨Z1548,Z5370,Z1548,Z1548⟩,⟨Z2560,Z6370,Z2560,Z2560⟩,Z3337⟩,⟨⟨Z927,(R Z4815 u8 8),Z927,Z927⟩,⟨(R Z1814 u100 100),(R Z5505 u22 22),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u101 Z2740 101),Z6875,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3830⟩⟩,⟨⟨⟨Z150,Z4224,Z150,Z150⟩,⟨Z1324,Z5055,Z1324,Z1324⟩,⟨Z2117,Z5742,Z2117,Z2117⟩,⟨(R u121 Z2938 121),Z7367,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z496,Z4502,Z496,Z496⟩,⟨(R u21 Z1455 21),Z5187,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2382,Z6138,Z2382,Z2382⟩,⟨(R u46 Z3172 46),(R Z7775 u128 128),(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨(R (R (R Z719 u70 70) u80 80) u110 110),Z4731,(R (R (R Z719 u70 70) u80 80) u110 110),(R (R (R Z719 u70 70) u80 80) u110 110)⟩,⟨(R u91 Z1580 91),Z5417,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2583 116),Z6590,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3515⟩,⟨⟨(R u91 Z971 91),(R (R Z4864 u8 8) u100 100),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1890 101),(R Z5548 u100 100),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2793,(R (R Z7073 u16 16) u80 80),Z2793,Z2793⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4035 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1036 u88 88),Z4909,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1961 37),Z5635,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2829 u183 183),Z7150,(R Z2829 u183 183),(R Z2829 u183 183)⟩⟩,⟨⟨Z300,Z4312,Z300,Z300⟩,⟨(R u27 Z1368 27),(R (R Z5092 u22 22) u100 100),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2201 108),(R Z5786 u100 100),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2974 121),(R (R Z7450 u16 16) u80 80),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4568 u100 100),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1512,Z5295,Z1512,Z1512⟩,⟨Z2428,(R (R Z6309 u16 16) u80 80),Z2428,Z2428⟩,Z3251⟩,⟨⟨(R Z774 u80 80),(R Z4759 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5457 u22 22),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u116 Z2677 116),Z6761,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3618⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4106,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u24 Z1157 24),(R Z4964 u22 22),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u101 Z1999 101),Z5699,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2858,(R (R Z7193 u16 16) u80 80),Z2858,Z2858⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4384 u100 100),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u91 Z1390 91),Z5125,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2272 108),Z5851,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7487 u16 16) u80 80) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u108 Z595 108),Z4628,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1536,(R Z5322 u22 22),Z1536,Z1536⟩,⟨(R u57 Z2490 57),(R (R Z6338 u16 16) u80 80),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3274⟩,⟨⟨(R (R Z909 u22 22) u146 146),(R Z4798 u8 8),(R (R Z909 u22 22) u146 146),(R (R Z909 u22 22) u146 146)⟩,⟨(R Z1761 u100 100),(R Z5480 u22 22),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u37 Z2706 37),Z6843,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4160,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u152 152),Z5009,(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u152 152),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u152 152)⟩,⟨(R Z2060 u100 100),Z5723,(R Z2060 u100 100),(R Z2060 u100 100)⟩,⟨(R u57 Z2916 57),(R (R Z7297 u16 16) u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z469,Z4456,Z469,Z469⟩,⟨(R u91 Z1422 91),Z5145,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2322 101),Z5994,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3136 121),Z7736,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z666,Z4696,Z666,Z666⟩,⟨Z1552,(R Z5378 u100 100),Z1552,Z1552⟩,⟨(R Z2565 u52 52),Z6394,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3349⟩,⟨⟨Z931,(R Z4823 u8 8),Z931,Z931⟩,⟨Z1822,(R Z5511 u100 100),Z1822,Z1822⟩,⟨Z2764,(R Z6883 u128 128),Z2764,Z2764⟩,Z3841⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u132 132),Z4248,(R (R Z163 u8 8) u132 132),(R (R Z163 u8 8) u132 132)⟩,⟨Z1331,Z5065,Z1331,Z1331⟩,⟨(R u46 Z2134 46),Z5749,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u121 Z2942 121),(R (R Z7402 u16 16) u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z501,(R Z4516 u100 100),Z501,Z501⟩,⟨Z1470,Z5191,Z1470,Z1470⟩,⟨Z2389,Z6169,Z2389,Z2389⟩,⟨Z3180,(R Z7795 u128 128),Z3180,Z3180⟩⟩,⟨⟨Z724,(R (R Z4736 u8 8) u22 22),Z724,Z724⟩,⟨(R u91 Z1590 91),(R Z5424 u22 22),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2592,Z6619,Z2592,Z2592⟩,Z3568⟩,⟨⟨(R u91 Z980 91),(R Z4869 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1894 101),Z5568,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2799,(R (R Z7080 u16 16) u80 80),Z2799,Z2799⟩,(R Z3976 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4048 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u149 149),Z4925,(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u149 149),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u149 149)⟩,⟨(R u37 Z1971 37),Z5649,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2839,(R Z7166 u128 128),Z2839,Z2839⟩⟩,⟨⟨Z331,(R Z4328 u22 22),Z331,Z331⟩,⟨(R u27 Z1377 27),(R Z5098 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2250 108),Z5800,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2978 121),(R (R Z7456 u16 16) u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4584 u100 100),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R Z1521 u22 22) u158 158),Z5309,(R (R Z1521 u22 22) u158 158),(R (R Z1521 u22 22) u158 158)⟩,⟨Z2432,(R (R Z6313 u16 16) u80 80),Z2432,Z2432⟩,(R Z3259 u128 128)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4766 u8 8),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5463 u22 22),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2684 116),(R (R Z6779 u16 16) u80 80),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4120,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1194,Z4978,Z1194,Z1194⟩,⟨(R (R (R Z2033 u8 8) u38 38) u168 168),Z5705,(R (R (R Z2033 u8 8) u38 38) u168 168),(R (R (R Z2033 u8 8) u38 38) u168 168)⟩,⟨(R u24 Z2863 24),(R (R Z7200 u16 16) u80 80),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z406,Z4400,Z406,Z406⟩,⟨Z1394,Z5131,Z1394,Z1394⟩,⟨Z2276,Z5870,Z2276,Z2276⟩,⟨(R Z3074 u52 52),Z7523,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u108 Z607 108),Z4648,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1540,(R Z5326 u22 22),Z1540,Z1540⟩,⟨(R u121 Z2523 121),(R (R Z6342 u16 16) u80 80),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3278⟩,⟨⟨Z916,(R (R (R Z4803 u8 8) u22 22) u100 100),Z916,Z916⟩,⟨Z1774,(R Z5490 u22 22),Z1774,Z1774⟩,⟨(R u37 Z2714 37),Z6851,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4176,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5038,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u57 Z2067 57),Z5732,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2928 57),(R (R Z7304 u16 16) u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z478,Z4472,Z478,Z478⟩,⟨(R u91 Z1426 91),(R Z5155 u100 100),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u46 Z2342 46),Z6022,(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨(R u121 Z3143 121),(R Z7747 u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z671,Z4710,Z671,Z671⟩,⟨(R u27 Z1559 27),Z5400,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2571 116),Z6534,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3436⟩,⟨⟨Z935,(R Z4837 u8 8),Z935,Z935⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5532 u100 100),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u182 182),Z7051,(R (R (R Z2779 u22 22) u38 38) u182 182),(R (R (R Z2779 u22 22) u38 38) u182 182)⟩,Z3861⟩⟩,⟨⟨⟨Z172,Z4264,Z172,Z172⟩,⟨Z1349,Z5074,Z1349,Z1349⟩,⟨(R u108 Z2145 108),(R Z5760 u100 100),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2946,(R (R Z7409 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z508,Z4532,Z508,Z508⟩,⟨(R Z1494 u85 85),(R Z5210 u22 22),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2403 u175 175),Z6202,(R Z2403 u175 175),(R Z2403 u175 175)⟩,⟨(R Z3206 u128 128),Z7815,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4742 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u91 Z1597 91),(R Z5432 u22 22),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2616 u52 52),(R Z6710 u128 128),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3574⟩,⟨⟨(R u24 Z995 24),(R Z4884 u8 8),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u101 Z1898 101),(R Z5588 u100 100),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2803,Z7092,Z2803,Z2803⟩,(R (R Z3991 u8 8) u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4000 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1018,(R Z4898 u8 8),Z1018,Z1018⟩,⟨(R u101 Z1904 101),(R Z5598 u100 100),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2808,Z7135,Z2808,Z2808⟩⟩,⟨⟨(R Z189 u100 100),Z4284,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1354,Z5084,Z1354,Z1354⟩,⟨(R Z2168 u110 110),(R Z5773 u100 100),(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u57 Z2951 57),(R (R Z7439 u16 16) u80 80),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4544,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1500,(R Z5221 u22 22),Z1500,Z1500⟩,⟨Z2415,(R (R Z6236 u16 16) u80 80),Z2415,Z2415⟩,Z3211⟩,⟨⟨Z765,(R Z4750 u8 8),Z765,Z765⟩,⟨(R u24 Z1615 24),(R Z5441 u22 22),(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨(R u116 Z2626 116),Z6740,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4072,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u88 88),(R Z4955 u22 22),(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R u101 Z1986 101),Z5659,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2850,Z7178,Z2850,Z2850⟩⟩,⟨⟨Z347,(R Z4356 u22 22),Z347,Z347⟩,⟨(R u91 Z1382 91),Z5104,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2259 108),Z5829,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z2998,(R (R Z7465 u16 16) u80 80),Z2998,Z2998⟩⟩,⟨⟨(R Z586 u16 16),Z4600,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1528,(R Z5315 u22 22),Z1528,Z1528⟩,⟨(R u46 Z2438 46),(R (R Z6318 u16 16) u80 80),(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3267⟩,⟨⟨Z883,(R Z4786 u8 8),Z883,Z883⟩,⟨Z1726,(R (R Z5471 u22 22) u100 100),Z1726,Z1726⟩,⟨(R u116 Z2695 116),(R (R Z6788 u16 16) u80 80),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3713⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z4132 u22 22),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R Z1199 u88 88),Z4996,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2047,(R Z5712 u100 100),Z2047,Z2047⟩,⟨(R u24 Z2875 24),Z7248,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z441 65),Z4420,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1399 27),(R Z5138 u100 100),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2287 37),(R (R Z5969 u16 16) u80 80),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7544,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R (R Z640 u5 5) u141 141),Z4668,(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,⟨Z1545,(R Z5363 u100 100),Z1545,Z1545⟩,⟨Z2547,Z6362,Z2547,Z2547⟩,Z3283⟩,⟨⟨Z924,(R (R Z4811 u8 8) u22 22),Z924,Z924⟩,⟨(R Z1791 u163 163),(R Z5501 u22 22),(R Z1791 u163 163),(R Z1791 u163 163)⟩,⟨(R u101 Z2732 101),Z6860,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4200,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5052,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2106 121),Z5739,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2933 121),Z7354,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z488,Z4492,Z488,Z488⟩,⟨Z1446,Z5175,Z1446,Z1446⟩,⟨(R (R u46 (R Z2353 u38 38) 46) u174 174),(R (R Z6112 u16 16) u80 80),(R (R u46 (R Z2353 u38 38) 46) u174 174),(R (R u46 (R Z2353 u38 38) 46) u174 174)⟩,⟨Z3158,Z7771,Z3158,Z3158⟩⟩,⟨⟨(R u46 (R u6 Z689 6) 46),Z4722,(R u46 (R u6 Z689 6) 46),(R u46 (R u6 Z689 6) 46)⟩,⟨(R u27 Z1570 27),Z5414,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2580 116),Z6570,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3465⟩,⟨⟨(R u91 Z964 91),(R Z4856 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1885 37),(R Z5545 u100 100),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2788,(R (R Z7068 u16 16) u80 80),Z2788,Z2788⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4016 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 Z1030 116),(R Z4902 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1958,Z5607,Z1958,Z1958⟩,⟨Z2824,Z7143,Z2824,Z2824⟩⟩,⟨⟨(R Z193 u100 100),Z4300,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1358,(R Z5089 u22 22),Z1358,Z1358⟩,⟨(R Z2195 u44 44),(R Z5783 u100 100),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2955 57),(R (R Z7444 u16 16) u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4556 u100 100),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1506,(R Z5258 u100 100),Z1506,Z1506⟩,⟨Z2421,(R (R Z6294 u16 16) u80 80),Z2421,Z2421⟩,Z3233⟩,⟨⟨(R Z771 u80 80),(R Z4756 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5451 u22 22),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2646,(R (R Z6749 u16 16) u80 80),Z2646,Z2646⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4088,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 (R u21 Z1152 21) 24),(R Z4960 u22 22),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u101 Z1996 101),(R Z5671 u100 100),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2855,(R (R Z7188 u16 16) u80 80),Z2855,Z2855⟩⟩,⟨⟨Z352,Z4372,Z352,Z352⟩,⟨(R u91 Z1387 91),Z5114,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2268 108),Z5848,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7481 u16 16) u80 80),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4616,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1533,(R Z5319 u22 22),Z1533,Z1533⟩,⟨(R u108 Z2466 108),(R (R Z6330 u16 16) u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3271⟩,⟨⟨(R (R Z905 u22 22) u146 146),(R Z4795 u8 8),(R (R Z905 u22 22) u146 146),(R (R Z905 u22 22) u146 146)⟩,⟨Z1755,(R Z5475 u22 22),Z1755,Z1755⟩,⟨(R u116 (R Z2699 u100 100) 116),Z6797,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4147,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1219 24),Z5003,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2057,(R Z5716 u100 100),Z2057,Z2057⟩,⟨(R u116 Z2891 116),Z7270,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z459,Z4436,Z459,Z459⟩,⟨(R u27 Z1403 27),Z5142,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2316 101),Z5990,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3112 57),Z7688,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z656,Z4684,Z656,Z656⟩,⟨Z1549,Z5371,Z1549,Z1549⟩,⟨(R Z2562 u52 52),Z6371,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3339⟩,⟨⟨Z928,(R Z4820 u8 8),Z928,Z928⟩,⟨(R Z1815 u100 100),(R Z5506 u22 22),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2748 u85 85),(R Z6877 u128 128),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3833⟩⟩,⟨⟨⟨Z151,Z4228,Z151,Z151⟩,⟨Z1328,Z5056,Z1328,Z1328⟩,⟨(R u46 Z2122 46),Z5745,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u121 Z2939 121),Z7372,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z497,Z4504,Z497,Z497⟩,⟨(R u21 Z1456 21),Z5188,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2383,Z6150,Z2383,Z2383⟩,⟨(R u46 Z3174 46),Z7788,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u110 110),Z4732,(R (R (R Z721 u70 70) u80 80) u110 110),(R (R (R Z721 u70 70) u80 80) u110 110)⟩,⟨(R u91 Z1584 91),(R Z5420 u22 22),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2584,(R Z6598 u128 128),Z2584,Z2584⟩,Z3563⟩,⟨⟨(R u91 Z973 91),(R (R Z4865 u8 8) u100 100),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1891 101),(R Z5549 u100 100),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2794,(R (R Z7074 u16 16) u80 80),Z2794,Z2794⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4036 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1057 21),Z4910,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u37 Z1962 37),Z5636,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2830 u183 183),(R Z7151 u128 128),(R Z2830 u183 183),(R Z2830 u183 183)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u135 135),(R Z4316 u22 22),(R (R (R Z322 u5 5) u8 8) u135 135),(R (R (R Z322 u5 5) u8 8) u135 135)⟩,⟨(R u27 Z1369 27),(R Z5093 u22 22),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2203 108),(R Z5787 u100 100),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2975 121),(R (R Z7451 u16 16) u80 80),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4572 u100 100),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1513,Z5296,Z1513,Z1513⟩,⟨Z2429,(R (R Z6310 u16 16) u80 80),Z2429,Z2429⟩,Z3252⟩,⟨⟨(R Z775 u80 80),(R Z4761 u8 8),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5460 u22 22),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u116 Z2678 116),(R (R Z6764 u16 16) u80 80),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4108,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1158 24),(R Z4965 u22 22),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u101 Z2000 101),Z5702,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2859,(R (R Z7194 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z4388,(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u91 Z1391 91),Z5127,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 (R Z2273 u100 100) 108),Z5852,(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7488 u16 16) u80 80) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4636,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1537,(R Z5323 u22 22),Z1537,Z1537⟩,⟨(R u57 Z2497 57),(R (R Z6339 u16 16) u80 80),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3275⟩,⟨⟨Z910,(R (R Z4799 u8 8) u22 22),Z910,Z910⟩,⟨(R Z1762 u100 100),(R Z5481 u22 22),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u37 Z2708 37),Z6845,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3763⟩⟩,⟨⟨⟨Z113,Z4164,Z113,Z113⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u152 152),Z5010,(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u152 152),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u152 152)⟩,⟨Z2061,Z5724,Z2061,Z2061⟩,⟨(R u57 Z2917 57),(R (R Z7298 u16 16) u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z471,Z4460,Z471,Z471⟩,⟨(R u91 Z1423 91),Z5146,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2325 u110 110),Z5997,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R u121 Z3137 121),Z7738,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z668,Z4700,Z668,Z668⟩,⟨Z1553,(R Z5380 u100 100),Z1553,Z1553⟩,⟨(R Z2567 u52 52),(R Z6397 u128 128),(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3432⟩,⟨⟨Z932,(R Z4827 u8 8),Z932,Z932⟩,⟨Z1825,Z5512,Z1825,Z1825⟩,⟨(R (R (R Z2776 u22 22) u38 38) u182 182),(R (R Z7038 u16 16) u80 80),(R (R (R Z2776 u22 22) u38 38) u182 182),(R (R (R Z2776 u22 22) u38 38) u182 182)⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u132 132),Z4252,(R (R Z164 u8 8) u132 132),(R (R Z164 u8 8) u132 132)⟩,⟨Z1344,Z5066,Z1344,Z1344⟩,⟨(R u46 Z2135 46),Z5750,(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R u121 Z2943 121),(R (R Z7403 u16 16) u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z504,Z4520,Z504,Z504⟩,⟨Z1476,Z5192,Z1476,Z1476⟩,⟨Z2392,(R (R Z6173 u16 16) u80 80),Z2392,Z2392⟩,⟨Z3193,Z7809,Z3193,Z3193⟩⟩,⟨⟨Z739,(R Z4737 u8 8),Z739,Z739⟩,⟨(R u91 Z1591 91),(R Z5427 u22 22),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2594,Z6622,Z2594,Z2594⟩,Z3569⟩,⟨⟨(R u91 Z982 91),(R Z4874 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1895 101),Z5569,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2800,(R (R (R Z7081 u16 16) u80 80) u128 128),Z2800,Z2800⟩,(R Z3980 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4052,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u149 149),(R Z4937 u22 22),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u149 149),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u149 149)⟩,⟨(R u37 Z1972 37),Z5650,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2840,Z7170,Z2840,Z2840⟩⟩,⟨⟨Z332,(R (R Z4332 u22 22) u100 100),Z332,Z332⟩,⟨(R u91 Z1378 91),(R Z5099 u22 22),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2252 108),Z5801,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2979 121),(R (R Z7458 u16 16) u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z560,(R Z4586 u100 100),Z560,Z560⟩,⟨(R (R Z1524 u22 22) u158 158),Z5310,(R (R Z1524 u22 22) u158 158),(R (R Z1524 u22 22) u158 158)⟩,⟨Z2433,(R (R Z6314 u16 16) u80 80),Z2433,Z2433⟩,(R Z3260 u128 128)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4767 u8 8),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5465 u22 22) u100 100),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2686 116),(R (R Z6782 u16 16) u80 80),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4124,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4979,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u168 168),Z5706,(R (R (R Z2034 u8 8) u38 38) u168 168),(R (R (R Z2034 u8 8) u38 38) u168 168)⟩,⟨Z2867,(R (R (R Z7201 u16 16) u80 80) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u1 Z411 1),Z4404,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1395 27),Z5132,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z5871,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7529,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u108 Z611 108),Z4652,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1541,Z5329,Z1541,Z1541⟩,⟨(R u121 Z2525 121),(R (R (R Z6345 u16 16) u80 80) u128 128),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3279⟩,⟨⟨Z918,(R (R Z4804 u8 8) u22 22),Z918,Z918⟩,⟨(R Z1786 u163 163),(R Z5491 u22 22),(R Z1786 u163 163),(R Z1786 u163 163)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6853,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4180,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5039,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2093 121),Z5734,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2929 57),(R (R Z7305 u16 16) u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z481 u138 138),(R Z4476 u100 100),(R Z481 u138 138),(R Z481 u138 138)⟩,⟨(R u91 Z1427 91),(R Z5156 u100 100),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u46 Z2345 46),(R Z6026 u128 128),(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨(R u121 Z3144 121),Z7761,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u6 Z676 6),Z4712,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R u27 Z1560 27),Z5401,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2573,Z6535,Z2573,Z2573⟩,Z3437⟩,⟨⟨Z936,(R Z4838 u8 8),Z936,Z936⟩,⟨(R (R Z1844 u44 44) u52 52),Z5535,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2780,(R (R Z7053 u16 16) u80 80),Z2780,Z2780⟩,Z3862⟩⟩,⟨⟨⟨Z173,Z4268,Z173,Z173⟩,⟨Z1350,Z5076,Z1350,Z1350⟩,⟨(R u108 Z2147 108),(R Z5767 u100 100),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2947 57),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z509,Z4536,Z509,Z509⟩,⟨(R Z1495 u85 85),(R Z5213 u22 22),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2404 u175 175),(R Z6229 u128 128),(R Z2404 u175 175),(R Z2404 u175 175)⟩,⟨(R (R Z3207 u110 110) u128 128),(R Z7817 u128 128),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4744 u8 8),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u91 Z1598 91),(R (R Z5433 u22 22) u100 100),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2618 u52 52),(R (R Z6733 u16 16) u80 80),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3575⟩,⟨⟨(R u24 Z1000 24),(R Z4886 u8 8),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u101 Z1899 101),Z5590,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2804,Z7118,Z2804,Z2804⟩,(R (R Z3992 u8 8) u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31169 ok31169)
