import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s23732 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783709907710230552) (lf 57349) (lf 57349)) (node (lf 11342749833) (lf 135799619190804) (lf 11342749833) (lf 11342749833)) (node (lf 16443416773) (lf 891816088902877244) (lf 16443416773) (lf 16443416773)) (lf 2072701)) (node (node (lf 84122371432581) (lf 7084333434206809341976) (lf 84122371432581) (lf 84122371432581)) (node (lf 1564857) (lf 999913472794427443) (lf 1564857) (lf 1564857)) (lf 140202699612375) (lf 3359063)) (node (node (lf 2080579607) (lf 837764099965665320) (lf 2080579607) (lf 2080579607)) (node (lf 103915996946589) (lf 891787501600555016) (lf 103915996946589) (lf 103915996946589)) (lf 15503777959) (lf 11544002627)) (node (node (lf 999903581552459918) (lf 9298167925027583557696) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 3763487111394867298310) (lf 891794098670321684) (lf 3763487111394867298310) (lf 3763487111394867298310)) (lf 2056437) (lf 1144021519413788718))) (node (node (node (lf 1597575) (lf 139648446890110) (lf 1597575) (lf 1597575)) (node (lf 385039) (lf 1062947929356861476) (lf 385039) (lf 385039)) (node (lf 16711868629) (lf 8191291225207982391364) (lf 16711868629) (lf 16711868629)) (lf 115457138711704186634747966)) (node (node (lf 96217938927759) (lf 1144001177240715294) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825639449) (lf 1071986465699643500) (lf 3825639449) (lf 3825639449)) (lf 8657838161) (lf 3359091)) (node (node (lf 3825410057) (lf 9150593959243499175976) (lf 3825410057) (lf 3825410057)) (node (lf 8523341871) (lf 8707556835206096961550) (lf 8523341871) (lf 8523341871)) (lf 893035) (lf 878294296917508126)) (node (node (lf 1017911383462019235) (lf 9298276029010826690656) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 58280156708930) (lf 8707745992987516633114) (lf 58280156708930) (lf 58280156708930)) (lf 8389566565) (lf 1144021520219095098))) (node (node (node (lf 4630814725) (lf 810743600102408238) (lf 4630814725) (lf 4630814725)) (node (lf 376872) (lf 1071960072789655603) (lf 376872) (lf 376872)) (node (lf 778331) (lf 999907977518104646) (lf 778331) (lf 778331)) (lf 70926889590849)) (node (node (lf 1812111379) (lf 837765198671986734) (lf 1812111379) (lf 1812111379)) (node (lf 16711622809) (lf 8191020976244990836744) (lf 16711622809) (lf 16711622809)) (lf 59930162520133) (lf 3383707)) (node (node (lf 102815008792731) (lf 123156845822024) (lf 102815008792731) (lf 102815008792731)) (node (lf 532537) (lf 882783600880680974) (lf 532537) (lf 532537)) (lf 15906726117) (lf 878307491728326696)) (node (node (lf 6641602578041397330052) (lf 1112511162878771208) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436465167) (lf 7674692301558441803812) (lf 5436465167) (lf 5436465167)) (lf 9298276040562678857908) (lf 138551552344136))) (node (node (node (lf 10134560903) (lf 1135030261064368224) (lf 10134560903) (lf 10134560903)) (node (lf 93091568007182266614972436) (lf 107764153057348) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 8322285658) (lf 3408169)) (node (node (lf 378330957410877444) (lf 123155772080200) (lf 378330957410877444) (lf 378330957410877444)) (node (lf 35188466204724) (lf 7305757404690416893960) (lf 35188466204724) (lf 35188466204724)) (lf 15906676933) (lf 138551552508028)) (node (node (lf 6375596059) (lf 1008901980485648430) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 8781343814799604269076) (lf 1613893) (lf 1613893)) (lf 17114718439) (lf 123158389948512)) (node (node (lf 15503515811) (lf 891811142040076302) (lf 15503515811) (lf 15503515811)) (node (lf 123159329734800) (lf 8707800041680603316260) (lf 123159329734800) (lf 123159329734800)) (lf 8523849851) (lf 1117015865977405536)))) (node (node (node (node (lf 548871) (lf 86871888756766) (lf 548871) (lf 548871)) (node (lf 7113916450) (lf 936833390257528858) (lf 7113916450) (lf 7113916450)) (node (lf 1761367) (lf 936852085176664124) (lf 1761367) (lf 1761367)) (lf 8658067517)) (node (node (lf 756683911430455428) (lf 6862999526919656341528) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1564851) (lf 1062963873282097232) (lf 1564851) (lf 1564851)) (lf 1144037465621479638) (lf 3539287)) (node (node (lf 10268893319) (lf 1026915284315570216) (lf 10268893319) (lf 10268893319)) (node (lf 9298023808194401697964) (lf 936823497874341896) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 16711999717) (lf 107214867234874)) (node (node (lf 6510092319) (lf 9298276011418640646208) (lf 6510092319) (lf 6510092319)) (node (lf 117661100425350) (lf 936830094944108564) (lf 117661100425350) (lf 117661100425350)) (lf 2056439) (lf 963877534721294388))) (node (node (node (lf 1597603) (lf 783718703803252776) (lf 1597603) (lf 1597603)) (node (lf 7449468943) (lf 90168544387108) (lf 7449468943) (lf 7449468943)) (node (lf 16711868569) (lf 8707863109667572662340) (lf 16711868569) (lf 16711868569)) (lf 140203773386943)) (node (node (lf 783705509597364358) (lf 1008898685977493544) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8120705081) (lf 129750962987116) (lf 8120705081) (lf 8120705081)) (lf 15101321425) (lf 3539315)) (node (node (lf 10268893321) (lf 9372062974519473537064) (lf 10268893321) (lf 10268893321)) (node (lf 17114341567) (lf 8707601871202370748430) (lf 17114341567) (lf 17114341567)) (lf 876643) (lf 878307491057238046)) (node (node (lf 55528894308389) (lf 806222407751811080) (lf 55528894308389) (lf 55528894308389)) (node (lf 1679499) (lf 8781541976481743814682) (lf 1679499) (lf 1679499)) (lf 7852564533) (lf 1008913531800387648))) (node (node (node (lf 11074183301) (lf 1035923581471342638) (lf 11074183301) (lf 11074183301)) (node (lf 483379) (lf 135802303545404) (lf 483379) (lf 483379)) (node (lf 6376087635) (lf 8707863116264642429008) (lf 6376087635) (lf 6376087635)) (lf 3547567)) (node (node (lf 82814444134824463330082835) (lf 102265050955834) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8254873627) (lf 7231817306008113594376) (lf 8254873627) (lf 8254873627)) (lf 59930162274341) (lf 11543904323)) (node (node (lf 8043618172539944263818) (lf 1008923975818674262) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115624304824) (lf 891790800135438350) (lf 106115624304824) (lf 106115624304824)) (lf 16980484269) (lf 1008913530189774888)) (node (node (lf 8412526040113556504708) (lf 1071955126732570632) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449862223) (lf 7305793448880598712356) (lf 7449862223) (lf 7449862223)) (lf 974935) (lf 1026937276360065108))) (node (node (node (lf 11208351879) (lf 1144052853481914492) (lf 11208351879) (lf 11208351879)) (node (lf 103915996881045) (lf 936857586157355078) (lf 103915996881045) (lf 103915996881045)) (lf 69825498701911) (lf 3391797)) (node (node (lf 99516339658901) (lf 1117015863360159840) (lf 99516339658901) (lf 99516339658901)) (node (lf 106115557187757) (lf 8781496930589865377800) (lf 106115557187757) (lf 106115557187757)) (lf 15369543845) (lf 878300893584719896)) (node (node (lf 52228882915343) (lf 1008905279020531764) (lf 52228882915343) (lf 52228882915343)) (node (lf 450406146856468484) (lf 738671711339446292) (lf 450406146856468484) (lf 450406146856468484)) (lf 1144045712696983726) (lf 139651064365182)) (node (node (lf 8486285992611741450374) (lf 1071934784022142990) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698586323) (lf 999889285820432420) (lf 14698586323) (lf 14698586323)) (lf 8523833403) (lf 1117018065000661092)))) (node (node (node (node (lf 1106053) (lf 98966516662324) (lf 1106053) (lf 1106053)) (node (lf 12617883812) (lf 135800021843994) (lf 12617883812) (lf 12617883812)) (node (lf 14967038163) (lf 8781713131959281877052) (lf 14967038163) (lf 14967038163)) (lf 139105067180221)) (node (node (lf 1171595) (lf 9150593950447406153752) (lf 1171595) (lf 1171595)) (node (lf 1564823) (lf 1071971072536854608) (lf 1564823) (lf 1564823)) (lf 1144036915530088606) (lf 3457381)) (node (node (lf 10671546503) (lf 1144008874627416104) (lf 10671546503) (lf 10671546503)) (node (lf 1564735) (lf 8781713103371979554824) (lf 1564735) (lf 1564735)) (lf 2040037) (lf 116561320050772)) (node (node (lf 6442975262) (lf 1117015860944044104) (lf 6442975262) (lf 6442975262)) (node (lf 40136939708425) (lf 8781713109969049321492) (lf 40136939708425) (lf 40136939708425)) (lf 2056371) (lf 1144021519816441908))) (node (node (node (lf 1409359877) (lf 105564660170816) (lf 1409359877) (lf 1409359877)) (node (lf 131404458745999) (lf 936852084572684348) (lf 131404458745999) (lf 131404458745999)) (node (lf 16711950489) (lf 1062957272789778500) (lf 16711950489) (lf 16711950489)) (lf 1148553160883421374)) (node (node (lf 9731948680) (lf 105564660269120) (lf 9731948680) (lf 9731948680)) (node (lf 12953526453) (lf 7305550239107557474312) (lf 12953526453) (lf 12953526453)) (lf 7181475939) (lf 3473785)) (node (node (lf 12416393353) (lf 1135002775152721966) (lf 12416393353) (lf 12416393353)) (node (lf 12819226783) (lf 8191201123528620867598) (lf 12819226783) (lf 12819226783)) (lf 16846282987) (lf 1035935127282958366)) (node (node (lf 450388552522678276) (lf 891787497708085256) (lf 450388552522678276) (lf 450388552522678276)) (node (lf 1053962173263921290) (lf 8781587012478017601562) (lf 1053962173263921290) (lf 1053962173263921290)) (lf 16712114389) (lf 1135014321366990912))) (node (node (node (lf 1006706695) (lf 1116998270368809024) (lf 1006706695) (lf 1006706695)) (node (lf 1532083) (lf 999906881429028932) (lf 1532083) (lf 1532083)) (node (lf 14967070875) (lf 1062963869859545168) (lf 14967070875) (lf 14967070875)) (lf 3522823)) (node (node (lf 10403111059) (lf 1035930179346415674) (lf 10403111059) (lf 10403111059)) (node (lf 855787295844221082) (lf 8707556831907562078216) (lf 855787295844221082) (lf 855787295844221082)) (lf 13134604253569890156580) (lf 107215269789760)) (node (node (lf 103364630364308) (lf 1144037462198173792) (lf 103364630364308) (lf 103364630364308)) (node (lf 1597507) (lf 8707863079980758712334) (lf 1597507) (lf 1597507)) (lf 69826438324271) (lf 1135014319756378152)) (node (node (lf 3154452519) (lf 74775381598216) (lf 3154452519) (lf 3154452519)) (node (lf 53331750412361) (lf 8781532974780047196196) (lf 53331750412361) (lf 53331750412361)) (lf 2023639) (lf 1144030866671910996))) (node (node (node (lf 1122313) (lf 1008892088639291416) (lf 1122313) (lf 1122313)) (node (lf 9002839869819446395028) (lf 999907980940656710) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 4649011904371877396558) (lf 3408183)) (node (node (lf 99516339626117) (lf 1144050655263965304) (lf 99516339626117) (lf 99516339626117)) (node (lf 103916399599773) (lf 8191237149027105013768) (lf 103916399599773) (lf 103916399599773)) (lf 9003074083391570215076) (lf 954870333587488792)) (node (node (lf 105014032031887) (lf 1008911876090298432) (lf 105014032031887) (lf 105014032031887)) (node (lf 1026932878448541828) (lf 846758102396534804) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1941713) (lf 107214061240366)) (node (node (lf 2751766537) (lf 882803943187972116) (lf 2751766537) (lf 2751766537)) (node (lf 1744981) (lf 7674728343549600366652) (lf 1744981) (lf 1744981)) (lf 16980599003) (lf 1135033563021803622)))) (node (node (node (node (lf 1597573) (lf 117658214334550) (lf 1597573) (lf 1597573)) (node (lf 129754989961380) (lf 936838887815667748) (lf 129754989961380) (lf 129754989961380)) (node (lf 14430036119) (lf 8191246189211708604484) (lf 14430036119) (lf 14430036119)) (lf 139104597409980)) (node (node (lf 42882966872070) (lf 94568604467230) (lf 42882966872070) (lf 42882966872070)) (node (lf 9076653869361316282518) (lf 135803645722704) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 794719) (lf 3408231)) (node (node (lf 1253401) (lf 8265006128515753967656) (lf 1253401) (lf 1253401)) (node (lf 4228341807) (lf 8707529813608332689422) (lf 4228341807) (lf 4228341807)) (lf 136354878750888) (lf 126456924700774)) (node (node (lf 303139) (lf 9298167936022699835476) (lf 303139) (lf 303139)) (node (lf 1477224663142137864) (lf 738675009874329626) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 8389599349) (lf 1008913531397734458))) (node (node (node (lf 303109) (lf 126455381098598) (lf 303109) (lf 303109)) (node (lf 1071961176664227982) (lf 1062952873400696883) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 136353804877976) (lf 8781587036667273412678) (lf 136353804877976) (lf 136353804877976)) (lf 70927023808609)) (node (node (lf 114358941237384) (lf 125355869569124) (lf 114358941237384) (lf 114358941237384)) (node (lf 12953526441) (lf 8781289765007005958152) (lf 12953526441) (lf 12953526441)) (lf 15369789603) (lf 3416479)) (node (node (lf 31887850692626) (lf 1116998272247857216) (lf 31887850692626) (lf 31887850692626)) (node (lf 532543) (lf 7674728318260832927758) (lf 532543) (lf 532543)) (lf 7315734628) (lf 107213927809064)) (node (node (lf 99517413531813) (lf 936847137911209992) (lf 99517413531813) (lf 99517413531813)) (node (lf 129756332400836) (lf 8781713113267584204826) (lf 129756332400836) (lf 129756332400836)) (lf 16980549813) (lf 123158389325896))) (node (node (node (lf 2617368583) (lf 123154966773832) (lf 2617368583) (lf 2617368583)) (node (lf 31339638464533) (lf 1112518863486812228) (lf 31339638464533) (lf 31339638464533)) (node (lf 8389402715) (lf 1071978765695696990) (lf 8389402715) (lf 8389402715)) (lf 3408153)) (node (node (lf 46730922074131) (lf 963875883843240000) (lf 46730922074131) (lf 46730922074131)) (node (lf 35738222026805) (lf 7674584199774221926408) (lf 35738222026805) (lf 35738222026805)) (lf 15369789605) (lf 123158389719136)) (node (node (lf 1302559) (lf 1144052855360962684) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 1062927585975828494) (lf 1614019) (lf 1614019)) (lf 567514583058202670) (lf 107214867365946)) (node (node (lf 11342766243) (lf 693632411363393550) (lf 11342766243) (lf 11342766243)) (node (lf 6443114568) (lf 8707755005684329529380) (lf 6443114568) (lf 6443114568)) (lf 1693423836756623416) (lf 1135024766928781398))) (node (node (node (lf 324281164007260164) (lf 1008900884732313624) (lf 324281164007260164) (lf 324281164007260164)) (node (lf 417831) (lf 1112519963132674118) (lf 417831) (lf 417831)) (lf 123710025195735) (lf 3359035)) (node (node (lf 7822230220957885309074) (lf 963864888861179934) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 139101174472885) (lf 7674737322161552801800) (lf 139101174472885) (lf 139101174472885)) (lf 13208400238163494748198) (lf 1135014318682636312)) (node (node (lf 122608365592719) (lf 9298113881832055013440) (lf 122608365592719) (lf 122608365592719)) (node (lf 47834058006599) (lf 882786899415564308) (lf 47834058006599) (lf 47834058006599)) (lf 1007667) (lf 1026927929101942830)) (node (node (lf 11342766245) (lf 1112518860265586708) (lf 11342766245) (lf 11342766245)) (node (lf 5704818709) (lf 7674737350748855124028) (lf 5704818709) (lf 5704818709)) (lf 17114816699) (lf 1144052856904466556))))) (node (node (node (node (node (lf 286725) (lf 864774701003046936) (lf 286725) (lf 286725)) (node (lf 12416524425) (lf 738675004706947098) (lf 12416524425) (lf 12416524425)) (node (lf 14295802005) (lf 8191291220809935880252) (lf 14295802005) (lf 14295802005)) (lf 8658067579)) (node (node (lf 92918464454789) (lf 7822203197156533583896) (lf 92918464454789) (lf 92918464454789)) (node (lf 1515687) (lf 999913478498795600) (lf 1515687) (lf 1515687)) (lf 122610245099679) (lf 3408215)) (node (node (lf 5838675991) (lf 94569274867752) (lf 5838675991) (lf 5838675991)) (node (lf 139100905971885) (lf 8191291192222633558024) (lf 139100905971885) (lf 139100905971885)) (lf 131407143297191) (lf 13087637660)) (node (node (lf 999903581552427150) (lf 9371954901322555981888) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 3763523140191886262278) (lf 8191291198819703324692) (lf 3763523140191886262278) (lf 3763523140191886262278)) (lf 2007267) (lf 878307492533633076))) (node (node (node (lf 1204363) (lf 94568604368926) (lf 1204363) (lf 1204363)) (node (lf 909359) (lf 1071946878650048548) (lf 909359) (lf 909359)) (node (lf 14430150809) (lf 8707800059272789360708) (lf 14430150809) (lf 14430150809)) (lf 115457138711704186634616894)) (node (node (lf 96217938911367) (lf 94569275555880) (lf 96217938911367) (lf 96217938911367)) (node (lf 8120639541) (lf 1112519965682810988) (lf 8120639541) (lf 8120639541)) (lf 794705) (lf 3391859)) (node (node (lf 10330428896601853558792) (lf 9298167911833444024360) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953575611) (lf 7305649321597894688782) (lf 12953575611) (lf 12953575611)) (lf 7449960547) (lf 878297595452440606)) (node (node (lf 1351717) (lf 9372063005305799114848) (lf 1351717) (lf 1351717)) (node (lf 1679555) (lf 882790197950447642) (lf 1679555) (lf 1679555)) (lf 8389566549) (lf 107215269199936))) (node (node (node (lf 10000343173) (lf 864786795630952494) (lf 10000343173) (lf 10000343173)) (node (lf 524334) (lf 103362683437107) (lf 524334) (lf 524334)) (node (lf 745555) (lf 8781713137456840015942) (lf 745555) (lf 745555)) (lf 70926889394241)) (node (node (lf 5570207763) (lf 95667981189166) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 8707529810309797806088) (lf 1531963) (lf 1531963)) (lf 59930162520101) (lf 3441023)) (node (node (lf 120409073901723) (lf 125355869110344) (lf 120409073901723) (lf 120409073901723)) (node (lf 1056833) (lf 8191246159524894654478) (lf 1056833) (lf 1056833)) (lf 15906726061) (lf 107213658587176)) (node (node (lf 8412526040113757855906) (lf 1062947927477813256) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 6375989319) (lf 8191201135623248773156) (lf 6375989319) (lf 6375989319)) (lf 991351) (lf 139651063988296))) (node (node (node (lf 11208302727) (lf 1144037460319125600) (lf 11208302727) (lf 11208302727)) (node (lf 103916265447589) (lf 107760730431556) (lf 103916265447589) (lf 103916265447589)) (lf 8322236500) (lf 3457321)) (node (node (lf 378330957612228612) (lf 139648446742600) (lf 378330957612228612) (lf 378330957612228612)) (node (lf 68174016389178) (lf 7674692286165279014920) (lf 68174016389178) (lf 68174016389178)) (lf 15906676901) (lf 139651064135806)) (node (node (lf 2080563215) (lf 1135002771931070510) (lf 2080563215) (lf 2080563215)) (node (lf 55531042054213) (lf 693635715065659412) (lf 55531042054213) (lf 55531042054213)) (lf 16040911023) (lf 125357413204068)) (node (node (lf 11745419399) (lf 936847138313863182) (lf 11745419399) (lf 11745419399)) (node (lf 5839167571) (lf 8781587017975575740452) (lf 5839167571) (lf 5839167571)) (lf 8389615723) (lf 1135030264486920288)))) (node (node (node (node (lf 286739) (lf 92369446895656) (lf 286739) (lf 286739)) (node (lf 7114014766) (lf 1071955127940530202) (lf 7114014766) (lf 7114014766)) (node (lf 12618104422856248672278) (lf 8707863105269526151228) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8389566573)) (node (node (lf 756688309476966532) (lf 8265006119719660945432) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1466535) (lf 1062963869255565392) (lf 1466535) (lf 1466535)) (lf 1008928926708973726) (lf 3514795)) (node (node (lf 14429659287) (lf 1035922483570327592) (lf 14429659287) (lf 14429659287)) (node (lf 9298023808194401697948) (lf 8707863076682223829000) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 15504023721) (lf 107215269888064)) (node (node (lf 6510092313) (lf 9372062987713613070400) (lf 6510092313) (lf 6510092313)) (node (lf 126457193447558) (lf 8707863083279293595668) (lf 126457193447558) (lf 126457193447558)) (lf 2023635) (lf 1008913530995081268))) (node (node (node (lf 7158066364012550996100) (lf 864783497096069160) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228243471) (lf 882808893070671932) (lf 4228243471) (lf 4228243471)) (node (lf 16711950549) (lf 8781650085962545086532) (lf 16711950549) (lf 16711950549)) (lf 1148555360443678942)) (node (node (lf 783713206245908618) (lf 95669055619118) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3825541145) (lf 135805524770924) (lf 3825541145) (lf 3825541145)) (lf 15101313232) (lf 3375481)) (node (node (lf 101715094446217) (lf 9372080988917983051816) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819325103) (lf 738668412804562958) (lf 12819325103) (lf 12819325103)) (lf 15906726115) (lf 954870333990141982)) (node (node (lf 234209173339127812) (lf 693629112828510216) (lf 234209173339127812) (lf 234209173339127812)) (node (lf 1794243) (lf 891797397205205018) (lf 1794243) (lf 1794243)) (lf 7852433461) (lf 1026927930309902400))) (node (node (node (lf 13221666949) (lf 1116988374764159022) (lf 13221666949) (lf 13221666949)) (node (lf 417827) (lf 891820490371940420) (lf 417827) (lf 417827)) (node (lf 6376087579) (lf 8781650092559614853200) (lf 6376087579) (lf 6376087579)) (lf 3358983)) (node (node (lf 10134659219) (lf 963872585308356666) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665754) (lf 7305604282303086018568) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 13134604257418382426180) (lf 13087637648)) (node (node (lf 8043618171440365453450) (lf 1144031964640034902) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953567420) (lf 8707800029585975410702) (lf 12953567420) (lf 12953567420)) (lf 15906480301) (lf 1026927928699289640)) (node (node (lf 8412526040113757855876) (lf 1112519958971924488) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6375989263) (lf 7674728330355460833316) (lf 6375989263) (lf 6375989263)) (lf 2040055) (lf 1035944475614822484))) (node (node (node (lf 13355835527) (lf 94568470216728) (lf 13355835527) (lf 13355835527)) (node (lf 134702322458773) (lf 936857582130823238) (lf 134702322458773) (lf 134702322458773)) (lf 53332690001951) (lf 3473717)) (node (node (lf 117108525703317) (lf 1135030261869674592) (lf 117108525703317) (lf 117108525703317)) (node (lf 106115557187741) (lf 846751505326768136) (lf 106115557187741) (lf 106115557187741)) (lf 134706081079493) (lf 878304192119652376)) (node (node (lf 86441664369572064459407374) (lf 9298167918430513791028) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125908377247941) (lf 7231970434992514236436) (lf 125908377247941) (lf 125908377247941)) (lf 1958125) (lf 878300895061114926)) (node (node (lf 1384489) (lf 1071955127135223822) (lf 1384489) (lf 1384489)) (node (lf 14295916691) (lf 8781713118765142343716) (lf 14295916691) (lf 14295916691)) (lf 8255266875) (lf 1135032463510175844)))) (node (node (node (node (lf 1138821) (lf 105563586428992) (lf 1138821) (lf 1138821)) (node (lf 15839109284) (lf 882803944261713956) (lf 15839109284) (lf 15839109284)) (node (lf 14430134471) (lf 1062952874743267388) (lf 14430134471) (lf 14430134471)) (lf 139104664527037)) (node (node (lf 1269899) (lf 9298167903037351002136) (lf 1269899) (lf 1269899)) (node (lf 2023615) (lf 1071971068510322768) (lf 2023615) (lf 2023615)) (lf 1843297) (lf 3506533)) (node (node (lf 14429708439) (lf 7084333443002902364200) (lf 14429708439) (lf 14429708439)) (node (lf 4362592315) (lf 1062924287440945160) (lf 4362592315) (lf 4362592315)) (lf 1876137) (lf 117660831678550)) (node (node (lf 52780853346328) (lf 1135030259721961544) (lf 52780853346328) (lf 52780853346328)) (node (lf 44535120453641) (lf 1062930884510711828) (lf 44535120453641) (lf 44535120453641)) (lf 1859763) (lf 878307492936286266))) (node (node (node (lf 2483101701) (lf 11543904328) (lf 2483101701) (lf 2483101701)) (node (lf 130854635823270) (lf 1112503469786923068) (lf 130854635823270) (lf 130854635823270)) (node (lf 136354475983060) (lf 1071964472044535876) (lf 136354475983060) (lf 136354475983060)) (lf 70927023841401)) (node (node (lf 114358941237384) (lf 11544002632) (lf 114358941237384) (lf 114358941237384)) (node (lf 12416622761) (lf 7674485120582419595272) (lf 12416622761) (lf 12416622761)) (lf 6778806307) (lf 3506553)) (node (node (lf 828746454143238280) (lf 98967589814324) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17114325167) (lf 8707709957593427836942) (lf 17114325167) (lf 17114325167)) (lf 1126030764565946594) (lf 1116999920575774750)) (node (node (lf 450388552724029444) (lf 891811141637423112) (lf 450388552724029444) (lf 450388552724029444)) (node (lf 14027432133) (lf 936833393478991898) (lf 14027432133) (lf 14027432133)) (lf 16712114357) (lf 1144021520621748288))) (node (node (node (lf 1543577607) (lf 1135012668878323776) (lf 1543577607) (lf 1543577607)) (node (lf 1466531) (lf 1062957271447273523) (lf 1466531) (lf 1466531)) (node (lf 14698569883) (lf 1071971069114302544) (lf 14698569883) (lf 14698569883)) (lf 3391763)) (node (node (lf 14161240211) (lf 1116994972639232058) (lf 14161240211) (lf 14161240211)) (node (lf 1126004373065261234) (lf 8781343808202534502408) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 13134604257418382180388) (lf 13087408200)) (node (node (lf 10537353364) (lf 1135033561478299750) (lf 10537353364) (lf 10537353364)) (node (lf 565315) (lf 8781650056275731136526) (lf 565315) (lf 565315)) (lf 69826438291503) (lf 1144021519011135528)) (node (node (lf 6912548903) (lf 135798813884424) (lf 6912548903) (lf 6912548903)) (node (lf 52781994590280) (lf 882795695508586532) (lf 52781994590280) (lf 52781994590280)) (lf 1693423836756623476) (lf 1008923977362178134))) (node (node (node (lf 40134926082057) (lf 810742501127651352) (lf 40134926082057) (lf 40134926082057)) (node (lf 9002857884217955877012) (lf 1062958375723958342) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 3542202753600629358622) (lf 3473719)) (node (node (lf 117110136348821) (lf 1144052854287220860) (lf 117110136348821) (lf 117110136348821)) (node (lf 139100906021037) (lf 8707745983091911983112) (lf 139100906021037) (lf 139100906021037)) (lf 1892455) (lf 1008913529116033048)) (node (node (lf 122606218076303) (lf 1135012667535720512) (lf 122606218076303) (lf 122606218076303)) (node (lf 1026937276495052932) (lf 7674728321559367811092) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15973843152) (lf 954870335063883822)) (node (node (lf 3825541129) (lf 936830091722645524) (lf 3825541129) (lf 3825541129)) (node (lf 5704933445) (lf 8191237177614407335996) (lf 5704933445) (lf 5704933445)) (lf 16980598971) (lf 1144040762276560998)))) (node (node (node (node (lf 1138823) (lf 123155772473440) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 936847139790258212) (lf 1433647) (lf 1433647)) (node (lf 122609976631495) (lf 8707755023276515573828) (lf 122609976631495) (lf 122609976631495)) (lf 2089087)) (node (node (lf 42884040613894) (lf 837756402578964510) (lf 42884040613894) (lf 42884040613894)) (node (lf 1515577) (lf 1071978769118249054) (lf 1515577) (lf 1515577)) (lf 70925010329681) (lf 3457383)) (node (node (lf 1677910025) (lf 9298023796645367906344) (lf 1677910025) (lf 1677910025)) (node (lf 4228341791) (lf 8781316789903305113614) (lf 4228341791) (lf 4228341791)) (lf 1925227) (lf 136352529350776)) (node (node (lf 319523) (lf 9371954912317672259668) (lf 319523) (lf 319523)) (node (lf 745551) (lf 7674692296060883664922) (lf 745551) (lf 745551)) (lf 8121131109) (lf 1026927929907249210))) (node (node (node (lf 565253) (lf 136350985748600) (lf 565253) (lf 565253)) (node (lf 4362461225) (lf 1062952878165819452) (lf 4362461225) (lf 4362461225)) (node (lf 136354475983000) (lf 936857582734803014) (lf 136354475983000) (lf 136354475983000)) (lf 70927023808577)) (node (node (lf 13959831688) (lf 136350985846904) (lf 13959831688) (lf 13959831688)) (node (lf 12953526425) (lf 639585922467348488) (lf 12953526425) (lf 12953526425)) (lf 15772475619) (lf 3441021)) (node (node (lf 49480036737042) (lf 1135012670757371968) (lf 49480036737042) (lf 49480036737042)) (node (lf 532541) (lf 8191237152325639897102) (lf 532541) (lf 532541)) (lf 8322392170) (lf 878297596123529256)) (node (node (lf 125906229469349) (lf 936823497270362120) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436465223) (lf 1062934183045595162) (lf 5436465223) (lf 5436465223)) (lf 16443547861) (lf 125357412614216))) (node (node (node (lf 4764852231) (lf 1026943870007279712) (lf 4764852231) (lf 4764852231)) (node (lf 33538661720085) (lf 1071964475467087940) (lf 33538661720085) (lf 33538661720085)) (node (lf 8389353557) (lf 1071986462277091436) (lf 8389353557) (lf 8389353557)) (lf 3490073)) (node (node (lf 46732801155093) (lf 1008911880117026880) (lf 46732801155093) (lf 46732801155093)) (node (lf 68723839311931) (lf 8191093033839028895752) (lf 68723839311931) (lf 68723839311931)) (lf 130307497681093) (lf 125357412974692)) (node (node (lf 2080595991) (lf 810743595270570030) (lf 2080595991) (lf 2080595991)) (node (lf 1630403) (lf 1071934785230585870) (lf 1630403) (lf 1630403)) (lf 16040943847) (lf 107215270019136)) (node (node (lf 11745435815) (lf 806234502782550030) (lf 11745435815) (lf 11745435815)) (node (lf 15101206733) (lf 8781541981979301953572) (lf 15101206733) (lf 15101206733)) (lf 2040053) (lf 1144031966183538774))) (node (node (node (lf 324281165013917702) (lf 1026915283241828376) (lf 324281165013917702) (lf 324281165013917702)) (node (lf 417815) (lf 108863664685126) (lf 417815) (lf 417815)) (lf 140202833862875) (lf 3391803)) (node (node (lf 7822230218758660702340) (lf 1008900885134966814) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115557073053) (lf 8191246156226359771144) (lf 106115557073053) (lf 106115557073053)) (lf 16040911075) (lf 1144021517937393688)) (node (node (lf 855771350710796430) (lf 9371900858127027437632) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 56630151028807) (lf 7674737328758622568468) (lf 56630151028807) (lf 56630151028807)) (lf 679987) (lf 1035935128356700206)) (node (node (lf 11342766217) (lf 1071955127537877012) (lf 11342766217) (lf 11342766217)) (node (lf 7852433429) (lf 8191246184813662093372) (lf 7852433429) (lf 7852433429)) (lf 16846250171) (lf 85772108693528))))) (node (node (node (node (node (lf 155655) (lf 1008889889079164952) (lf 155655) (lf 155655)) (node (lf 828755251310133384) (lf 882803943590625306) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16443416725) (lf 8707800054874742849596) (lf 16443416725) (lf 16443416725)) (lf 8389615725)) (node (node (lf 92919001391241) (lf 8264925054926368129048) (lf 92919001391241) (lf 92919001391241)) (node (lf 1515671) (lf 1112511167710609488) (lf 1515671) (lf 1515671)) (lf 140202699612319) (lf 3473751)) (node (node (lf 5838725143) (lf 963864889532268584) (lf 5838725143) (lf 5838725143)) (node (lf 139100905906333) (lf 8707800026287440527368) (lf 139100905906333) (lf 139100905906333)) (lf 9076870067985174806694) (lf 107214061928494)) (node (node (lf 4362330137) (lf 9298185939426093072448) (lf 4362330137) (lf 4362330137)) (node (lf 3763523143490421145606) (lf 8707800032884510294036) (lf 3763523143490421145606) (lf 3763523143490421145606)) (lf 2007251) (lf 107214463893556))) (node (node (node (lf 1335443) (lf 1008893187614048286) (lf 1335443) (lf 1335443)) (node (lf 7449468967) (lf 1071955128611618852) (lf 7449468967) (lf 7449468967)) (node (lf 16711950551) (lf 8781587035567761784900) (lf 16711950551) (lf 16711950551)) (lf 115457101795695841518534718)) (node (node (lf 6420178585566483398790) (lf 783718704608559144) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4362543145) (lf 129750962896947) (lf 4362543145) (lf 4362543145)) (lf 1056865) (lf 3424627)) (node (node (lf 84122774184073) (lf 9371954888128416448552) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575599) (lf 7674584203072756809742) (lf 12953575599) (lf 12953575599)) (lf 8255299691) (lf 878300893987373086)) (node (node (lf 29139809902627) (lf 9372081019704308629600) (lf 29139809902627) (lf 29139809902627)) (node (lf 1794253) (lf 7674737332057157451802) (lf 1794253) (lf 1794253)) (lf 8389566517) (lf 954870336271843392))) (node (node (node (lf 11074084997) (lf 95667175882798) (lf 11074084997) (lf 11074084997)) (node (lf 524328) (lf 103366106546236) (lf 524328) (lf 524328)) (node (lf 1007707) (lf 1062958372301406278) (lf 1007707) (lf 1007707)) (lf 70926620958785)) (node (node (lf 1812127763) (lf 1008901984512376878) (lf 1812127763) (lf 1812127763)) (node (lf 4094124059) (lf 8781316786604770230280) (lf 4094124059) (lf 4094124059)) (lf 55531981545509) (lf 3506559)) (node (node (lf 6862900449933387776138) (lf 138550008840264) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115624304824) (lf 8707754993589701623822) (lf 106115624304824) (lf 106115624304824)) (lf 16980484325) (lf 954870334661230632)) (node (node (lf 8412490009117514285188) (lf 1062924286836965384) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7449731143) (lf 8707709969688055742500) (lf 7449731143) (lf 7449731143)) (lf 1040503) (lf 963886881576763476))) (node (node (node (lf 13355786375) (lf 1135043455203901560) (lf 13355786375) (lf 13355786375)) (node (lf 103916265447573) (lf 135802840416324) (lf 103916265447573) (lf 103916265447573)) (lf 8322285652) (lf 3522857)) (node (node (lf 117108257235091) (lf 1008923974744932438) (lf 117108257235091) (lf 117108257235091)) (node (lf 68174016389172) (lf 8191201120230085984264) (lf 68174016389172) (lf 68174016389172)) (lf 16443547845) (lf 107212853936152)) (node (node (lf 4228112399) (lf 1144009971320029230) (lf 4228112399) (lf 4228112399)) (node (lf 378341955748773892) (lf 7674584206371291693076) (lf 378341955748773892) (lf 378341955748773892)) (lf 17114718383) (lf 136352529481848)) (node (node (lf 15503581351) (lf 999897533097164814) (lf 15503581351) (lf 15503581351)) (node (lf 5704933395) (lf 936838891037130788) (lf 5704933395) (lf 5704933395)) (lf 8389615707) (lf 1144037463741677664)))) (node (node (node (node (lf 548899) (lf 11544002704) (lf 548899) (lf 548899)) (node (lf 7114014754) (lf 1112519960179884058) (lf 7114014754) (lf 7114014754)) (node (lf 12618104419007622332438) (lf 8781650081564498575420) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8389500989)) (node (node (lf 756688309946753158) (lf 9298023787849274884120) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1466519) (lf 1112518864292118608) (lf 1466519) (lf 1466519)) (lf 1144037465621479582) (lf 3375461)) (node (node (lf 10671546515) (lf 1116987276863143976) (lf 10671546515) (lf 10671546515)) (node (lf 9298023808194401632412) (lf 8781650052977196253192) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 2040039) (lf 10470121544)) (node (node (lf 4295213080) (lf 9372081002112122585152) (lf 4295213080) (lf 4295213080)) (node (lf 1035945575395639430) (lf 8781650059574266019860) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2056419) (lf 1026927929504596020))) (node (node (node (lf 1089541) (lf 95669055520814) (lf 1089541) (lf 1089541)) (node (lf 7449468943) (lf 936852081955274803) (lf 7449468943) (lf 7449468943)) (node (lf 15101239449) (lf 999906878006476868) (lf 15101239449) (lf 15101239449)) (lf 1148555360443678910)) (node (node (lf 783713206178758790) (lf 98967590502452) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8120639529) (lf 130853897240686) (lf 8120639529) (lf 8120639529)) (lf 1859683) (lf 3408249)) (node (node (lf 10268876937) (lf 954858790057574446) (lf 10268876937) (lf 10268876937)) (node (lf 12819325087) (lf 7231970431693979353102) (lf 12819325087) (lf 12819325087)) (lf 16846266603) (lf 963877533244899358)) (node (node (lf 450388552724029474) (lf 738665109102297096) (lf 450388552724029474) (lf 450388552724029474)) (node (lf 1925315) (lf 8191291202118238208026) (lf 1925315) (lf 1925315)) (lf 16980582645) (lf 1035935129564659776))) (node (node (node (lf 13221798021) (lf 105562780532800) (lf 13221798021) (lf 13221798021)) (node (lf 417811) (lf 936856486645727300) (lf 417811) (lf 417811)) (node (lf 14967070931) (lf 999913475076243536) (lf 14967070931) (lf 14967070931)) (lf 3383707)) (node (node (lf 10403094675) (lf 1008908581582143546) (lf 10403094675) (lf 10403094675)) (node (lf 105016045559963) (lf 7674539163777948139528) (lf 105016045559963) (lf 105016045559963)) (lf 13134604257418382426148) (lf 95667176431662)) (node (node (lf 8043618172539877081226) (lf 1035951071141085280) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953567416) (lf 8781587005880947834894) (lf 12953567416) (lf 12953567416)) (lf 9298226494919463764140) (lf 1035935127954047016)) (node (node (lf 1368103) (lf 74775381041160) (lf 1368103) (lf 1368103)) (node (lf 7449731087) (lf 8191237164420267802660) (lf 7449731087) (lf 7449731087)) (lf 2089207) (lf 1117009268907638868))) (node (node (node (lf 13355901063) (lf 837755302798901272) (lf 13355901063) (lf 13355901063)) (node (lf 9002857885867424759972) (lf 1112503470458011718) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 69825498701855) (lf 3522869)) (node (node (lf 117108257235077) (lf 1144037461124431968) (lf 117108257235077) (lf 117108257235077)) (node (lf 139101174472891) (lf 7305793433487435923464) (lf 139101174472891) (lf 139101174472891)) (lf 130307497435301) (lf 878307490654584856)) (node (node (lf 87421577519247) (lf 9371954894725486215220) (lf 87421577519247) (lf 87421577519247)) (node (lf 1026937276964839618) (lf 7674692292762348781588) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 16040960209) (lf 878304193596047406)) (node (node (lf 22542605918217) (lf 98415821193230) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430134419) (lf 1062939680603734052) (lf 14430134419) (lf 14430134419)) (lf 17114833147) (lf 1144039662764933220)))) (node (node (node (node (lf 1204357) (lf 10470162504) (lf 1204357) (lf 1204357)) (node (lf 15839232173) (lf 1112496871106445348) (lf 15839232173) (lf 15839232173)) (node (lf 14967038151) (lf 1071960073998024764) (lf 14967038151) (lf 14967038151)) (lf 139105000128748)) (node (node (lf 1171471) (lf 9371954879332323426328) (lf 1171471) (lf 1171471)) (node (lf 1368215) (lf 1112519963803762768) (lf 1368215) (lf 1368215)) (lf 6510338129) (lf 3539301)) (node (node (lf 14429642887) (lf 8264925063722461151272) (lf 14429642887) (lf 14429642887)) (node (lf 4362592287) (lf 1071931486695702536) (lf 4362592287) (lf 4362592287)) (lf 16711983273) (lf 123158389817440)) (node (node (lf 6442975256) (lf 1144037459110920264) (lf 6442975256) (lf 6442975256)) (node (lf 44535120437257) (lf 1071938083765469204) (lf 44535120437257) (lf 44535120437257)) (lf 1728691) (lf 107214866546746))) (node (node (node (lf 4630585349) (lf 123156846215264) (lf 4630585349) (lf 4630585349)) (node (lf 130853629116558) (lf 999902483382517820) (lf 130853629116558) (lf 130853629116558)) (node (lf 123159665344664) (lf 8191291226307494019142) (lf 123159665344664) (lf 123159665344664)) (lf 70927023841377)) (node (node (lf 114358941237384) (lf 116559776546900) (lf 114358941237384) (lf 114358941237384)) (node (lf 12416622745) (lf 8190993954647226564616) (lf 12416622745) (lf 12416622745)) (lf 7181492323) (lf 3539321)) (node (node (lf 1269787) (lf 105564659580992) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 846754803861651470) (lf 17114325151) (lf 17114325151)) (lf 1941613) (lf 1135014319085289502)) (node (node (lf 99517145063587) (lf 1112497968739041288) (lf 99517145063587) (lf 99517145063587)) (node (lf 15906513101) (lf 8781650062872800903194) (lf 15906513101) (lf 15906513101)) (lf 16980549861) (lf 116561319460936))) (node (node (node (lf 4764803079) (lf 1144019868133081152) (lf 4764803079) (lf 4764803079)) (node (lf 1466515) (lf 1062957276212330564) (lf 1466515) (lf 1466515)) (node (lf 16846119067) (lf 8781713150650979549278) (lf 16846119067) (lf 16846119067)) (lf 3490067)) (node (node (lf 1220629) (lf 1135009371148746810) (lf 1220629) (lf 1220629)) (node (lf 1126004372998078618) (lf 693629117995892744) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15906676963) (lf 116561319952468)) (node (node (lf 12617752730) (lf 1135043457082949752) (lf 12617752730) (lf 12617752730)) (node (lf 581699) (lf 999877191192526862) (lf 581699) (lf 581699)) (lf 567514583058399310) (lf 107214062059566)) (node (node (lf 3154436131) (lf 666610813599121422) (lf 3154436131) (lf 3154436131)) (node (lf 5436457032) (lf 7674737337554715590692) (lf 5436457032) (lf 5436457032)) (lf 13872528070710259515448) (lf 1026938375871692886))) (node (node (node (lf 180157179838382084) (lf 94568201125912) (lf 180157179838382084) (lf 180157179838382084)) (node (lf 466995) (lf 1112518863621029958) (lf 466995) (lf 466995)) (lf 4649011904371877330974) (lf 3506487)) (node (node (lf 6641530511650192507012) (lf 774711505487986718) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115557138605) (lf 8781532959386884407304) (lf 106115557138605) (lf 106115557138605)) (lf 13208400242012121219142) (lf 1026927927625547800)) (node (node (lf 122608365592731) (lf 1144019866924679232) (lf 122608365592731) (lf 122608365592731)) (node (lf 8412670172895966150788) (lf 8707745989688981749780) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 958563) (lf 963877534318641198)) (node (node (lf 10920724715757726105608) (lf 936847138716516372) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 5704933397) (lf 8707746011679214305340) (lf 5704933397) (lf 5704933397)) (lf 17114816747) (lf 1135043458626453624)))) (node (node (node (node (lf 1204359) (lf 136349912006776) (lf 1204359) (lf 1204359)) (node (lf 385063) (lf 936838890433151012) (lf 385063) (lf 385063)) (node (lf 9076798001593970114710) (lf 8781541999571487998020) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70927023726687)) (node (node (lf 42884040736783) (lf 963857192145567774) (lf 42884040736783) (lf 42884040736783)) (node (lf 4362543157) (lf 122057804218462) (lf 4362543157) (lf 4362543157)) (lf 6510338129) (lf 3539303)) (node (node (lf 1677893641) (lf 9371810772940340330536) (lf 1677893641) (lf 1677893641)) (node (lf 8523341883) (lf 666610818766503950) (lf 8523341883) (lf 8523341883)) (lf 7449976939) (lf 138551552606332)) (node (node (lf 11208532131) (lf 9372081013107238862932) (lf 11208532131) (lf 11208532131)) (node (lf 876623) (lf 846761400931418138) (lf 876623) (lf 876623)) (lf 8121131093) (lf 1035935129162006586))) (node (node (node (lf 2483200005) (lf 138550009004156) (lf 2483200005) (lf 2483200005)) (node (lf 4295344168) (lf 1062952874139287612) (lf 4295344168) (lf 4295344168)) (node (lf 136354475966616) (lf 8707863110767084290118) (lf 136354475966616) (lf 136354475966616)) (lf 70927023611969)) (node (node (lf 1204243) (lf 138550009102460) (lf 1204243) (lf 1204243)) (node (lf 16711688377) (lf 7305577260705321746440) (lf 16711688377) (lf 16711688377)) (lf 8634112179769926238370) (lf 3539325)) (node (node (lf 49481915809819) (lf 1144019870012129344) (lf 49481915809819) (lf 49481915809819)) (node (lf 8657575997) (lf 8707745986390446866446) (lf 8657575997) (lf 8657575997)) (lf 68177036656740) (lf 878300894658461736)) (node (node (lf 99517413499013) (lf 1112503466297262088) (lf 99517413499013) (lf 99517413499013)) (node (lf 6376005711) (lf 1071941382300352538) (lf 6376005711) (lf 6376005711)) (lf 16443547829) (lf 126456924258376))) (node (node (node (lf 79187223900077411688054791) (lf 1035951069262037088) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 93091568025198314593337380) (lf 1112519962998456388) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 8389402709) (lf 3440927)) (node (node (lf 234200376172232708) (lf 1116998271174115392) (lf 234200376172232708) (lf 234200376172232708)) (node (lf 68723570860085) (lf 8707601867903835865096) (lf 68723570860085) (lf 68723570860085)) (lf 125909316706469) (lf 126456924602470)) (node (node (lf 2080595983) (lf 7822230230848925761582) (lf 2080595983) (lf 2080595983)) (node (lf 1728707) (lf 7231817312605183361044) (lf 1728707) (lf 1728707)) (lf 17114718443) (lf 13087637576)) (node (node (lf 11342766215) (lf 846754799298174990) (lf 11342766215) (lf 11342766215)) (node (lf 14027432081) (lf 891802894763343908) (lf 14027432081) (lf 14027432081)) (lf 2039993) (lf 1026943873429831776))) (node (node (node (lf 324281165013917700) (lf 1135001674298916888) (lf 324281165013917700) (lf 324281165013917700)) (node (lf 93696104730989123072213014) (lf 108860242059334) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 140202833862871) (lf 3547567)) (node (node (lf 7822230220957683957892) (lf 1144008873956327454) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 139101174472877) (lf 8707754990291166740488) (lf 139101174472877) (lf 139101174472877)) (lf 16040911047) (lf 107212988186654)) (node (node (lf 999886538786652302) (lf 9298122889031309770816) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 56630687899719) (lf 8707754996888236507156) (lf 56630687899719) (lf 56630687899719)) (lf 111830139851395718072385586) (lf 1116999921649516590)) (node (node (lf 101716168319113) (lf 98416223846420) (lf 101716168319113) (lf 101716168319113)) (node (lf 14295916741) (lf 8707755018878469062716) (lf 14295916741) (lf 14295916741)) (lf 16846119099) (lf 756688309945958424))))) (node (node (node (node (node (lf 286727) (lf 1116976280136253464) (lf 286727) (lf 286727)) (node (lf 3892690978) (lf 891811142845382682) (lf 3892690978) (lf 3892690978)) (node (lf 1098995421161226388) (lf 8781587031169715273788) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8658067565)) (node (node (lf 684626317392527492) (lf 9371729699350954491928) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 2023609) (lf 1062963868517138483) (lf 2023609) (lf 2023609)) (lf 140202699579551) (lf 3490135)) (node (node (lf 10671562903) (lf 1008900885806055464) (lf 10671562903) (lf 10671562903)) (node (lf 7084401006900703232156) (lf 8781587002582412951560) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1892581) (lf 107214464581684)) (node (node (lf 6509813785) (lf 9298194946625347829824) (lf 6509813785) (lf 6509813785)) (node (lf 126458200121538) (lf 8781587009179482718228) (lf 126458200121538) (lf 126458200121538)) (lf 2007219) (lf 954870335466537012))) (node (node (node (lf 1597587) (lf 94569275457576) (lf 1597587) (lf 1597587)) (node (lf 7449600047) (lf 98417297588260) (lf 7449600047) (lf 7449600047)) (node (lf 15101255833) (lf 936856483223175236) (lf 15101255833) (lf 15101255833)) (lf 140204578824415)) (node (node (lf 711647915559436422) (lf 837761900137103400) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4362543129) (lf 129754385612908) (lf 4362543129) (lf 4362543129)) (lf 8657838161) (lf 3473779)) (node (node (lf 10268893333) (lf 9298275998224501112872) (lf 10268893333) (lf 10268893333)) (node (lf 12953575583) (lf 8191093037137563779086) (lf 12953575583) (lf 12953575583)) (lf 909419) (lf 878304192522305566)) (node (node (lf 55528894275619) (lf 9372081032898448162936) (lf 55528894275619) (lf 55528894275619)) (node (lf 1925325) (lf 8707755000186771390490) (lf 1925325) (lf 1925325)) (lf 7852564565) (lf 963877535526600768))) (node (node (node (lf 13221568645) (lf 1026916382216585262) (lf 13221568645) (lf 13221568645)) (node (lf 434227) (lf 103362683920444) (lf 434227) (lf 434227)) (node (lf 745499) (lf 1071965571556163654) (lf 745499) (lf 745499)) (lf 3514795)) (node (node (lf 5570256915) (lf 837768497206870068) (lf 5570256915) (lf 5570256915)) (node (lf 4228341787) (lf 666607520231620616) (lf 4228341787) (lf 4228341787)) (lf 64328745918533) (lf 13087506576)) (node (node (lf 8043492070650799079562) (lf 139649520484424) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115624304824) (lf 8781541969884674048014) (lf 106115624304824) (lf 106115624304824)) (lf 15906676909) (lf 963877533915988008)) (node (node (lf 8412526037914533249156) (lf 1112518859460280328) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302181903) (lf 846766898489557028) (lf 5302181903) (lf 5302181903)) (lf 974951) (lf 1008922877850550356))) (node (node (node (lf 10134610055) (lf 1144050654458658936) (lf 10134610055) (lf 10134610055)) (node (lf 101716973625493) (lf 936857579513495603) (lf 101716973625493) (lf 101716973625493)) (lf 1826911) (lf 3375413)) (node (node (lf 117108525670547) (lf 1144031963566293078) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115557187765) (lf 8707709954294892953608) (lf 106115557187765) (lf 106115557187765)) (lf 16443547813) (lf 878294296514854936)) (node (node (lf 6375596047) (lf 8412670156396781273134) (lf 6375596047) (lf 6375596047)) (node (lf 450399549786701828) (lf 8707601874500905631764) (lf 450399549786701828) (lf 450399549786701828)) (lf 140203773452463) (lf 138551552737404)) (node (node (lf 15503515783) (lf 1062947927880466446) (lf 15503515783) (lf 15503515783)) (node (lf 14430150867) (lf 8781650068370359042084) (lf 14430150867) (lf 14430150867)) (lf 8389615675) (lf 1035953271707844708)))) (node (node (node (node (lf 297256268312133636) (lf 95667981778990) (lf 297256268312133636) (lf 297256268312133636)) (node (lf 130304812884133) (lf 98416626499610) (lf 130304812884133) (lf 130304812884133)) (node (lf 12618104422856248573974) (lf 999902479959965756) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 114852675792889672658419772)) (node (node (lf 756688309946753156) (lf 9371810764144247308312) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1564839) (lf 1071971067906097203) (lf 1564839) (lf 1564839)) (lf 1144037465621446814) (lf 3391845)) (node (node (lf 14429642899) (lf 1135001675372658728) (lf 14429642899) (lf 14429642899)) (node (lf 9298023808193998979228) (lf 999873892657643528) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1892521) (lf 13087506504)) (node (node (lf 6442696728) (lf 1026943867054456904) (lf 6442696728) (lf 6442696728)) (node (lf 44535120453701) (lf 999880489727410196) (lf 44535120453701) (lf 44535120453701)) (lf 2056403) (lf 1035935128759353396))) (node (node (node (lf 73733) (lf 98967590404148) (lf 73733) (lf 73733)) (node (lf 131403384938639) (lf 936852088599216188) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711852185) (lf 8781713136357328388164) (lf 16711852185) (lf 16711852185)) (lf 1148555360443547838)) (node (node (lf 114908697059465) (lf 102266125385786) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120639513) (lf 7231763262812585050120) (lf 8120639513) (lf 8120639513)) (lf 6913040483) (lf 3449251)) (node (node (lf 12416393365) (lf 1008901985586118702) (lf 12416393365) (lf 12416393365)) (node (lf 17114325179) (lf 7674692289463813898254) (lf 17114325179) (lf 17114325179)) (lf 16040943843) (lf 1026927928028200990)) (node (node (lf 450381955452911620) (lf 882803942382665736) (lf 450381955452911620) (lf 450381955452911620)) (node (lf 1925339) (lf 8707800036183045177370) (lf 1925339) (lf 1925339)) (lf 16712114405) (lf 1116999922857476160))) (node (node (node (lf 1105927) (lf 1008911879311720512) (lf 1105927) (lf 1105927)) (node (lf 1482931) (lf 1112503470323793988) (lf 1482931) (lf 1482931)) (node (lf 16846151899) (lf 8781713142954398154832) (lf 16846151899) (lf 16846151899)) (lf 3424519)) (node (node (lf 14161191059) (lf 1026922980091658298) (lf 14161191059) (lf 14161191059)) (node (lf 138001394393243) (lf 8191047997842755108872) (lf 138001394393243) (lf 138001394393243)) (lf 13134568224772871192612) (lf 95667175841838)) (node (node (lf 103914386186389) (lf 1117015864433901664) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953551032) (lf 936826796409225230) (lf 12953551032) (lf 12953551032)) (lf 1957999) (lf 1116999921246863400)) (node (node (lf 2751782947) (lf 98415418540040) (lf 2751782947) (lf 2751782947)) (node (lf 1712209) (lf 8707745998485074772004) (lf 1712209) (lf 1712209)) (lf 2023655) (lf 1135023667417153620))) (node (node (node (lf 13356032135) (lf 85772108103704) (lf 13356032135) (lf 13356032135)) (node (lf 9002857885867424759956) (lf 999907975236206643) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 69825364418591) (lf 3359031)) (node (node (lf 117110136316053) (lf 1135043456009207928) (lf 117110136316053) (lf 117110136316053)) (node (lf 103916399665325) (lf 7674728314962298044424) (lf 103916399665325) (lf 103916399665325)) (lf 134705543946405) (lf 107212584845336)) (node (node (lf 122606218076311) (lf 1008908577555415098) (lf 122606218076311) (lf 122606218076311)) (node (lf 954875284410613892) (lf 8707709960891962720276) (lf 954875284410613892) (lf 954875284410613892)) (lf 1958097) (lf 878307492130979886)) (node (node (lf 2751782921) (lf 78073916481550) (lf 2751782921) (lf 2751782921)) (node (lf 8043744303020015894674) (lf 1071946879858491428) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980599019) (lf 1117019164512288870)))) (node (node (node (node (lf 1335429) (lf 116558702706772) (lf 1335429) (lf 1335429)) (node (lf 129754989961380) (lf 891811143516471332) (lf 129754989961380) (lf 129754989961380)) (node (lf 14967038103) (lf 7674737355146901635140) (lf 14967038103) (lf 14967038103)) (lf 139105000063164)) (node (node (lf 25290780827654) (lf 9372080980121890029592) (lf 25290780827654) (lf 25290780827654)) (node (lf 2023575) (lf 114361222824016) (lf 2023575) (lf 2023575)) (lf 8657838175) (lf 3359079)) (node (node (lf 7895918115861830975622) (lf 9371729708147047514152) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8523358271) (lf 7674512145478718750734) (lf 8523358271) (lf 8523358271)) (lf 2039977) (lf 125357413072996)) (node (node (lf 1335331) (lf 1144052852273938504) (lf 1335331) (lf 1335331)) (node (lf 1477224663142154308) (lf 7674584209669826576410) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 9224480056518695862450) (lf 954870335869190202))) (node (node (node (lf 172037) (lf 125355869470820) (lf 172037) (lf 172037)) (node (lf 130854635823246) (lf 1112511166368432188) (lf 130854635823246) (lf 130854635823246)) (node (lf 1117015867253227672) (lf 8707800060372300988486) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70927023841345)) (node (node (lf 13959831694) (lf 123156846313568) (lf 13959831694) (lf 13959831694)) (node (lf 16711622837) (lf 8707502788712033533960) (lf 16711622837) (lf 16711622837)) (lf 15772459235) (lf 3375485)) (node (node (lf 50031738740763) (lf 1008911881190768704) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581121) (lf 7305793436785970806798) (lf 1581121) (lf 1581121)) (lf 68726792478821) (lf 1144021518340046878)) (node (node (lf 99517413499043) (lf 936823494652878856) (lf 99517413499043) (lf 99517413499043)) (node (lf 15906480325) (lf 999883788262293530) (lf 15906480325) (lf 15906480325)) (lf 16980549845) (lf 117660831105096))) (node (node (node (lf 1543626759) (lf 116557896908872) (lf 1543626759) (lf 1543626759)) (node (lf 1482805) (lf 1062957272185798724) (lf 1482805) (lf 1482805)) (node (lf 1126021967331868826) (lf 1062971566440939614) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3375385)) (node (node (lf 29138736029715) (lf 105563585839168) (lf 29138736029715) (lf 29138736029715)) (node (lf 1548349) (lf 7305649318299359805448) (lf 1548349) (lf 1548349)) (lf 15369789637) (lf 117660831580246)) (node (node (lf 12617752724) (lf 1144050656337707128) (lf 12617752724) (lf 12617752724)) (node (lf 680003) (lf 8781713106670514438158) (lf 680003) (lf 680003)) (lf 499957839600140334) (lf 107214464712756)) (node (node (lf 6912598055) (lf 806225706689396750) (lf 6912598055) (lf 6912598055)) (node (lf 6443114574) (lf 8191246171619522560036) (lf 6443114574) (lf 6443114574)) (lf 1693419988264583224) (lf 1117010368419266646))) (node (node (node (lf 324272367914237956) (lf 963864888458526744) (lf 324272367914237956) (lf 324272367914237956)) (node (lf 516147) (lf 1071965574978715718) (lf 516147) (lf 516147)) (lf 4649007398023202455582) (lf 3522871)) (node (node (lf 7822122132367603810436) (lf 94568603779102) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106115557138589) (lf 882780302345797640) (lf 106115557138589) (lf 106115557138589)) (lf 13208400242012121219110) (lf 1116999920173121560)) (node (node (lf 122606218043535) (lf 8265096213702441074752) (lf 122606218043535) (lf 122606218043535)) (node (lf 1630279) (lf 8781532965983954173972) (lf 1630279) (lf 1630279)) (lf 958515) (lf 1008913530592428078)) (node (node (lf 92919941079177) (lf 1062947928283119636) (lf 92919941079177) (lf 92919941079177)) (node (lf 7852433477) (lf 882808889648119868) (lf 7852433477) (lf 7852433477)) (lf 17114816731) (lf 1144050657881211000)))) (node (node (node (node (lf 1335431) (lf 138548935262332) (lf 1335431) (lf 1335431)) (node (lf 516143) (lf 1112503468176310308) (lf 516143) (lf 516143)) (node (lf 15101255893) (lf 891820486949388356) (lf 15101255893) (lf 15101255893)) (lf 70927023595583)) (node (node (lf 87420906365063) (lf 1008893188419354654) (lf 87420906365063) (lf 87420906365063)) (node (lf 3825639465) (lf 135804585246814) (lf 3825639465) (lf 3825639465)) (lf 8657838175) (lf 3482023)) (node (node (lf 3825410069) (lf 1008898681950765096) (lf 3825410069) (lf 3825410069)) (node (lf 4228243487) (lf 7674539167076483022862) (lf 4228243487) (lf 4228243487)) (lf 7315742819) (lf 139651064234110)) (node (node (lf 15235063971) (lf 9150621006130030886998) (lf 15235063971) (lf 15235063971)) (node (lf 876635) (lf 7674728324857902694426) (lf 876635) (lf 876635)) (lf 8121131061) (lf 1135014320964337722))) (node (node (node (lf 4630683653) (lf 139649520631934) (lf 4630683653) (lf 4630683653)) (node (lf 4295344168) (lf 1112518862949941308) (lf 4295344168) (lf 4295344168)) (node (lf 1794139) (lf 8781650087062056714310) (lf 1794139) (lf 1794139)) (lf 70926889590881)) (node (node (lf 1543675923) (lf 139649520730238) (lf 1543675923) (lf 1543675923)) (node (lf 12416524441) (lf 7674512142180183867400) (lf 12416524441) (lf 12416524441)) (lf 1876069) (lf 3359103)) (node (node (lf 49481915785234) (lf 117659287601224) (lf 49481915785234) (lf 49481915785234)) (node (lf 8657575997) (lf 8781532962685419290638) (lf 8657575997) (lf 8657575997)) (lf 8322392164) (lf 878304193193394216)) (node (node (lf 125906229502117) (lf 999873890375589896) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449747535) (lf 7305757420083579682852) (lf 7449747535) (lf 7449747535)) (lf 16443416757) (lf 136352529055816))) (node (node (node (lf 9597689991) (lf 1117015862554853472) (lf 9597689991) (lf 9597689991)) (node (lf 93091568025198314593337364) (lf 107760730013747) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6443188308) (lf 3375401)) (node (node (lf 378315564248088580) (lf 1135012669683630144) (lf 378315564248088580) (lf 378315564248088580)) (node (lf 68723839311925) (lf 738665114269679624) (lf 68723839311925) (lf 68723839311925)) (lf 16443613413) (lf 136352529252472)) (node (node (lf 4228112411) (lf 864786790799114286) (lf 4228112411) (lf 4228112411)) (node (lf 1859779) (lf 7674539170375017906196) (lf 1859779) (lf 1859779)) (lf 16040943791) (lf 116561320181844)) (node (node (lf 11745419427) (lf 882803942785318926) (lf 11745419427) (lf 11745419427)) (node (lf 15101206673) (lf 8191291207615796346916) (lf 15101206673) (lf 15101206673)) (lf 2056315) (lf 1035951072684589152))) (node (node (node (lf 84122371432583) (lf 1144008873553674264) (lf 84122371432583) (lf 84122371432583)) (node (lf 1515699) (lf 135802974634054) (lf 1515699) (lf 1515699)) (lf 140202833862815) (lf 3375433)) (node (node (lf 7822230220957885309060) (lf 783720904437121064) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 139101174472861) (lf 8781541966586139164680) (lf 139101174472861) (lf 139101174472861)) (lf 16040911015) (lf 107213659275304)) (node (node (lf 999903581552459926) (lf 9150593972437638709312) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 3173191301036161646598) (lf 8781541973183208931348) (lf 3173191301036161646598) (lf 3173191301036161646598)) (lf 2023669) (lf 1135014320159031342)) (node (node (lf 12416524453) (lf 81372451364884) (lf 12416524453) (lf 12416524453)) (node (lf 14295916693) (lf 8781541995173441486908) (lf 14295916693) (lf 14295916693)) (lf 9372081034554964132026) (lf 94568201715736))))))
set_option maxRecDepth 524288 in
private def p23732 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12f21b6c35906d90dd61ac837486e70d641b9437186b20dc20d0c253034102ae04880aa814f0244053441d8ba210724cfc5c3133d360e0d280dc9b0301240e24d7f80c2018c14c4d7d8812046421a408f87260f52046c08d0022023a6bdc60d08c135e602a8d1298ef09f42be8c770ce1072e0ff82988387072c00b81c281530244034822f015135de15882bb01e935d60b682989ae7002c09f4d7184060a6233bc27d0cfa19da6b7c4050b2d35ae02282010395358e1ac83b306dd2e9e048845102e6358a1bcc3430c0e214a03dcba700f60de42b78d6a9adb0d6402683709ad70f141ce8c110a76181c60a4d238126348a6b4c7a90f6618e43d74d63828e00740534d618bee18ba68ac02f1a29249e49389230c7224aa1bcc07b07860f141bc8ba70ade0e746838c549a9318344294d4790aa213c31c88509a7302ac2b2848c86f301ec1e38d6106f22d641cd860911b3129423043799ac60cec5d3807b06f205cc0aa8d4886f30d2c46c837907b602441ef80a70156008469c48d9869623646b4845102aa351a46cc091074a12342b283dd0155235e252898086f3114423c815511b20de446b4d69891a02442b280ad004233ca6b3c25701f5359614182329ac701ec1e28d611ac60e6c23084a518b5358e1e2860918b535863068d1c9abf13a40e34ba780f60eec5d38c05073a14ec1dd8c050c0e3022351c6a30af9357600f81c4974f01ec1e183bb073a2e9c6838c48974f01ec1e383bb073a2e9c6838b4a974f01ec1dd833b174e0cec10a834b069e183449d4d11843605646934ba78486086c693815902e62ebc1cd8d1080f72e9c6ae807b17f901f601083b080f7181c600400180fa000403d4d5d974e1824622860d174d356e060813e9ab3076c11944b78b2e12ec25b851885a709441694d578122017c05780a69aab14c429785969a4f02446934d53867606426a8c2150389353e1ac804706e135360ac81909a97071c13382989a930d2c6a3c2151161347e1118242974f2e9c68f4d45897e095c0e44d4382b2350611080969a7f047401880c101b934f601383b09a77046407b4d398abe0ec269bc5f305a534d61af8596974f2e9c19d8243073a14ec1108b449a670aec1a24d31892e1182697c0fb04ae06ca696c26701f534961cd8cdc974f2e9c68fcd1d17f92e9e5d3839d067634940ac8d1f0a76064424f8c449a530fc407d4ba7873a34b4697815902e60cec0488d29073a0e6c29d8243048a0b940c68c37174e086c12b813b19ba02f45be8d3115fa017c05780a89a6304640f88bd90092055407a4d2f8676349668e8d249a5b14ec5fe4d2b86860642694c4a31a41349e05580ad00be02ea692c09117fa090c122821b03d602b4008801f00be2bf40f88bd905ca095c10a81c09a47033422881469a430e6c2304d1f873a14ec61e4d1d873a14ea68dc5d10b9a124268cc3f119fd345e2e885cd0911345609d800500f1344e01780789a230b1409e4d0f808e022a686c0650715342e0f282329a13100c07b4d078c1a14ea682c25504a600aa681c1f10355340627e838a99ff00ec1b24cfd840604ac0454cfb83a6317267cc4a307b133de026837299eb0ebc2454cf38aba0ec2656c5cd065e32b2317c5cd0c5d33c6023837281d3093c07482b504dd33be0cc8c8299db14841d04ceb85fe0d2a674c5170875339e213849099cb0ca4671c2bd06990b2e12482ca8d7f1b0435f4ce1889605a409d4cdf85220d3266ec0c10275336e223813a99b30f1c02d80988027004c00d8cd7825a021a33cc6c10cf117662e185d899ab04142ce44d589aa165a669c18104bd33462e6847d0c5e0a4420e4ccf848e32d62cf8cb4999b1054245466d8b6a19b2665c327069932d62e182a319693326102828f069932fe0d182128b3b170c2ce8c670bae1a0665f86808cdb151430a46498c9219b212fc24704bd331e0388132998b0be41a54cb99972048a661c2f7069533061ef84aa997f1b0435546638d3e198a65ec09119770f7c05b466f84a217e416a464d84fa19bc32686ab0bad32e632386b284e7093c1394cb78a92085265ac5d704ba060633486ac82fb05f4148818099670ca41a6469b8d3e1a6a350c64d0d4215f2658c6190cad196632c86698d7219a2657c2850502024c048817a995b17e43174cab8c9a19bc13e46978d821a5a654c32918f9329e2de8270994b0e3c4d94ca38122006c009865b811602c2323c6470cb5318e1288c62994309442e685f90b2d09b6127826c84e3093c1384c9f84d2071a64ec5ed0c29326e096808a98c717e46314c9984260bd40e34c978a4214ea30cc6c10d0108de2f6862c846b08d414782368c2f06740f4434f8c32160430b42d184a20b421a5c34f05020d2a64ac3290c5d324e20a838899230a3c1a3440f8b92103a1c5c35b0715323e04880a8991b0d4c264804106cd322e22685969913016c643c2290135321622883b0990700e40d74c81808207c41c8805500f131fe2938223041131f615d834c98f7102c63cc57d0d0631de35c86a298eb148429c4c7384fa199c360866e98e304740c74c6f80b6026a636c201011131ae19a85ed18c931a61ce820898cf0f8c2054c658b9a11fc3174c63865e0b522b3c5cd0ace31860f2850482171074085843c98bf12bc266499f8b8e17244cf4c5d895e13da2e9c5c30ba5) (q (ReplayFast.packedGroup 6 0x2b8c0288dfd180604f40168bf906b610546498387003a03440ac8dff1b25034620a8451029a3614248402d805a2b8c0178a2d146203445b681a507222fc40eac04b02210696028807900ee01441e3809902c604840d24111876e04420d2cdfd078e31bc1bf809903a205940c386770d12102c345844308bd04f657180511bfa300c04a80b317360554223815d1bea04f436388090276364c04b8bf9018a0f3418c8415180e206420786870d8a324c036817b0c520b243128820805b00b45fc835b145a28c40d2805980ca324c60183cb02ce12642208dfd08e611d404e818f0322117c02c805706420a9c1f186770d1210320d2c02d17f22b8c0288dfd180610541c384fd1bb5047e0cc8e0e805b301402d83c7012a047c001802d005e00dc01d803915c62db45f88bc1025a36cc2018e05074a007407b81551c1e05340ac8098823f301402d83c7012a37d45cd8c6f013237f40ac816302ca300c22881a5023e2db40668d95008604b40a681d507722fc464283f101e60da425f84c9178238141008d19803e071a642c12d008603342288df701f6095c6428bc1099206640d84c85812a28bc5198e0504d600841168c0704b3355464241d5825a010c0388a2f145a28c4519836108060dcc07d85bd03aa10241bf838503ae0e64274867f04da0a6c65541d58872124428a82b7065e35fc687411f980a06946fa8b9b00b637f46018451078e02640ac809501aa055c0a3801d017a047c5f883f91b36037c26481191c0a2f0208fcc0501aa055c68c8c6f00b60d546fa8b9b1bfa300c22883c7013205640a380bd001e075400a81a500e205940b18a2d14620d841cc867f1956047c06e80df04b20fc45e084e906e5346604a80b7102906966fa8b9b00b637f46018451078e02640b2816302b231bc1aa8095145a28c457180b301a22db4066814d1c262fc41c88d190349384e161804b08060dcc2748bc103323832708c5070ad1382e16181971c19215e0978127053106961bf838100ee382c42b40d1812a02cc5718df51736016c6fe8c0308a20f1c04c815906aa28b406a811d02ae01d40a387fb017a0344099800f01ba17740d28cb5996a2072707c2c31c1b14841064e0b8d16075c0908e098cee1a22703c043193538160228e03816e021a700c06f053137fe1e684fd180d37f61e58df89a4b057469280989bf7030406f4df982ce02626fbc41107dd37d602d83c71be7057404c4df1845a0272642c093190937be02880769bdb047403b42c7858e0b2463b40d7833206ac06b800e8a0314041c64deb86a637426e4c3b71b9137a605e81469bcf324c6014de5864a0d1a6f1c52d0a56165a6f0c0f501ee16fc1364d9f8a4e06646cf4ddf88820f246e94ddd83d601e2684c04b1a11376e6c88c0689db0edc2764dcf8796373a6ecc0250389321e1e68c8689db13b46b64d8183e235e207fcd8104dd03e607f801501f1375e0f88d1288a7114c2cb4dd580aa00bc1c084f79af21a7c1b284af03a613dc2d386990cf613326e9c527074137461fc8cfe9b9f05a404c43e986b20dc41b783b109b613ac1f4844f0b2d37361fc80de9b97066463f4dc989c2353a26fcd01180d135626f84d49b8f301c2938dc29b8b0ccc3164dc386b60d4c6498c031b830f246cc4dbf899a1a443384c6998d231726c8c3cd1b2136f6296852b1b770ff420085969b73111c09f4db78882117a6dac4e3038936ce023811188060dba086c299021a0444015453f8c0e14fa6d8c53708c536be0cc82089b5b13f41c34dab8c0e14ea6d4c4230711369e20a83869b4b0e441b24da389d2353a26cc19f09b1368634786989b3f08b41044d9d888e04f2277c39f08c1137626e84ef0b2d366e1fc83689b3311041d04d9787e2117a6adc4471ab5365606681469b272b8c27dc0510131136626c84fb097936460288c869b1f00341d04d8d80d602b26c5c22101393626100808a9b0f12346c2c5f9065e0b4a69bc22918dd33860b48ce11133001404c4137980a08542908701115e226409b83a099fb1474114855899f701ac6804c6780d6029a62ec05101351b0604d800704111ae61108c6e8d5f0144354c22101350d9e01d836682171744085408f8776023a353c04319f91a962e38cfa8d47171c62e44f98b8e13e227ac5c709e913de2e384f686cb0d4c1b2436986a60da234fc35306cd102e2e4840a8d17172463345d58b8617522ebc5c30bad10362e4840c8c47171431146258b8a1892310c5c50c410e161aa838487070d541c1438186aa0e0212ec24704b90986123826086ff0d541bf467d84a234da328c67d0ca1199633e86648ce71abc339464f8d5e193a064c68b01911a1e34586868d231a7c348468f8d721a8a325c6b90c9519ee35c868e8ceb1ae433d405d8d8201722bec6a90af919ce352857c8ce31a9c2be427d8cea09f232ac67304f9194e338827c81931954064464b8ca6032202ec64b00b9193e327805c8ca3194402e4c6f878e31ba678c35919e108de2e6823699ef0d6467b4c958b9a32520a4c0930291051604981448297024c0a5414d812605321c3c35b070d029604880a4815b0244056462b8b9a18aa16ac25105a918b62e6862c828f024c0a343ef86ba0fba1b7c35906dd18c62e6863084df093c1374c618b9e3182282c5cf0a090e361ad838c87130d6c1c444bd86be) (ReplayFast.packedGroup 6 0x7ac10d8240945f06d402c8043034600b4597805f145e28cc5cd8155088e04b404586a71bc202f4065813b0d8a05640cc8c7f14612f060f58257035504de09b81b51b960e64603856b18092b8e28e85388733132463a4137836a28cc517802d165e016409b8bf117f2055c09a8355034601c40488111180a086403d88b3073219fc33c8ae2842f00b4597805900be28bc519816d02e2085c5b6c6c50232022a571c1990a42083410483a1063211141654111808e0d641db8d4f06de136c6de81111b7528b61fc845e8d8b07ec6b84151826204a414c413796da06d401c8b9b02a2030409b86c517e10fbe290853c826f030402c802d165e02445178a33008e04dc1db836f1aaa300c1f4cdbd07d106d60168b2f00b22f041f78ae3145a0334022805f06b60244015812d1926022c60181b5093211046cb80fa95c700b459783ef06b601645e0805f16da324c60184990882117c1f883f91bb62fc2516ca2d00b204b40168b2f00b22f04022805f1b1128b61f78b9b16da03040168b2f06b6016402f8d551bcd21be15a826e87df01645e08045005a2cbc02f83ef17e221bc516803b00b22f04022802d165e017c5b681571b3612fc100808b0232085c5718145028e02b422a832b05a532161b187aa95c7009405e81c704ae0372437c86f178128c60568231180d21be1f78bf110de0164022802d165e017c516c201193521be01d8b9b16da0304362c44707f2337422f818701bd1a4e11782310531192e0bb841b82f20a621f7cbf906aa0164022802d165e017c048835909da30141f7807b0836033401581971c1e14841d0843f088205340b98c0288370164022802d165e017c0ab8b6d006e376c1f884e91a9e0e94100808b0232085c6f480de87df13b45cd8155026e2db42018059005a2cbc02f812d19ee343c0dd80f8826f111c6ad8cdd0586056403d8136823f12646db411188aa0ec2068c23b120d0326067841b07dd0166571802d165e032402c8bf107222fe41ad811080b3032402c8ae3005a2cbc1ac80d117f204460358c930712300c2048499088204440ac84730792137a088c02d0d262cba068c02f005a2cbc02a80d10c962db4201804b019a0dbc1b98111074a12fc6028683042e047c0a64683823201cc697464b805e131608e81f100e9085e0ac8173031e126460140d180aa0d540178b9b02aa364c10b8b6d00960dcc25f80d1017a002c07e82570361085e02a8355023a03046a8807481930164571802f005a2cbc5168a3101922fc41b2869f191a0fdc1f984c5042e2fe41ad806b19260e246808c030812301c24c84411b860f24230852508e21a8430e86258d6e183a10bc05915c603246408bf0819300bc0168b2f01220d640648bf900d6324c1c48c0309321104362845f16da0fc4025811106de0dcc60283a5097e085c066802b032e382c0d8814d04ae056407d83118232063a10bcb9b02aa36ca064c1a3005e01546f6807716da0464201804b02220dcc60284bf09ca03240aa80cd01f609b415b843908120dfc0e7c39d0a71032610b88b280b32b8c017802d165e28bc5168a3114662f04312813510de2fc41a9864b0022007c027806b00ce01a45fc83911af201641b2869f1ba201dc0f583f707e612fc5b6811b0242071c0648267001e0a640e784b30622133434886548c972f044378bf115c6192c1c88bf91a02371a325cbc110de2fc41a9862515c600bc0168b2f012228bc51983651ba20fc45b680cd0092192c5fc835b19260e240158c030832067424c86830d2702ec6334683809203340ac8171031e0a6408c8d2c8c972f044378bf106a62b8c6e88b6d00921894066802f0d3e0d941f983f7026a00b45978091145a015403b811b00b203240078197005602ec36940c98192192c3498683099a12bc64240598a6a0162437cae30c4a13b4602804d005e13a467b837107e2100c1d2815716da047406f80bd0016383c0a546c581aa04740ab886f084e2382312cae3005a2cbc31284ed17e237fc0358bf907221b126ffc62509da2fc45cd844715c637fc1c88bf906b6324c1c48d0118061024603849902c20f242394dff8c4a13b45f8835302aa2e6c571802f06ca1c3c6e883f116da01246d98c0319261b145fc462595c600b45978dff17e238140358bf907221892702cc051c0a0e445fc8d01180e14746e14e0586a605545cd802f06ca18943878dd107e22fe45b68c93009236cc6014dff97362b8c0178d931bb713a467b4db3888e12640b08d5519ba063c05e8d3b16d9364e1f8840316da360e08e8dfa9aeb05842258cdc9aab0584225813a9aa3360c0074cff825e34b2642c38107060f0c20548098462349a362cae30d8a32045e046c59736111c0aa8ae3005e015403b811906a633fc1f88dd116da00b4597804901ee02ec00e80bd02760564053405995c600bc02a807702320d4c67f83f11ba22db434f802d165e28bc5198c05191a2f0402c80490812189406680fb04ce2024601817308a212440a686c5065e206603380690531202624c83c30882118429b83a08d8b00b459780bb014d18961a98dd116da30146468bc1009200bc02a8077023235e40f5869f097e33fc1f8815501ee00946a8447582e235d20d2cde3076101661bb807b06fd00b60168a2d14621ae45fc835b00b104f62d985dd04d903460cc800e805b))) (q (ReplayFast.packedGroup 6 0x10546d64169812a303c0b483cb013128ce02f8d5715e63a5a340c10314661a0420741819d8a06047204ecd819a0512765c5a904bd21be2df80ef10dd175615685d48bb30ab42ec4ec9857232ca763c5a504bd3b162cf825c9d870ac42dcc5b904d93afe2f382ca9d770ccc3184eb98c6e17843114eb786560b520b4cb3502d2303a756c5e1062e199c35f84990c4535ce1058207073e35ca753c3331c1d38c615985bd037609c209dce3102753a9619383489d2b0adc1374e318736026232fc6bf0cbd2bce1988e308ab729642ad8af31d4a2cf40578e9704363a52752c2211d2b30c4748c3430485363e21486ec9853010c66b4c2385f60d2a52ccc231852156c57983c107762cf452c8c1a98533ac46114bcf84820a941214b7583e209122adc55b17ea2dd4618833d1d4d2dd66118b751d2a2cf25bacc231d1a30a40478eac8ab7156c5ba8c31174312941a18e6294af0f146e9455b8ab6295c0f581f1179e09a40248d8f18522e842238e91167a3a946178c7f0a4e00340cb83a1038e0f142838e4b18353a9675d8eac9d2301443548d9107823ae46174ba198522e840a78e9108a22cf46ca822102b239126c7c4411d1a308c2b78c2f18fe149c1e48d8e94af0904122821b04263a94110826900922cf403580ad02b23adc5d0814f019a38ec52b80fc9d6f00bc223813b017a001475b80748b57097c2d585a508c53ade08c80fb07e2062c22f455b8ab63adc75f8ea59836023c6118ea504813afe75b843f0482086c1108ebf16793ade0f88bcf04d2012475b4ebf80d6386c05681591d7e04ec0058c7f1d8333ec6174ebf80e22e84748814f01763af624c8a5387be22da2adca53179e09a40248eb70482086c1108223167a30bc0488ebb18360d6c70d806b1d7a0ec42ad838a9d7b0f741dc4ebb811e3ae62b78c229d6f07ac0e08197003e31fc617856f1a02308c0478c1a94af04640178075009e01546d48c1a94a700bc06a82d714ae294c0f8824103323784122821f043a06ac14e85a904be199c655805380a6046c03a4eb584c607fc0e04eb387821aa274ac3c11d2a0f5a758c4a307ad3abe1d685689d5b137c60d4eab8aca15ca754c2b90699388e2938e229d4f090c752c2230ade30ba74dc2bf0409296652c80af18463a6c1eb83bd1c7230a252cc06b14aa296470d8c6706620e241c5841903ca0a640a8820301193a8e29385569d430194044416380ae058c04c4e9f825a02326aec0111ab93a761e283809d37127474ccbf118513a5e02f8c8e9d2b12846184e9384d20702748cba118523a3e0a78d229d1b12541de83d69d170efc1de8c2a9d131834743c51d0a753a16124831b0ced3a0e0e984f9895e13e2740c2fd069d05960b284fa9cff0efc1eb4d3d812611541678d3c9adb0ecc6b645258a3a14946df413f858a04fc0058e0c9cfb12a41f04e7b893211046bd4e7987660db264dc441093237f40b3804f19350e0602a83809cef17d470a4e75899214e2739c1eb048139be7378b91172a39c63038d1c9cdf39bc2b88b869cdf0eec5bf83c1163601ac1e783bd09b62e0c1df8b8c9c030414345450180de1402036c06d1c0139b604282bf026539ae35a85d69cd3129c24f8c488217042c2194e6780aa0e4403b4e65804a005c07d4e63823a0652730c4af18ed397e03583889cbb175c33d86ac9a7b34f40a543d3872a0f4a72dc0111a3139661df83d49caf012407d8e55804a071a729c3c107a539462db86149c9f11fc076c3350c61039607680e50055393645788ad05b222c2725c06b0715391e0778e469c930f0404d4ce187963382087c10f0055391e2df82709c8b014404b4e438c9215f2720c59f146538fe2d2860e9c7b00ec1b24e3b809203d21b3c35306cd35fe6bf808a9c730d6c5f88c9300d602c271bc539097e0dca71ac159091538ce19882329c63021c04481db02a10dfe02d837e9c5f111c66e4e2d871e37b2095c12b1c57099407a4db180aa0dfa338c35300760fe41d08db106d11966331867084c3098432c81229c53074c0fa4e278a220712712c451029117c60158d0503be0a622f7c5ef0be20ec2190c3210c41388e111820a9c43167c2eb4e1f8bd20b2a70ec2f70691386e0358c8e9c3317843104e178666159411b4e1599e618b2709c3b31a9d383e2f6862e9a630db41b7850700220e2a33ac4411a61198633a86609c17171c63d4da199ea122419a862c8d4b36843524c7b80aa110463d466b8cc619aa10bc2171b2938161dd8dec9bff111c22f4ded89460f4a6f4c0551bcf00bc6f64de1833206ba6e8c3cb02ce02726e3c221190e370e0038c029b6700740454d9788a2060a691c1731a45364e08c80fa9ae305dc0534d5b800a01d26a8c44f089a04da69dc04109920da2697c419071134b601a83651a5a01da63dc445088600d41c8837f00ee040c63d4d2d87e234ea312c6a10c4931ee1b2869f06fe0e041fb84af18f5326e23984090711301e1108206980b0884601c52104112fe610081c697e3019426d4b9b80ca3402597c607094a1192519c2a30ba928c614a8232945f00fc0dac0550369137e03584db86b6324a197c5f9065e18b210bc32d029506d61c88dec826f136c275859680b31324571402d836a04dc0168b2f00b2017c0cc8c7f09bd04de02c8137008600b4597805f145e04b410b808b015a) (q (ReplayFast.packedGroup 6 0x149c111855694670d0c1224a23808a084a504c4a5067e0642501c09100be011468249f3989a2e246ba8bb293d300546ec49dd93ea26e408e800093b3013c6ee8d5c93ab053412a80d31bc526fe0ab8ef102a926b60338d709357111c23046c3815a194600e814c871b173c2e8806b0719193e2238441159d18861df83bb15fd15ee24a84a1161d15e61dd83bd15f515de0338177082e032c093811688ef173c1c64453878a36c213dcabf159a35d4581427988960e8206ec11d1bce001406e4275888e11045d6420d84aa09440a54207877e39ba02ec05d1dd615ac4f4405d8496083402e8c7f146615b4520405d80760d4c125824d00ba003c027820d0492083c6ab8c7f040e086c74b80ad02b209e40b9827515d626aa13cc27915d615b45114279935a26fc521849904760642106c20d1dd615ac547405d893a017413c8571016d09e66ab8c0113b2275451989dd029e203213bc01d014d09d66ab8a0282d703340a7804904d203f202ec57100b9020e22a845280bb020c0b58a81146601720b5c08305ae09dc02e8d571411017625f836706a6335c24e827b04f214d41ca838f0c9e017435d8657180209ec13a85790aee048c251816b032a0d0c3074277810612fc12382771826300450c89f304d2053c4564277897e12742bd827b049a15e413c82770492092c01d8353001e013c34f8395071e193c32886c30d1210347498c7f040e0e741cf8c09043602b40ac817314de11cc23b849b0c41020e041820d150328cc0164083841a355c6008a0913e6053c6918a810932110408f846107e21804041865d874a0ebc2a64083819a053c124824b1b2a05640c78191040e0464406823b01ee02ec04188a2841b09241258eb1073a08320b5c4a302d60e546908dec82d730046ab827b04ea09e413b83530946335c2308e2d0882193c02e865d0cae05ac091818e9de7006401481c09de303340a6426d8b7a09b20a0c30902820c3a777c26903853bb61df8eb09d5b18d475642618542098269cc0911a711a062cf86809c5b0eec7164b7180622dc2575c03315d50dfe1e3837e83030a8c0c04eb98b36175a095c043025534c61d98d309c3b0ac470e4317862e3ae2710c2a31c41387e18e8e1e9bef11346fb4ec382f20ccc0564e97815e3a5a723c2f91d8514be15a8e4689b314bc26c49e9893a27a2775c24904963ba6293820c9dcf219c42a864110d103fe07f81c29d270924125820c9c57041c0c14db9840202326cdc12f1c5529be6808a6e9aaf09341248db899af0934125803b001d300601d8c00992701247494c158076366a609c24b048e00e40d84c09897e092c123803b0362138c5114c0787f234ea600c24d048e0fe40704b71849a091c59ac11d01b92bae12582471a05290e1258247007206aa519c249048e0cec170449d8492092c6034169815e28ca04ec16915d612746048a4316e22fdc59a809d182a2e6c35c8c00813b1274604816915d6290c5b88bf7166a0f341148c6f013a30040b38c9297ef010c057805f19ad2f1e0578d571c663a5a521ca4317ee2f1a607c3c91825290e0b48aeb148630045cd8c1517e2303c1e48065093a30240228201011202bc59a8c1382ce37c2521c49d181205a45758a43015e304a521c16915d6290c1008bc71dce2fdc5b84ee782d22bac0218cd700be304e35c8b3497ef3b9c5fb849d18120fe469d857118253b9e0b48aeb093a30247098dc90ade12fc6098ae31829290e0b48aeb093a3024046812d14862fdc6e48ee3196b08640ab880c948705a4575808d025a2dc401b8a4302320fe46cd815701c6205c405842f035232d2768c1510115127624e8c011b870eec758449d82d22bac5cd8c15077e0f5c0b48aeb093a324e5f88c0e9913370c3544625809e136a0b4c16917ee189401683951912396460a4c8982d22fdc312802d072a37b41e083bb166a33ec6004a4788821182312c5711da205a45fb8353182614746c88b350c4a0e44600835b00d6324c6e08c0e8c4b3b44609816917ee14746c88b350a72131c29d8e3d02d22fdc1a98a43148e0fcc22d845d0c4a0f241e28c889da315bc60a4d3586ba34d2312c461074214dc25885e30c49322660784df180105a66448ed102d238e46004ed1981e3b4459a8ee587961aba768ced102d230047718cfb178e30540f88ee184460902768c02d1da205a460080711912137c05a4ed19d1a303a0b4c05502d2304c017808f18120ecc7718bc703e215bc03a8c1515c612fc1b8804b023a2dc2644cc89005a3b846008e8d181e136c20a806b1b5a3b4459a4ee19912023c0164c899dc230046448bc71dc713a46b64c89876615bc60a83c502d2304c28e8539097e32240f8824106e22cd410d8011191d3b861d981691a623b8428785071ada2f1c10c81f1104d3b861f08edf883e0e1a522c35508820f0c1d0416982d207545b84169948a05a46f48c00948b05a460083930ae230221f4c3b709c20dc20b4c571005a05a41f48a450022136c607844108be29261f88b9c948b0edc1ac8a49148a0dbc1f88dbd076210fc22f43e9876e29245228495181e136c00883e906dd2e761db84e106d905a6048801b01262cd45ce805109b605a276ec3f11bfd3b6e1e58c9a9db3011c1b7437f87220dfa76bc16707963b5624c8ed3888211ca768cd9118293b3e1e08dec9d8b) (ReplayFast.packedGroup 6 0xf46103819306ce12fc01d80bb07a22afc5bd8d7903d62e2474883430436323c008801f13b2071c426841b85ea0d2a1e8c07b040e064c1b380bb07a202ec054804f00ce106c0f581ff1a2627744de840b1012072a20dc04f097e379c00f8011038e093c6ae8067017602a406c8d271e66102e4de8475053205e413d43d1991e086c60180071bce036610d8e91161101ee0c982071bb22c1461b807b189e2c145458a8700760f146408e3d1d3a114c34f84af07c6169c2928f2c80f730dc6408be100aa00ec1a9854f1c7a0fc46bc80770d3e37540f581ef023212fc2d383c300f6317c1c183e30206102c3428691099a12cc00780d907a1064e10384730836064c49a849f0ae52b3e1a1819493e70d7c0cf802a893f04b402f80ad043631d4748846713e6127a49ac2071a55127e7488ace8327106c10384731cd215cc0ac8119032604b463a846713e624d20c9c49f0686064a4f9c20115322a5c60089f29cd3017c518841b08e6081c49a8c749813093c07d493582b2348456748758786302220dc20708e621d46958573025204c402f80ad014e086c118822f010a3a44734841b126939a65428a8302a1106e02f841a9a57017c056821b1d22017c51889349a473be45b24acf89922f9243ac473040e21d456785729a230d8c0714acf823205640c68343189a2a6454b8d23126b0e645f2441b95322a5c20d487580be28c4239820710ea24d402f8a3102ee05e4567839911ed2b3e02f8a311c0e0e645b2487580be28c4239820710ea24d61cc8bde91ef286c50f86c490eb05cc02f8a3102b20e647178b9684c7098c14c4473840e11cc62789351a4e23dc100887491ef086c103805f189e00ec7038b8511ee046429382090016373247bc20700be23dc627493580be24d408c88f6926b056468848f7946221d66e58be088e711cc43a820711ee2f8402f803b126a37840f58e0715022e1249ac363023d21d61038467151a2a2401d869f10ea04b45c28d75175e2b3c11789351a4d21d647b8be11a56349c10d8231042621d2695c467126b056449a4c138602086249acc511cd234aa47bca8d1512017c5188c13025a2ebc6ba8b8488e7081c624820708e623dc693821b048523de5468a8900be05640bb817302f21b145d78e071c5e2e1243ac8f710ea0614459823d126a06a470e89329a2311cc0c643d19e1a2e12103ccf9072a3c1410380bb07a201ac1c58e1b19f613cc10d8bd71d1a3c625ebc3bf0aad0f461038cf91e0a0e541c783d107ae0e746d58b0087a30e3c1ca8e32840f3c1410383d119f62fc47468bd7073a0efc73a8be697af3a345f883d7094e2f5c02c8be897af33ec5f88c5887a3081c0d18cf900be2fc478283951d1a33ec51881191a223bd462c420787a2081c7828cf9071e3a341cc8bd687a3081c67c838f1d1a017c51881191a223102103cf050732119c67c838f1e12081c7a98f491cfd081e02f8a31025a046467c838f1e0a00ec7848eb1073a0f44103853906c6063c06f815900163c9c6934f4786c614e2784c05f1e122f746a6c4a70686090c10d8d4d01593c2602f8a3102323d1c688c3431e1234441214f0599f20e3c1ca8f0515fa137c7a8ce8d16153c167ab8f051ea20efc7ab8f051ea2017c78f4f519d1a3d42782ccf9071e3d5c7828f549eaf33e41c78cfb1eaa0f447ab834318893d5e121821b1a9a349a691c05f18da348c5184f5587ae129c6224f5397b6137c5f34f5189be31527a7c2b105313d361de8c549e9738f41ea83d908ba34727a4c4a717b93d1e02f8a3118da29ec53f8d2298db01146364f458bba10ea7a1cacd072233ec5d24f41858a388a79fc2c30c020c2a79ec40504d603ea2abc51d0aad3cee20481591da53ce62238a2c9e2301ac7888e1a9e6f17442e6848e9e6b148c2924f3384c60852798c5cb08753cbe28e8dc09e5b0d4c63d83a09c77009471d4f2b8a3a0f141d043ff865218c203cc07700f204640f58e56819f0ffc0674f29800e013c6478f278436300a792c01f1dfd3c8e2088596819f033c6fb418183e20602790c19f09793c7e52084f307153c760f581c69e370fc472b4f1989be2c3278bc1c7004a03f278ac33b1a3d3c4e34d86b09e23290c0f2838a9e1f012477f4f0d84d2395a62fcc5f0d461a5c3464d93831e02f46c9441b8d2602b430b841a9b130c040e34a31808a3622148c29114613c2e0cb8c029e130d0c25381929e0f093c12981c69e0b0efc1dd8c429a5313cc52041fd83fa07dc14c421f817a34a210ec21d043e194a781c21b1df13c060a7814a9dff07140e3826904293bf60e38efb897e31d2092c1070531045e09280cb022d3be62908dae827f111c09f4ef7865608ca77ac3bf062d3bc62ac8391187201645ea4eeb87322b6232fc035023a03046e6427782e609dc0a6455995b2016458343178a3a088c29d85590aae09041218bcf062e197c7144e33894e2c026f6c21b1c35377628e83a09bb330dc1c88b049b63002c0704d7182f202b2691cd231a4e08c411781509a47080402f81790142185c0a84d218686127c0c84cd7829e03da0e5c1f90395304e1008c009813148413c4c0180be0114045820100be2b3c117861789fe185a567c13102a211d4404447386863142225c161089611ca547c0cd029e38ea540c3f9023d29be2288ef09487319c7198e1a9483)))) (q (q (ReplayFast.packedGroup 6 0x128c76e41399b863c0c77f83cf027202ec70d81a304aa09141a18a7a935f0eec1e78eff00f226bc7028a4a82733c0c0d183bb079e3bfc03c828904fe0944127805f1dea3a3452880ad02b205cc5028213192e04e43008f0b14553bd60488ef49dff3bfc7868e8d13ca3b146e189e09dff3bc477f4f0d84423bfe12184a3068627b4756c3c107ad36562d28ead04b90eee2b583bb1b2a3bc61118f0c877702442b58f1b079e0eec7584d958ad63a447768aac93f7083c18443d384462a6a1ddc3bf07760f4c53b8a5b00d6386c6ca80ba87a7128c7168a771e4a0f4c4e480651dfe047c54083f11de227ea792c3c1077a27ac0358efe9e370a2c144856b04653c3e0f88de09e1b08844f54f0b869a0c226b5c20f09c635aa46cc39511b13c261e08eb09e0b0cec3ad4f0186761c2a6cbc9c903e2289212ac9b303e2285a106c289051a094412a81451b2e08326afc253049e357a652c04b049e0954017840301f6046403b49af994a26bc1c98a4a994b0e546524eff89b62a6a13bc45104ed3bd602f8d949de3010c09689dc9dd703dc15a80fc9dd312ac21e42cf819a0b3c7804ea5802a053274ec49918993a4e2748e758096100c1b94e69891a107c2484e5382e602b26fbc45102e6122a069c0d31bed38ee161814c8d87066477c8e0d04360b0c3614e0b817a030c05f814d0d1e194c0ac82a5055606326ecc17314dd37561628b9e9b3303347804d9586b2011c6824d9382b233726a5c04702d134ae3ab81a90ec527e64fc89f705312a8e5508aa30531348e2e8843699ff041c0bf467d8cfa0b447264cc38b0614ca33ec8ad029622c433e82df1179317e76d8b0a9827114452384db02ea01b2604cd970295300618080fa979f057444cc89919b524ce03283889207240c0d4893296872d4c5cd8b4283c717c40f1829896cb169c1f98f34957f11142304a8f85863ba2545c6090ce92a1e1df8b52898b149c2624a6d9d8a2d5a46cc03b11b1291e2548ccc943b18242324a0b8882282a50cc15d19b52836096826a9417187423849dd84aa30224ecc14f1b2907061278253038126f60b980a689770d7c25d83b093770124783801f00ce352a4dbc24f1e9d24d60f581c291b30f046f784fb030e394a30bc0690c2d04e61628e0d001604e243ac61b1a8e18ec31e885e9047208c61d83911611208e1c783951601202621f814c8d83282c50682988d0b181c7434683803e005c04346598b1e18522f2c21b09e62f5a292c2690a4917066f58b888ab3110457245259c76324a266c06d09b513161e6822d0d81020e041814c89670f2c6cc449f8782322222dc45b074111ce1628d7288930584690440b8c0e23621e8cd5502c2364a18bc3f9158909ee021816884d709a4547426780be02bc63642078bb609ac20285c083ff095c0e041cb897e3c6a0c9c1f10001030624c8a46814b04b4518407b9906002c66d4079832601e405d8f1119f601e603d80c10326081c03c85591de232345ea8a19143a2f8c28e83c51e5901e6103819300f603040e5807918722b8c1118c7f097e0904003800b032e07ac0528f0f16f5029601d811d1bce0d8c06f4079840e064c03d80c1039602ec01d839100aa03641b38e3d03d612fc1f881ff00923bfc03c8197003e06dc13482671e4e0294416823b1d4a20c20ffc3910076015403b83530a423a4c0ff83811c160e820ffc3c5023a39ba0e5c1a306a626ec4db8af9160e14741e28f2b15c614ec2f284c70982088c520831704822f3c71484490cb106d62908daa81b30e446bc40c1832602ec05480c101b203540da82050536177415c82b30176084c41d8831105e167c2eb86ad0cd20cec12f41b581b2081c0c9807b018200ec05d81cb003a004402781b503fe0e445ea84c903e234ec03a83f10d0507fe033804f0022007401d80a91c7a323468980771a5a0fc450d8a1f023203ec60981ff014608c44118299030a0ac441841ff905a08ec66188308397081c0c9807b018202ec6478eeb0426086c41381f11d222f9206cc0c100f6081c0c980bb0152072c64780d91dd6084c10d82051a460afc08e87fe8397030401d807b040e013c0da81cb07222dec2628bd4839700ec6468077023a2d920dac20703263baa06cc03b0176323c77582130436209c69181f1036a2f52060c07b040e064c05d835307a2030406c849f072229b453481ff00ce072c118827a83ff29a453681ff0152029c647847504360cc47a18c030396002c2bb8d55186909ee693815902f230d46908c3a82ef012467f40d98182064c03d8efb08e503061e88207032601ec01d80bb018207ac0bb839116f6047403a804f01b105de0ff80bb015226f44dc81771a4e029c1188067039505de4dc89bd081611d40bb827a81830f44103819300f603041c88b7b023a12cc10d8e91187512ce6938159031a0d0c61d40d9823a323c10d85211806002c7a380de818300ec05d8abf01b2004400f8c75097e0d8c0e38b0904ae3a44070821b0182349c566815902e6348458140d981b2323a1e8c207032601ec05d835306ce12fc1e8847303d6127c7948d12893f07fc05d80a9137a26e457c849f00ce072c1188d2708ea05e45668875160509e61e18278893f26e44de80a9014e323c23a821b0662300c5668299001635542bb8b0288e7012405d8f250092323c77f821b1e15) (q (ReplayFast.packedGroup 6 0x1aac45f86bf0c660c743118ddf1c31038e01b80e29aa30d2c17a82f7101930261a58431181131b615a812d18da09c2604c2f505ee0be40ee470f8c7e18d44ab41f783ee228232ec325069917a61a582f905ea0bdc6a8865d056a15c41a68327064a01fc636852f0bd101fe05b807f015919761a582f905ea302444e865d0e1e0c9c2b88d4a98db08046ae8c6c9aa30ad409980ef06960be417a865d1812227417b8571069a02ec19385e91a97339c2554d378c7e207267ec3a3075a15321bac3b706e9334e03480a698130a3c387c2b506991c36386870f005527a640f88210c66207245ac8bd116a22fc45788ab1176228c2d1863306421aac2ea49b7855a07440fa48f18c7e18d447848f3840227a2476c3a50919239e193817e91cb18e447948b791d223ac31988ec914306740e2489f864e051244ec5cd065226da0bdc3250b9e07944db4145828a05ea40bc63312490516604814488df1834277446b902e11ac472846f11d911ae236846b11cd205e44f889d08d222822f4c81f1036117440b41dd916e22f422e88b483b307740ec43218bd21afc1118320999b15941194cb58d8a35fa64dc3a1013210fc71a4c7b92be258431e896483b307640154c118bea18aa25cc3531bbd06ce2df81c8835b0bfc1a74033806601d2001c1b3000606b20d0c4b90341302e2c0858d09e12ff61478281040906961ac8d5103492fee0ac8bf588a229bc4ec8d8697e72fec6d64bc582c2063a339c5290ce52dbe2288ccc92970ecc73e494998f6136a338c441079619c247ec231015916e615985b8837306e409e48fb8b3e334c72048f991f2252447d846f12a123e64a588f908d223f24a5c46b08da252a599c283052a11540994b318176386a573c0471513019404546178c7639aa0fcc1f90c2d081e273820684f30d5413c4a3f80923cf251ec3cd19f9085e0668216947701346af41179dea352a064c44d019101860308116947304e454442c784920b1a505c5f507610d966058c1116662fcc0168a3d147228ec0578ae7013a0d0c2528b75178a3b8c5fa836517fa137c72f855508120f245054365878a0d9251dcb3317e600b451f8a3b19362b9c5b7845517ea2ccc04e834b068612940c8884d02b20e445984b6f947628fc5f9802d1666326c5738b6f023a28ac04e4c9b84f605a40228cb498172fcc2b7802c9667302c5998bf3005a326c2aa84a9074a34dc1e383cd17fa304420a8da70ac2122269bcbf3005a0e946f68159148e2ff469b856f182137b627d8cd915ce2fc45fe4c9b8796059c64d8cd917f9302e5998ded0aaa059c6054ded97e600b473e8b331c721ae45fe4da9894a25c2690c1f1005e3036641800700e9302e690809c90df011c274820106e6070c4378d0e97e72fcc7848b3309be3a342aa4bfb88123b5a5f9cdc317f92f0e2748cf09663319c5fe4ae586aa3caa2b6c45f07e238da2aac55515ca2fcc023856d005a3ac4251839b073a117c1f88ed9076e38dc6054ae59e5a30342aa856d005a2e6c7168bfa946f019410084e91a1e36a46784a35823228c22f2c06518d915562f28b31012215546058ae50ada00b451b8a3517860e4c1ca8bfb17e60d6c1db8b9d1b7a0ec41f8843f1e4e117a5e1c56d005a2f0c7028bfa978715b401685e51662396467d8c0c8bcb02542f2856d016915562f2856d016a2b94016808f17f601ac6808e4b181a13cc1df851d1d0e39fc2aa863501391796572856d005a17945f98bc300f227dc5984bc395ca17945f9856d005a0e541ea83bf0ad630322f2cae50ada00b40478bfb1786302c2f28c0d1a0233ec0278eb3166117962b6802d011e2fec6c88b3100d6386c2f2838a97873ccc2768c0d178636440f882411bda2cc2799cd0118f700441f4436586aa00d41c883650d3e320463d83f307ee3cd41d04f29868602722b6cf2918163cb42b68c0c9e5b36dc04e4f29836a027222ac04b08a937c61e68df09e4f128404e4f25871e38f278dc6070c1a02726c4cd89038937162b28dc49e1b005400e80889e1706a477fc63517d1005e00f801701113bf630386749dbb29441194e6b8c6618e44c0436980760da222ac4031ac50b3e22a82ce991308846444e25801a31fa4dfc9bf1c4936fe1ad83b08223024c0884db784463a4268cc353088e0e82652c9bd02e609dc0348ef7015531de0b9848c8a6f0fc408f44b1896214dc2f18dbe98bb017c05644ef89de14f25fcc1011d0a39aa335c25d0cd607d2352c5c7095e1a92567c04904d20722084c1070212029a539c63310a529c643a886294ab0fcc63b4a51991e0cc40534a4b808a3464045447b88f60ec2515c4a5159d288609c8a4c94270ca419185fe8ffb01143fe407d812201f40564a0787823172502c0350d3d27e6129824f0092071a4fbc3c10d5d26be0f882408ffb094c12784e317f10eee24a8db682730f3c145828904fe0a341dd8eff012201e409c8a5506b23bd405d89c3135e3414026804b144208144fc813303e204743fe49af877604e477f83cf00f2295477a89c3009e01ac53983931bd232944fb413987760f3c77f807904a6093c09c89af1dea284c02282011df926be1e780bb07763bfc03c809104aa0d6c0358e1b0716341410d84f304822f5c67d8d97009a296a12ac3cf017604e477f8251135e370c50b8e8d14e209dc2748a0719ee) (ReplayFast.packedGroup 6 0x11c6b148bf91f622fa4aec48d0839256e2e88f30927b0e941f0412583b6049249cc22318fe0904496c1971e39245e68e83d6922b088412049138ba2173c1c348ff93462694320898291f723ec49d8633127123ee31d863712a922fe4ac893d0c82255a450cc0101ed227615882b9038d221e17e834a910b18441a54883841e2b3a440c2a311f506ce20384e7036521161b187a28ffb10c404546118c22184c69a46c183ae154c35145958cee1ad47104593864e060a2c8c451028d161e1ee83b089631684258453394a205fa281c06f0a060e2a1e9c4591d0d0e061348d6a86eb0ecc1b8433195e6029a064c3b700960dd406481a485bf091c18a8c7304a90a361948d6080ff01fc05d428b84d2012478b410d86620432092c331024909562d282df04b903fe15b85b301fe04f2129c5b31d2904562d982b704e1043e08a810e8473040c1f180db081a32c4091415581ee03ec134815483830e441c0409b88b22b9200dc7fd0ae2006c12a8aa11b6e2a9a00dc01b0ffa026c1ef828904aa0a2c1198e970a42341c0e08dab155a2b8c25f85910b0e185413f8289069a18b414582330b2a0a34128824f141e027455689cf06160c24111814f0426372c09989fd1ada256c08e8a61080e0d8c44141c184aa148400d87fd1a0e0a2414582331d2e04d429c853b1b5612fc3008aad0446273c120824303d607c419b8251049e0274513830b13f2054a04dc01b0512095414582330156056404d852104aa14ec66d8607001631fc556409b84aa006c144828b0466323c008828b14861484144823304fe0a341288c75097e026c11186c104ee29dc52283d28137094c127882d04823c74109401b803609543fe8571013627b44f3868513d5026e3fe82550ae2141c279892d0136228470981c1154208841e68ea2838309540e08a2514b613244ae41c184520f342ab409b8ffa09542b88533051209543fe8571051609fc1468d91154606d4556401b8ffa095400d89eb13da15c434289e68037095477881c104aa1ff400d89c9139e15c44e1851d0b25006e00d8119038209543fe8051048236446cb8ee314b600d46f7839114ee026c6d383cb1535006e0e082390035164e29d82430c6e28f211cc7fd0ae2095477882390a6727246e389c28473364412a8e911559006e12a801b066e3bc4121401b935227b412a89eb0ffa15c414485910c5a24b414582390b2621141c3838b0022006c778853311020f6c6df84791dbe27944ee861d13ae0474443488198f622740398887110218f4442489d922e244c31e8914908b26a44f682550ffa15c414485910c5a24b4145823913c23bc442283df18f60e444ef889d147607c445f4845935221144148073100107060e08d0d04aa23fc4b08dcb13b5258668689611b96285a4b0c2551de231ba4afc213105917562cc89b70c66199435a85d4838324b445080450382151c25f825512ba27ac57189e692bb095463a84c51541256e4ad895f12ca258c4b0829d1b2924b612a8ef11ce523fe4f586b914ed1ff612a81390ffa07ac7708a90916b152431987b08ffb04e43fe48a1808a3c1a34cc4af0d3219ec26847fd916a09541278a910ffa26e40f88a1b14762934450807909c62a5c0e1820f044600b419e8242914326e46c889e28ffb228406a88b504aa161c14582890b2a23fc4f1849f1dea1ff45268a1b080e0fe411982551522093c111892c91ff0a2c1448255012a08e45488229116a228406a85870b2a093c47f8dc90ffa29342038a1b07f224b6496895d0a8e06a44b348ff9b8e28e2450c8b504aa04e454889f511fe26e402189b3114202dc75048a193c608a445049b380be381a47fc1f1143627e425f84e315c628e245fc21311fd22d612a828b051209fc2b9813915222a5c11982231b9623fc50d820f068e00b419e8912915f1b8c354c63b0dbd127e03c8ef5149909562b5856f093e095224dc3bd09360f5a12aca3904aa1aa454b89e31ce23222354c6a9115e023c78489e0915f26a44d9805b115d22764ef8a3b13b51aa6680804f0d520ef41e0889c8d531aa464b860713d922be75989a8913b3b144f24255947233ec12a81b5152d127e2b5856f147222741008a3b093e01e4510449f840228ec5cd849f0e0208844f08e2d13bd127e24f8a6913c622ae1e38c88893f22ac24f89e0915738b463789de913b2e6c2b5856f027229a444e8ef50d72278a450ca6918de278a44eca3914360e6452647018442278a2f4c487066a044c317858f083913ae18f81011955069627581a488d70d741ac840683bb17fc69a408181020774718812d0102077415a81bb19910c862288d9885ef0a4c1a641dd83ba0d2c17a82f705ce0be415a865d1156228c45788bd11760d3419488bf0c660c8423545d9855a175a235c6ab0bb107761a582f505ee0be4218842f03b905ee0da8c2c81df17dc645408182f603bc15a813306960bd40bd80810b7e31b20fbc04503ed02061a582f502f603bc736852f056a04cc04088a1085a108c1f885e90232332c44e82f704ae123c071846b171606d45c74623815e01e20bdc34b05ea0bdc17382f9056a30246a886231cda14640bd8cb31169188e6a8834b056a09a431180851991188e1a58c0905ea0bdc17382f9056a188a35fc079016d188e45d88b9117a22bc38088a30b36179c15685d71966))) (q (ReplayFast.packedGroup 6 0xeac384414786f6051c279835b06b2307c2b78c33078a29021d0c3d31e550dee1ac8c2706b6370c60f415f8ac631820a3c35906b6307c1d58021113a231c5a081471746057c363871911960dec1d080ad0dfa058461684b5091a124c1ef8426896b0ccc23e8715030e06243728c7d0e15109e1eb8c2687431c641ac835b014217a4382871f1d5e154c619415f86b2226c4638b41113a29941ad8c1f14c20b5c1d1801906ba0084182830105e2057c1d0837d084e12d405083310dae2bdc0898393083a39f461344b586b2299453083ad07560d6c3b587750bd217fc7578d351866176c6e58ccf0ef9109e44e835b06b2307c1d0837d02be226c17d88c716820eb4010821b191e088c61985690bd215bc2b587a70176084c11d82010e8d0e860af889b05f60d644638b410dba1eb4050877b044608ec619874d0ade15ac05d82010425057e44d82f105f60c041828359113a231c5a081471746298c52f82d7004202b410d842702be1eb43c7879d0fe21cc419c83411d8e179c0ad86670c9232ac35e819b180638fa0afc359113a226c4638b41028e2e8c2138021015a086c180835b183e298c52f82d706fa0e84396815f0f11109e06a8152874322741ad8359183e0dec010889b118e2d04056821b05e20bec1808305028e2e8c5318a5f05ae0d4422383a1096a17ac0af8783030a062437484270f15057e121815b02be111c1a085ab0cce32ac0e982408bd71c9439487270e6a336c14e85a51d8e17ac0638e42828f226c1d58027028e0d6444d835b183e23245bc835d02b205cc0b68c2d083a0f0c46583010932047c769818f01b60df43c748cb8e320df438948c987560d741ad814f13b23a3c38c816d06fa107438948c786b60d6435c8c1e913b0d641ad8c1f113a1ae45a0489d913a084c1ac8c3106b6307c44d8efb118e2bdc1338e05184d231e1ac835b183e00a400c80551bce35e45bc81eb193d229e25f8538913b0d6444e88a58ad630ca44ec35911362274618820f1b962f4a44ec359113a2bdc532835b183e298400c88a5168238140b48c26914b0d641ad8c1f078a322244ec35906b6307c44d802f00aa36046f3807717a62de408c826b041e2e8c618844715c9226e44d85710429226e44d809d06760d2c05b86d09137226c04e802106960cec36880bb113a02b40ac818d023228c4108489d8042086c11e81eb1c0e055a44dc09d06963c02444c2b9199121b65ee839115bd20666228391162509ce2df827283f707ec0444757990a1e9216cc75b05b21d5a09dc00b000e04ea0d2c3b703490a161428cde8e13009c0a3c14705e20532375c3c300b637e209dc15d0275196e1108b3e824b0afc0924595864a34ca2c9c77f0c821df22c3c45118ed13ae23f84aa886f0c9c19280aa8753251c61188e28633172413e8687081d0a365058e1483072064056414580e61a0204fc6ff0e0e06a438b407d86520d3415c809f18fa05146518183051a32541ff85f50aca33cc03e80210032196a0c1c32912ca0d2c17d8c7d013e0d3415c82bd028a060c651831909020f7c21d431986320eb473b43198b0e008400c8319011616040588dc500f90c661ef8587004e006421e80f508d5060e194834d0506027c05d80b7030608cc62e41838aca349a0a2c09f07520e8c1d283a707ba21b4453409f86960bec1748329069a0a1465784370aba027c0a28593004e12142c380b6813f10dc2b08329069a32bc15e82b905360a140c18c7d06960bec17489650b9a027c275862f090a121c4cf87090dd615942b0824919e61c6438986e50e0a2294383810306321652384c32906960ba417d8c7d069a0a1415c8437013e13ac3178485195e0af4384871b19e51c2604f8329069a1734375c3dd0a9602ec51182b90506006c76846818b5206a433544eb8aba17dc313870902fd10de194834d057a31f41a582fb12ca0ffc3168e4f1136121c2c08027003210da0c1c89d09d60ca41a68caf05720a1463e834b05fa0bec17482d712ca1a042fb85f50dd6060c0bf809f0e13052c69e801507ba022c05d46eb89d60d2c17d82e90c4e1c2444d46818c5e18b4242847f090e1a0444486eb19e6152c65f8cce8d031a0446348c18d5a3882340c56108ce235446888cd119618fc340837d11912276194834d057a0d2c17d82e911a5226e2fa85f706520d34657889c89d70d2c17d82e909d63394469486d8aca22722c6c5c712cd13ae1948c7d0b1a18b42b08dc506960bf417d82e912ca0d3414d82b910da233c46385c3048e2354468889b119a2304452863f09d61aac720496783ae13aa467c3df114f349c05b458d86960ba419489650b1a0a8c15788888b1b17d42fb858d06960bec17482d7065225944d483df069a32f414182b912ce231c43688d11136229c0e9859f048e170c2eb8ccf0d5606a427588cf1182151c75549a986960bec17489a910da061c44d49a986960ba417d88cc914b074c0eb88a4934b0404742443781ea11ac21b49678ac214141ad889d8762161c2a5857289cf34d4273889c92cb0ac417a834692c7173c0f2829892c30edc1b749178c0e128448b48e7887a10d42ed8f228aeb129450e44d387660f82083c10711cd133e267857509a501060208de083f707ac0fd856f178e258448a8a33168125864b089151dc228cc5ad496180be188c76e8e9691f7) (q (ReplayFast.packedGroup 6 0x1fd4322863b0fc6393c3fc42d9811e15a432086371c9e1fda14dc08f0f621ebc319863f0f66393c3d4425f847e023c12f83590042084428b858d0eb61d942dc86450c761d843b48d8518d61d6405682d9122a2cb212fc23f011e097c10085710a920a6c05a86ca8537008414d425f840200842b8851704be0a6e05d8c8e84bf02d412f423f86960a6c1e9858d066e0d6410785930ad62f44111823e8b57332c056459385360ae41ac8021069a197419380ad0ad6372c48a8b3e8b1b144c67e43d385360ae41a682930512221214dc29b068f152439c429b811e0d7c1ad87510ad60d1c3a786330c7e1d4c3a483290c5a393c2fc87210e7e0924659828305360aec15885050dce1cf43a68e210d561634119873a868f0eb41d1850d0a220af42a6859307a60d1a2c9c2fb0dfd12d62cf84af096915a632086430fc114a637b86410dd912d6265867b118110d61998d5887a71d341ac8021064a0ca4193873b0ea63abc05685530cb50e861418c9086f71d4431b875286a317342f68d3484ab0a7412a42c7875a0b1676482b90cba15a212fc6e10dbe1904368421d8446196a0e4c5930edd07160e28750828f051c3f841c58e8219043a741478fde19043d641278f461efc32087c081bb0eb41d582bd14260d22062c0730df1023e1ac80c5028e2bdc0e28c3101ba023c2b88c26818b071406e8147018a00a41ad81c9162620646f48b93024e320416b8bed159e324c13485150f0a22043df41c9828e03142b880bb0d95071606e8147018a0d641a886cb017607142b783df18660e843b041c5828e031436580bb01ba07141c88127039212fc571856f162907260a3835b018a0d64014801906ba1d8c264836310da1d7c56781c903f716fc20341c5818a1d7206ec35b028e031436580bb01ba05a62b88c4481bb0d6c0a38b0106b2307c093803b018a00a400c8169097e13245ee8acf03922e0412b811d1a2203720b4c35b028e031436580bb15c615bc623414786b20d6c0a38c1f02d22f740e28399188907161ad81470ad615c46238eed187505a61ad814706b2307c0628127005200641008c93038a2e0425f8c14828f05a42b8814682d3051c00c8169043a0d6400c8021015e07ea10ec8ab0ade03145ad823504461d520b4caab154e05a435c8b5883270b146ce41479b8603141ac8c2715322a5c36586bf024e184467e84bf028e30545c44147818a0d6461386cb0d7e2a6454b81270c2233f401085131c0d049e062809d06963c12062c89b018a049c1ae83d30b560d6c1bd816d083a064c00c8021028e02bc36b80890da60df428786dc828f226c062821d07e2097c0c98147058e0e3c1fc8b88858f051c44d80c5043a0fc412f81931c5a170212fc3ab0032009c6cc814f05de03f210ec12711360f4c06285ab0326051c00c8f25023e313454e8a9f02d1049e093889b07a603142d58b0f023e226c1e980c50b56049c587837b02b2051c00c802707e20fe424c8ac7043a063a093c35d11360f4c06285ab06b60dec0b6841d0326051c01d8019004e023c1c88a2f1cce38f408c83f111422e2436983df086903160c983d3028e006406284b5024e0b1c71e80af07e2097c56a44b5818a064c25a8146858f03140c983d3028e006409386d284bf03140c981470076226c00c8027145e399c5b1821d82322282093ca11141e0e440b48ad4818b03141f881471c7a064c1e983a3088e117c2498127043a0f82093c14703263c941e9889b00f2083c093421d87220d441ad80af0ade15c458a8f2b1031049e5f2856b1b96314a062c19307a6051c0628029003200840138e2d02a61c4436383f9171202bc56383910e1903160c983d3028e00ec44d82d706a2006401380d51142046473382c706d21c44182830105f604b43e787870f4a274c4e889cd0b420a7412f84470dd2049c097866903121a4c66d8773018a0872163c019004e226c45081470076064c08c8e6707a60fcc1fb86e908ba04b40a383d3032600ec08c8e670dd2124c1d584990d7a345c2238d5701aa226c16b8351004227444e78127025e1a4c05681590c96367466d818d039a0d0400580c50672194c334825f058e14a4104823b0356325c56f820f16251a4e4e786928dd3111c08c83ab06a200840c78bc502b202b435e8d1b025a273c093812f0d271a4c52b8b148d7b04b45874193828e226c00c802706b6064c35e83f106c60fe45c088a1023204b45808d2117ba083c63a8c448d7b0d6c0a383d30076226c00c8369023e12fc62085ab1756111c2f5845f1702128c61d856f0ae2311c6228d3b17ba09a449c45eb9e7237ec0c38e2e8b5705cc1bd419386b633e461d814700761a7c25f8e3d07e229fc53d83d3113600a400c80271bd62e04450827b02322c04000819303d62f746c4828a884f00640108e0287a70d6c1e98b49084e30ec1e08a7f14f6051c44d801900423b3c25185ab179e208c6208bab06f605640b7817516da063a2d5c35b07a62d240a3889b0032009c0b3849919c2047c540818f17560fc45c0811919ad109e1e9835b169215bc2b88c471b8e31121e9c14711360f4c2138df519b205641bd84b59c5a2eca213c3d3028e38b45a743d38ae21ae41e9856f046a2d6c111877087a71ae40a38b590a42084c44d802900320e4455d82010ade14e411a8b5b097e088c6c4870486f7) (ReplayFast.packedGroup 6 0x1b7c1ef807e8b73023c32082d9030a1cca16cc08f0636097c23f82d90ade12aa2cfc33518c9164e04f87c70a22139e1b187dc886b0d1c3d987b10c6a1ea211fc23f1ad10f4e1348212863710d4320863b0ff10ba62e685ed003634d211fc23f0fca18ec3f0423f8c8a18f43fb409f863608fc17483d30f62027c1a783050eb5135601480190a22145c6c444cb86021d6a1ffc37d084a1f521c9c35f06b213c428a8ef286370ba404f808f0e160c6c38d83930c8618f438e871f074316b464e4393813e023c1ac839307421c721c9c3930e0e0c6c38d87150862009c00c842b01ee094c181870287271c5418d871b013e0eb41d1835900320d74013825707261b9407a83d30e3a0d3c2d684070c2a1c4469e80db13562d721e9c09f011e0d641d0c6070ab50e4e18d84310e350c6e174870b013e023c15486410c8a18ec38e87150e3e327463585b70dfa1c4436383df0956119c23e8cd50e250bae2d8846a85d30bac047834b05d2308c17e871d0e3618cc38f807d0d8d0ba6174865d0572057c04f82eb0696023c1ac802900323ad43b283a10ece18cc3b48dc518161462174c09f05d60d2c010831b191e02b4193834d050e0a0c15c82e90eca0e4c3b383a185fe1c0a1c9c01b011e0064010863f0ec20f7c76880ba85d30a1c00d83ad075600a400c82e905fa01f42ff84e704250c6e175834b011e0c6c61182fd0d8e02dc03e83df0b250c6e1ac8755043a15bc05b86ca85d70bac01082bd0cba323c28b850d0a22027c1ac802900320d2c6598eaf043a32643aa42eb857a1974286809f07560d641ae802106b60a14659834d1d5e0c9c2b980ad07be0874246895d0ee21c8c3c0877b0eee1dd4236837d183108de38e871b0c7e1c520dfc63f0ec103fe23f8cac813f15ac04f8235013e132c1c982370ad606fc07f808f06b208743b5877f0efa091c14f859f0c6618fc3c08777065218b41ff847d1c9e17e43ba87230eda041418d834d0b860d7c1ad82830a0a1dec0e9864c813f0f4c2b881bf01fe07ac00c8021013e0ba419182eb069a0aec04580bb1019027e2b581bf013e0c961928d650cb9027e1e981bf07260eb41d1801b0ad608dc265808f01fe16e41d0854d05f615c40f58021015a323c72780bb00e2027c38e871b0e0a175438f43a1875a0eac1ae802107420d34143828309aa08cc2ff8e4f015916e62b580210b260ca465982830466323c03e84a50ec1164e2c985b90fca18cc3f145b98c7218fc3fc45938fea1fdc31a87e089970f4c1c9801b037e0bd41588cfd07420d321e9c34b037d0e861d683ab06ba0a4c19483230bfe13521c9c2370ad6006c0df80ff03d60d7c1ac835b0a9215142dc8e471a56285430883a10a0a146211bc01b037e172c44285cb003608dc2ed8d34846f06fc28883ad0746153415e83ab01ba0ba411b428985120d3211bccb30bfd06fe07f823f037e1ebc15685c3011e17041e985350a92151c2b587b10f560a6c31f85990e521ea41c9815f1b8a3aec3d685f908fa074c25787930f4e132c124823687270d6401085930edd06fe0df85c1041e0b5c11f80ff0a92151c2b8850d0f621eac3d187ad03a60e4c3c183010e150e4e1ac835b053e16940d48bc917960e4c33545c1847e1d6a0dfc23f037e1d6a2dcc029003236d20dfc1bf042108de18d8691020a19520dfc23f0a921ec411b80ff0a6a023c0d181bf0f56133c34a86650b821dbc36885b90f5e18fc4db87a90cd301c432dc3df017516e628685b88b83057c2dcc23f046e06fc3d580ff034614d4267868d0d2e1eb4741867b0d5a1a5433285490f6216842b885b90b8217643d745c18f460e4c1be8e290f4e0aac6c745b9847e15243d8808f0c1200b20afc35f06b6057a11bc0ff03d608dc10845699baa00b2062c0c50f810d1e1a387f90c7a1f8a1a3c6430c6e1f9212fc5690fea19143f1423f8686023a11bc0290032138c0e340ff811e08dc12f823f068e03fc21585170b821d2207fc0ff0b7204f628b874481ff172c014824f0c2204f427185170a9203fa2dcc5170b960064013873d0b821d2421886e701f6036c19e85b88b8318f470b87528b730d645b589f10c210d1e12f82371c2e0d1c11f825f046e14d4047835f06b615ac2a48c610eca0aa431d87ed0fe616362cd84af1cba132a1a3c54504bd08fe11f83470eb50dee1578eb8868f152412fc237047e14d404783470b1a145c2b585130a1e049c0a3825f0f5e0f4c3d587b105363aec2d084af0c7e1ca423384cb0f521a3423e86190f4e0df4082840e84bf023c1a385170b1a0dec12f84358fee18dc3fa437b846e0d1c2b58434868f08dc11f8535011e0d7c1ad87410ea207141bd86430ace1d243a6856b0a22393c75d87430e961c84233847d0b4212bc3a384cb06fa04143468619081d08de11f808f06b2008411b87410e760d1c3a8837b0c861d242b58e4f0b250d1e11b83468b2702b410e43d38f5e22d43d9425f8c8218ec2a487f8846f08fc047825f046e1dbc1e9851703910f4e04783d30f02173400d861087a718ec28b877c846f097c11f808f07a608dc28b8592846f0d6401085cd046e1844056822113bd164e1ac85930f66006c2b5850f0c221eb42a98a5c846f15ac11b45938b2618ec2a487648b2715243b44237866a08da1e9c23f011e0d64010856b0a2e0874056829b05b2))))) (q (q (q (ReplayFast.packedGroup 6 0x37407480c5013e006c05c82b91d92143c32e834d0fee1fcc3c0832706460aac2e1859903ae1cdc3d085130cca16fc3c882a317f204f205cc0e901720512093c581080d02e665480190042022c0a3821b069607141ef81270171071636582fb0d8d051e1a581470eaa0bec382414799660a0c1948ccc828b03a4062834b0ed20bec38f413d885a1bea07bcd2b0e71037606e842b01d2031404f814501ee0ea433287d10f221454284842508621d4c3f987db0df60a7c09e414599ca03a2093c4eb0159041636d86d306c61b52079c4e70f8d037607480c501ba33941d440dd81d20af406e8cb30a22006c2e580e9018a027c1d683ab0cca1e442d882b103b9037607482bd0a22031404f80dd085e32cc33240dd81d20af406280f301ba32cc37d40f38a22006c2e5809f06be16042d8866511ce325206ec0e9057a1974288801b0b96031428b8d350a1a037416b810501e632cc3f6410599661d4a079c2a100e61a040e881d30ef503a606280ff013e0d7c1ae87b301d21e0c07985110a1a0b9c3d587ad0dda0a8408283630f4a16c465085170f261d0416e81d30289041607f87a281e7023c07f87af0c7e1ea407980ff011e1ebc31f87a901d21e0c2d280c50f66119c23e847f0f4e1ca40e286ed024e03fc3d782470546051c3c981050d0e1acc710410581fe1ebc08285c3018a1ecc207837d0f5a2fe42b081cc828f041407f87af0b86023c06287b306be0d742fc8ca1065e37142a785610392051c18f81d70caa09f434d86870d461a2c3d585bb0f49071607f80c50f66023c3d7863f0f5211f43d3847f0e52041423380e90f060a8c216859d0f4903ce66086d081d303fc11c87af0b321c2c047812701fe03cc07487a481e70d641ae80f303f503a607f87af011e093c06287b30b9a027c1af835d06c61eac2de85131a6a32840e287930bb21ac4331826f0dda132c074426f811e144c0e282b701fe1ebc15685c306b201cc5fc81f50e52068c14d856b181508e607f8239013e144413782db0f550b9e28887ab013e10bc16dc8450f4908e607f870a818b03fc04780c5047218cc3d7808f0c660d2c16d82fb0e350b6e04786330ec90ac6158832305ce0d22155c3ad07560a4c19181dc854b0c9c734425f851e0a0c1a642398ece03fc3d88c230e3903de215824f01ed04f6039837d04710316288825f0fd6186c04f83ab003200841ad87c106c61f3c09e850d0a2e10bc21087e30fe21d4404580c50fb21224234837d15f5097e288801b04be186c0478635054a1f7421580f7086214443c687bb08561f2400c8021004e0d6c37a80fb01b6143428b87e701161d2c03983ff15790a9604786350c3617141d5801900420d6c15282d9027a1f1c21784210de6145c3e984890a1a1d2404581030fbe01cc155837d03a63a0c4d88afb0d3a187c33b413d8036097c30d842b01ee10c4215878705b606a409e42db885610943e28511027a1bc4014801900420d6c0f58073038e022c56b837d0a1a1f2a16cc7b908561ed2152c08f0c6a006c12f82bd0c36027c1f883630f72143428b87bd0e8603dc3c282a5084a1eda152c1a9053e027c1b185a10bc20f8c16c8649054a097207bc5cb075a0eac00c8027086216cc69a85ff06460b9c70e80f704a50b6625785c50d3a15f4360824704921dc43c2879505ce3792152c2d70695097e30d80ff013e023c21a842b0f4a144442287aa81ff027c047833701fe186c31b8435063610ac28887c10f9e0d8c3f540ff81fe1fe404782a504be0cdc3fa82a905b21fac09387f5013e023c1b187cf1d721aac35a86970c320b6c7278735065e1e7c18a841f0fb10c562e181051d0a0736047835f06b60734282814703ae0df40e4840f08ce3aea16dc54f0aca15840e4814703ae1a8a16cc2d9011e0cdc15280ff0ff2141c0a3825f0fea0aa428981c5056e049c19985651b8a18c472785f908ce11f439a879f0fb20c54124837d020a0c6216cc08f066e0a9428981c50476072215bc1d303a2051c0af81c8854b144407f87eb013e0a943f187c106c610ac3e742a581fe1fac04f87c106c61f3c217818b0df109be2d8826e81ff023c1af835b0c860b6407f85470e2a0d1c2b38dc50a221f7c2c085f90fba145c3cc874905b60a940e987b90b2610bc37980730d021e2c137c2b701e609bc26a82708a8f03fc16c809f085614440af8665084a0ccc2b28dc51c9e18c42ef85f908ce10c428b859f0a8e0c5432687450f961bc43e285b90f2d19361b1874b0fce1bd43ea879b0b730a940e9810306fa092418c459f8e861ed43dd86ef0f6e1e543de82a503a6168c08185c907c609241898e6081ff0b6404f85b90c9a10ac28b80ff0a22199207fc09f084a03fc727859f0bbe14442a7866b0e861ed43dd87b70f2a15842d183e304921a3635287bc8cd719ac1b1877904761d2a335c77304761d12332c7c30fda0d8c3e8464d811e190c32645b985b2023c32185b90c9b1ddc28b823b0e9116e616c8021015a193428b85b88c9b32ec36945b98856027c2dc86d506c6144436d45b987be16e22eac76306c61d7a2dcc01900421ff405c45478e5e0d8c39545298f7a143c3a142d985b2023c19b86410b7214a4047864d04be0c6c1af835b0baa159c1998765013e008411a8d59014e0f7c03c85470a3117562ea825e8c9b097c18d85650bab) (q (ReplayFast.packedGroup 6 0x357443741e782b2336a0f1c2cd029907860d6845680330064146410d803204320ecc01903c5043e00c810e83af00640ec41d1803211ea0ddc0191405039600c80e48373006468241ad803217ba0afc0190be1048e00c8258820f0064679410580320ec2015c0190055040e217851881ff080407f80b71d3d03fe02f80a481ef02cc40640dd84960934007409f8b7e0acc138408f9266343470988fb0a16108c573408587ae0e6c22f407d8c6e18ec4324063856606ec1364029803207840f3802a804f00646b08a0b0c5d008603181e88033027c165807d01fe006474081ad198a07ec01340198b5a03fc64e808f01ee00a406e801900420f7c28b851103ae0214217842105d6022c06a81030fca1ecc0c586fa82070eac24485c5020a1e643d487d30de61d24124831d00e60a9c08181230cae32ac0e881d30eee057c3ef410586b618f43a086ed0f4e0adc0398afb0a1a0df43d64085810a075a07fc571005103de12885f30b9616b469a40f38b5a1852062c1391435021607981b90ead00a603e81070052152404240298b82041c03e8029075a0e8c675810480ff01fc1c7839515f501fe14f8c34805300a4083402780fa16b40eb8027055500a603e82cb0b5a01fc2e581d706be00a400c835d06b603fc2cb8611018a17cc28b85450a92071c72680f7005a0e3c5df40ff811e09fc1a1870a818b172c442402786b200641ae8027085e0a22042c0c519ca03fa03fc07f010906e631e866480ff01f40eb80dd00fe188c213842f0a220aaa03fc07d00fe06e412985170042381a0dcc07d0b96093c1d683a30c220416288854c80ff01f42e5824f020a184403f41058042094c0dc8e0680ff0bd407f407d80fe01f40628545020a041e35f80dc820b01fc03e80c50b6a151428982dd011e03741ef823f069e3a0417c8ef280ff01f406e83ab06b20d74013835b020a01fc08380af011e03142db8407025a0f7c11f843b06960a1417682ff113e2572083c07f020a01f406e83df06b20d74010808f018a08fc2db82db080e0bfc15880b10cba16aa03fc07f010b02ec06e407f84060414165807d03ae01fc1438293069a03742e78519010a174403885b706b20d74203808f01aa09ba03fc07d053601fc11f808e80ff0a6c16581050b6e0d7c1ae801b0b2e17cc03e80dd0756009c150842305460aec244814b020e197403f42a1820a0b2c2db835d06b2101c16580190042022c1008e47004e33ac07a429b80e2080c08282cb0b6e075c03e83ab06b20d740108407083e10b406a86a71c0e143c047826f069a0a94255426f85420a6c3fb86f70fae1fbc137810306fa12bc09186570d2e186427a861d081d0a6e2cd82a90c76175c3ed829b0df50a863d787a70dda040c1578cb906f5080e08282cb00fa1fa4101808e85371acc08186470245080e3f685b707560d641ae80210c7618e43d587dd053612ac20386a7199639a2082c07d018a023c150801b00fa199408281d701ba0d7c1ad863b0c721d5c07983df04be0a6c2b985050696146410182f70c210b2e03e80c48543075c03e8665020a0374047863901e60f7c2b586be85070a0c1c8838f16090a0e57e8395186d02e60428e9a80fb0b2c03e801b05060b6203ec2cb0172037403e82a10ecd0b6606e807d01721d9a150c0dd059601f400d81d705421752165c01b01fe0a8414181d705b20d8c165875e85b31d8c165c1cd05571c441b18716850716d41a841d780360a0c0eb82cb05b20aac07f42d983ae0a0c3d187b905d21efa165c7a30f721f0c31e808e85070a0c1a582fd0eb90b1e2f3831305950a0e05c87c083af075c16387bf01ba0f7c04780b90f820a0c3ae85490ae614642b087c30c76221c3d142c78e8603741ef84930a22109416c87bb0f6e169c1f180b90f820b1c2a4875c858f02e43e085cb00360d7c1ae85ad0b2e17cc3ca82490bbe14443dd85730a9e1434346429b8cb603720ebc1d70a2e1efa0ebc50f01ba0f7c00d80b90f820a0c3dd81d70f460ae41a582c7069a15cc149861083af166c05c87c1011e07ac29482a90c76175c3e186ab1c2e1a5c3b881d70d46153c3ae85490ae50a0e06e83df0a8a1afa082c2e70f99037614d8283020a1b5400d80dd0b6e0d4418a88af011d0a0e215828285cf1efc1b187e8820b0fc404f829b063e10c41738104863f0a6c18f842506460b9c1f88315013e023c36d866506c618ec3df4323853603741ae835b0bda3342173c315011e1aa406e85b505cd0c7e1f8828308710c6e1818cb68633172c69142e98c8a023a14dc29b011d0b761af83590a8a13c214dc29b05d21b4416e86d885d303742d682e90db10c5614d86d085d30a6c36880dd0c7a0b9e17486e285bb191436f42db8ae20d3a15bc7a708d21eca158c019004e35da144c0f5080d09fe13f8288855716b41a842a381d616dc23542a18b6e0d4214fc39116050a6e06e88870d950a0e04f8511020909f6089841c84df0abc15387ae848f0cc464740ff81fe02e43d840c5817203143fc4239875e368211bc333199907ee2d7839283f300d473341dd86aa295a077c5cd01dd07361828cb6839308bc0fc40b98c0202e20e2c24d1c1506fe16b867c828f01a44dd4145840223da09ec031166903a61d789d481bb1b8405cc0e9011e037405c81bf0ec903a6074808f01ba02e461182368173) (ReplayFast.packedGroup 6 0x2d4008804b137a029c55e8d93159508a62518eb1045204e41e780bb076e140c72585631c350ede26d8011016b3ac41ce839b0ada02d2114c4a3027208a41eb83bf077a3c643104229827208a2169c48d089a113c1db40d181a224ba157cddb09b236ea09cc139062a02d46e189171e122d2209cc13905a613a41578cf685a70f3c05a8139062a02ec6e183bb0436349c647815900223ac40da82d3073a2e042018e368777370c4d7891717b90c5605a83d9062a3c2448b8e8d16a90c5605a813909b6004475884a307360e742b6421d80e61fea09cc0b500de0c4c09c806f043a3c24149421d9dda3b1410e413980de0c5426f813886431a6427c4315816a0f3c1f3821b16610c4e6e18917183d0a4e7468b3a843b3c2459f413999f60a4a05ac0b502720874273413980de370c05a821d18360c4c0268eed188629d409c84d909d2376c1b88403074a36ec5be83bb187a189c16981591cd10c4e10e806f1b8602d45ec81f11dda310c60d83cf042633bc17b84bf095e39d45be80bb023a02a44138e9b0ffd087610e8b9d055f0fc42518084843b02d40378dc30ad63bb460e40d788a2041205ac21d016a035c588821d016a3b147a840d7843a02d406b8528843b02d406b856b043a109c2bd83d6843b15ac4a4821c84530f5c73f83c1157108760378aaf15ea08a4756849509ea2bc206bc06b016a0c8418a8d01162103460688936816b0f3c03783d9016a0c4c10e80d7079e376c27483d51b5a3b1427e84210846107c1c782af10bd0f561e7857281af0c4c1e783d9016a087410986c913ee2ca40f88cef097e39d46e58b1916ae340402780d68627087427681d5079e01bc1ec80b50ad608d41f484e1173a004426d83d50626115c25042af90b6201442e82af0b19115e110856b0446115a250c8471052027c28785171082212425a884a862708d40f8807309423a3418944a1908e2004267852f085e19ec42088c110950f5621383d487b301ac1e780bb1a023c4210ec06f07b208744fb8b3c843b01bc1ec83cf0ad6128405a821d046a0efc36786cd1ba620b421f85430a960412250c21d140e2cfa1ecc06f07b20c5476043d98ad601bc18a83d905273a2c14943d98ad602540378394862b0efc18a429385260f5a1cac4df167d01be784806e85532cbc58a406f85520f3c03c839500de2ad42818ab706a61104676406f85520e541e780791b862ac40378ec515710e5646c8531055201bc1ca83cf00f214b21cac3cf00f20e541ec849509422d52298c3951e9514b66e18a6d095d01be15483cf00f201bc1df83d70a5a08a46f88189048514b62538aba8a53131455b44d58676090a154c56b0a520aa477684d4855315ac294852d0a620aa458a4531879e15ac294852d017605646338ab907822f3c0b38ad309222c32296c5290a5a15ec73f452d877e34a46d34529872a33e2190c3cf017615ac788406f872a3962036c4db00de004400e89130642053c1668d9b00d9140e1e083bd156913d63128e4889e305645b744eb9b862bb2273cdc315f913761df8f4c87cf0f9c5eb43b7809a13741b84137876e14b46de813689ab370c57f44cb82ba38ba23dc5fb08f50b4e2518c7085a30b4c2fd82d0895f2d1c2b58b44893701ac20c841505b9124626d841508a20074248847d865e053223dc5fd020911de6a280e0842f085c4ec425980be05cc6ec82d904b23172235c451137d109e1de842688af2d4c24d8b5a888b12fc29f4435869e0b3c30a442787822a1a1f3c4f31c950f8e02283e2842f085c715826a87c70804544410f887a10ec1f3810e87770f8c1dd43599cbe3cec6c643079e7e082a102c30706b1075e0eb8204884b38946e0440f83e233ba06bc0d7006510361e58c8887ff14bc04f808a87db0f246ee43e387e2376a1d8c1eb1b110ebe608862b0bee04121d6cc7908190c560358f1e85a30c54168809302090ace22282b2875300541d441e9840207a218cc31911cd00fe01f85ea82ab01240aa40d7807a035a16fc29d05bd03be79080ee87571a2c4d2868887530fb408743a3932a264c3198990821f043c20e438f894a0e3a18ec065063a140c7684393924e18d431f8928871f128c74e435f9a8e21d4538864510cd0d7640f881b0c86204a1adcd37103d01b60368d2f05310d66726802c86a3204c40e863b104101f6773807d14e621421a4c927102e24821a3c335004d0cfe45b833191e22394477432382e223f218fc8ff0c2e268431b897e863b174423b43158bfa0b4a189c221164d0bb6176891885f30cd470742f78332088463442ed924618dc49242eb8c12282419f81591c760b8a174ce431d950b9e2238d14853701446fc41a5834a0a6a16ec533014d0b6e0328c2885b3010c0ec42cb82ce0f2c6c542b780720da40d883f11acd0ace252860308c1072602f8201008a072476842b184160b0c75242ab823228aa154c343094a0642093c58f024d076604980cd0055060e0ec8182854b27cc151c0290a0907a627481e885433b74647429f802a395209bc13706d90a6e1db8d4e85271254615428d8c1e19cc35d4289858602f4404427f82ba064a138c34b03f62132137c20f1ddd09b62278531020909660ce8ef684a70b0c041424b825a03340a78d0884932f3403c8b26848f017c123423f8446300a101c0151b6507ee19d8f2883d3))) (q (ReplayFast.packedGroup 6 0x167c2b5854d0af2004c004840300960254066810f02b203dc016860d1cea135c27284bf010611bc161818905c503de066814f1d9a03f417780f6821f015c03185430ad6153427d839b08161512031c10f00af00242b5801300ae018c0b383cb1dca22642134063819a059c7728441093215b46bd802d029e0c44684405780ae059c76d8ce10ba9015e0098009080633c4096804b019a092c07d80630246381a004c0090ad617e42a6400980ae15ac772856d17e6002202bc057021f15ac2a68013021e0fc42fb410f8ad6153477d8cf080af15ac76d80090dd61582004c6eb023e1264220816707960f5c2ce858d1bfa0fec1fa84610012015c30284b31daa147c1d640138ade043c009817b0ad615b40288dfd1d8a15320bdc0131d8a05ea0bec17d07160a0a0bdc0131a0217e4091c04f1bf9043e5cd801280ff15ac52c40138ade004a00bcd490139004e2b5801302f6156a009c56f002615ac27f8560802715bc00b856b00fe025405b80130772048c0678c810ace06d41db40cf8b8615b2009c56b025a03fc74f86830026143c28985170772074413685170a26143c067801b097a043c4ad831883a315ac2ae855f042620b43ff8837107e20ec41c837b1e261b02087c26d019e15ac00d8105097a0b140e8847908721014728859700fa15f203fc095016e043c1c784ab10b2016c6fe807e821f010c0968e9f0d06004c28b810e8be32c4c5458b0a841b053c10645c3836a0efa091c0cf0be2169451c81230b8517c635c84fe8bb30fc41b44207894a14b2091c20702450c666b78318840f10140b5834f040d16ce1a7834b03f6027430383df1301043e255810e850712ac1c78824818312c406040178ad60a0c2ad8017050615bc762817b915614c200bc01705063b940bd42838ade16cc00b85d90a8e3b1403882831bd5176600b85b31dca15322d9c56f0b663b142ec88ab07ad17662b780170b66014476285d91bcd177e0058c048bb308840388e91104516ce2b7801700a216cc6fe84f88b6719c41fc85f6802f005c2f8856f0d720f5200bc0170ab617c400b88ab036a307a00bc56f0be2005c35c83d6802f17c42ec801709ff06d41e0401799b2056404a8c6f0b66086c02d8dfd0bf2005c0da85de802f1afc00b820107f22cbc69d83b6802f114468d808d1e1a005c09881290b22053427f8299059a055a2fcc1b50a8917de597854489ff13fc01045f39db62f322f8c56f0be1125e2208a2d092e2c4a2f8cb9b0ada32241e58ec50a8516162c286588a4b083c29241e183c2041214dc3cb05362bfa2f7c11f187d17ae35c8ba88bcf0fc447d45e587be236c462823b115117860ae81671769177e2268df50781176635c85608bab33641f4433f93d20f7c19f45d18d7214c22e7ca2b16250e2e0ae838a8b8b08d44af45c38ac237d425145c1900e0f7c44845bf88a2361c53744919b960eea10bc14f042d0ea676284908047008c1d441c9837607222dec3f9007d16ee0d686148b730cec11e438b82ce115a102c38b1dbe00446b1406f80de081213ac06f04e915a60378568893f01bc24f45b380de1c020a2c06f028916be0378a928b5701bc62745a580de2a32016c06f0059167e0378a828b3b01bc535459980de2a5a2c9c06f152116360378a668afb01bc54c457b80de2a522bcc06f150915b60378b048acf01bc5f0456180de30da2a6c06f1891152e0378c508a8f01bc5c2439780de0e5a2a2c06f1899150e0378b028a6701bc577453180de305a297c06f184114b60378c268a5301bc59c450b80de2dca281c06f149d13e60378b8289eb01bc5c344eb80de2e22273c06f184913760378c4a89b301bc58344cf80de314a25ac06f173d12be0378b5e894f01bc58f44a380de2eba250c06f176112560378b9688af01bc5d6444d80de2eca213c06f15990fa60378ba487cf01bc61c43d980de30d21ebc06f16f50f560378af8879f01bc5ea43c180de30ea1dfc06f16110ef60378bca877701bc5ef43b780de2f921cac06f15b10c560378be2862701bc50f429380de2c5a124c06f1699073e0378b24827301bc55940b580de2d2a042cb4f00df01bc0e7805f010a381c05a850f1c9502d609c856b039e01bc6e18eed00be353462340859d1a09240378eed027215ac5f880b5094602145c64249816a128c77681390ad6370c5bf808587f2021205aceed016a04e42b58f091b8630741ca8312839f3bb478483cf027215ac29a80b500de2cfc71684af17e22d4c5408b1b016e0b6a0b7cef70299018620b816f00c104ae0958cb482733c2403783cf039e01e409c8dc3168a2fc47468b50839f02d409c806f1b86306c7468e98827302d403783cf1e1204e403c8dc30d7e3a340e785e517e2092402c8b42839f04e41e786bf1b8601bc03c8f09039e2c8c6dc811916920d0c2538194839f13240e78eb0827301bc784813900be02d41498bf11a020c4e7458eb0852702d418941399b8601bc05a8b3717e20a4a05ac31500de04e42b58f091b8602d45a2805f1a9a3112169c8ed05a50c560378b9b027301bc6e48dc31dda04e405a8c42827301bc6e48139016a13747584229959e142c64940b59d620e6c1ce84a3016904e65f8806e816b01bc023856c80df01bc09c80b5062a13aa05ac1391b8608a471981391b863ac41e08229156215e41cd83cf0176) (q (ReplayFast.packedGroup 6 0x7400880c900da00b404c860d088e37cc231839d06c614f2036c0090026034c2d5805b00c613d42c9806d014a128204cc0990941034e004801300b6136403184f50772002426d801f09c6220c016822104fe391408884a0819300bc71e807707e204646eb80fb062a09a4138406580c6002403280d309ea07542d580a580ae133a032c00900c613d4201804b002615ec2c9805b012601941f380c9082a01b42d5838706e600b43068509097e13bc249843280cb002400984d900b6018c27a83c709f6056422889d9005a0334032409988a2019617584ce80271ae4262806501320d84009806316fe2fc476d8b8c80cb019404c83610026025409d80b705b61ae41e78d9f07cd025e2ec80fa80cb04dc03280a5012e15c404c83610026018c09e413781320d840098063026e04ec09ec4c509e904ee2b88096826f04dc04c84c506c2004c35c8bff0442135209bc381012f131404c836100260b2c04b822d18a9025e04c83610026025c09b813b031e2f6c052804f027a2ea40ae8d40827b025c09d813701320d84009818f17b60294027813d1a86059a0c7c09906c2004c04b8137027a37d466c815911562fac5dc8167825a12a413585be827b03fc18a413b813204dc1b08013012e04b45f883e31db62f9a09bc09906c2004c09b84c90d72310c5f88edb18a904de09b8041013104de0f58097025a010c04c820303320ada04bc099098a0d840098063012d02662628009013204dc26e8bf10d720f9a09bc1371b92002404c8c2b17e21ae460e41378012026409b8c2b185e2fc44558c1c826f00240318455012f39bc04b4099813200240318137181e13d209bc095013202dc09b8095016e0b6c2e84137825a010c20183730a26023204cc46700b602640048063023e0fc447d8c0f16ed026660784550012059c66c8edb1839023e134802c80b7131402d8009011e026204bcc891721023e02d8009011e3b9426e408f80b601446fe805b0012023c17b8be6811f00240f68009011e04dc1f7408f80b600240478c2b0092025c5da80cd00a2025409d8d2d029e02c4138413b819a02541b1813708c60e6c21f84fb02b2085c0a6855505860b8c0c48464812f016c00480511b9e111c04b83f108c615c462a81378c0e316204bc05b001201446e7808f185604d404b8be70bc213ec09d839d03da132469d8c8d190614f4039845d031d025e09b813500a2178450c8097017a055408c813c826f00bc028813500ea04640aa80bd1431023e02d8009011d034e250845516c1023e028808f0133018c73786ae811f11546fe84dc80b7002458683cb1bf2016c76d8afe80c7081403180d30012023c154829b1b4e136c008809915ea0ecc283837081330a6c03180d309b6013c69284a90552081404783cd026e02642788ac885370aa4102808f053604dc6078af0853708140698009011e0a6a154c2b3040a034c004808f0552317c6e3829a855300241a982b3040a018c069808f082a12a426d804f1a4a0aa41e680991936056428e8b6f15a10aa606a8b11062e0aa2159c57100c50a6e76d8b0c84570ed40588e7c840b018c2b880091dca08141158d91045b06d462c422b80c6034c04a808f01620474028803700ea12a449e822c840b002408e8051006e3b9403a80d300c608141d2822b045b291c0ac813d012d08ae6c88c54840b018c04a808f01623b9408e8e7d1456315a047c00901a62fc41028063011e3b6c26283f917ce34ec0f6c57118a9023e03180d317e2023c10281ed1b3e17ca102c0d300c615c45cd83e3023213145f881ed040a31542ef80d6840b3b6c06941ed81a6018c0478edb185504de03180d3012a04dc04780b0826f0ecc1f08d31040a107c283838900220dd206bc0371b99034e262822b012600240f68063012a1ae460e8a7914ee0ecc116894b01a6035c058851b026e384c4538c42845b30fc2f785e7053508ae2628009099617aa0f6c221098a0d840098c6f1d22311a031c4c50012018c26c86b907ce2fc416584dc838b109c5f884568353171c2e483850b39018e0288063001200dc6c884e7145e04741f38dfd09ba349403a84a107520564722813d84760632088c1590751018e03184ed022204f41c581a900b60444031804712c20fc46cf83cf17e2047c1dd41a9990e044609e80630012164c2bd84d909960444250413d8012014409e811d1b220c540f88032827b13b4031c00900c616ac09e8d910ad904f600485ab045a3744637854d17e21582031cdc70012132c250806309b23b9426e8451023a00dc02880750b5e14841ea83f107f631d425f8cf7062a36bc0f681990352130c267822b1c1a04f415982c303890f5600483d480c7002426584a10012018c20684dc80c7002401b8bf107ce0d541e3805b19b2056403183151bb60fc41eacb2f099d034e1fe80d287730bdc18a43ad8026139a1c5cd9f07290dee0048b108633124426e43119b120522162cc6707a90a26178827702a50a0e6e583ce84db372c24a424b94b23a2427341d184462b8c1208c7f097e24b20c1c091030505f624a83cf02f7111c0ee4123801631fa087c3c9088238946e940f789c623ca041c3430676183a031c19919da003c1448e0c801315bc35c856b0012018c762856080c71ae40da80091d8a0f0202bc447081500262b7809500c602cc0be805700c6) (ReplayFast.packedGroup 6 0x23c0708533005e03d427380a307e205f402d8d83017a002c25a811f0a5e11440b98a8f0299023e285807f077a039401680e101ea028c1f880bb011e20340a784b5040e37fa047c049041e023c52c40e581ea139c0be824b0a6a04440c78e230586376409040e181ea01fc1de80a301c2142c0c9817d008a017c27380910a4e088c104819700560394073808f14b205dc0f585248327028401640e180fe0ef407a84e70146064c29a811101c2135401640e18a6a0fc41078111006e01142938177041207ac005819701c1064e01b807f077a011407a84e701460fc452c81d118fe033e12b8db080ff068c05183f1019e01fc597852c831f0b5c25a85691ae503d607a807e82ef04440bb823c822301fc11184e68147028c03f811109cd05de1a1852c8147008429980bb005e05f4051850b023a063c70d853100aa01d40c9823b02ed064e0be818d02b202aa0c7c21b02ef3a4429640a3804202ec051801100920ef47818c8f02f9028e0108533017600bc0be85210146386c298835500aa063c11f800f09ce02f40548d27032604bc0bb80fb077a095c68141938a0628840be864b08ea14bc13c84b4831f00840be80bb0146140c510800b03320ef404780a91a4e323c00e81770c9611d42978d550969028e01080bb0436300c77c800b032e0ef4051808f89ce3c5404781d08147140c510817d0462063c00e8067014605dc0c1418f82fa076405381e7096905fe601819718ea090425f83b08013002455b417d801214a20bac0091639059e0048b1882cb0024253416380122c820aec009052504f60048b5a82770024124413980122d0209bc00916a104ce0048b54826300245ab412b80122caa094c0091575040600489ee810b00240424021814a00342b580790042296407ac1b50a5903860ff80e0819f0ef46e584e6801b003401080a50332017c01c8dcb09ce033c25085bd09ea010c0968e0703d606ac12b80fb017a336c0ac8c5d043608f41a184ce819f0084052800d1b960664273803900be033c27a8a8109ba394c10d8daf073e28b425284ce819f0b640968e0717823992006c0a50042028401680cf001a04040908079007612e463f84910016065c022816b041e03d427c41218a4e10942974101804202940b984511c460b0c0a68101022336dc2964101820236dc1db4101814a01e410780f681eb0fe423b8c14801b033c2938021014200b405280f504ea077463f800d032e370422b852f07760f642de807909f2083c1148e4a81eb2fc4010817d01ea14c40bd84b481eb029403c8c7f032e017c0488045041e03dc01540cf8042028401684e7062a033c25085bd01fe13d2069c4df09b9033e052802109ce01e4107805f02d613d45408c1509ba12fc0b98e5308a207dc77b80f702990286052807100be0b5c78a857b0b26139c18a833b0142128405a84dd0932047c54081951aa60fdc27a81190202056416c80cd04c2067c51f825305c102d62c9857b014a017c0b98e5304b211ac1488157065636140fe859105a2033c10140a1814a064c239815904363172037cdb70a89008e0fe81f704c6070a010cbc3008e008c0108cf106de25841d380a5097e01bc0508c751b9616aa050c56715c60c52037c04700be384405085130111008601183350b9a02d40528ef50d8a029401185cd1dea011c1b782470142258410983a519e20cd405a805f1a1e381c0a88131194e01bc0bf8021095610cc19a8631063a17a2010c213066a14247078ce500420504012802d02ae06fa037c335014a05cc23f84870cde054c2198ce500dd033e1d28ce711d902de67783b68047011c01189610ae5008e67880a50ad6084c02f80ad045e0684052805f0122011c01580b706de022c1d28cfb014a017c05688fd0a2215946a58c7d091a008c1c788f912a2253c49b863b0a8902de023851306e502d6052805f19e204a468785151dd204a420b8438814b002405280b5036a0212052c0090ad60924052802d067602dc11a82230696210a052c0090ad608d412482230a4e02dc6d7882d041e073a04cc009014a04e404c80790a65029605285430ad6136400481390176388c63f82c3001609dc213844719b607740ac82c48193007400880f4814b026405240b387e60fdc35040a5888215ac26c83c90a660d4c6e9409981321364052856d0a3a36ac1df40a5813213646e584ed072902662b580ce80b700c402d409580120a4c1fc852880db00245ac40658c862652031c297050e04cc4ad4061813a12942d9405b823a037a00bc535069e0d2c0fd8379002d015e22785f502090146096895b008603340308051041a053c095405182ea2fd2009c3910d3d002626280090026016c0288095095202c41f086b900ae01441da8c43036a311a02bc095002602c4028805b0952015c0318415122624f400d8a470912056419a84cd0bba10ec0978e6f09f5015e009805b00a2025402b822b06f5015e009805700da2bfa02bc0510026016c25489cb1392018c56280650502304c56980571629019620a850100c901b6009805100c62b1402d84a91bea33645fd8ad280cb133442b8f4480a301941d680090026136424e85af00b6119c02883e7078e0e4466c837f03f203640b28163038238f4700812103a63822028c0950026016c00484d900c613d40288065075a02cc06985ab09b6)))) (q (q (ReplayFast.packedGroup 6 0x7d206bc88b10e2170444a834b05fe034e3198892819f15c404c40c58ad6329205ac3cf092a0f1405a8d1881730d4c01783c508b6369205ac39d005e01540098c811b4a06a45b24035806a0e4422984f7070501862a280b5185a03145f480b9161e01845c781f1023a00c403a802b000e0fc40d784bf1cf102d60628be90266033c620806b1a0202d2067c0b9161e01845178b8e818b02e45878061171e031462c85451dc630b46f5822318fe0904005807301ad031609980b9161e01845c785451dc633ec6168a2f188102e62a280b90ae2315a05cc54502662a7c08b8c2d00c22e3c1338c0717d101860998a9f153a1514030827b161d018605c80611882151422a8c2d0722320406c8e3d140a2fa40f583f1097e07e408c8e5704d2027462b85451d1215bc62c40b98ae21512030c13300d6340405a806117d102d66e58c5880c3316405a8061009204cc035822318fe065c0ec84e3176e220c239809c80c301242a28c571d12018413481d0816b1514099806b14a22a7472f84191c36392c4b1812f093611546168cfb0ae2316462b8059002e09ac5f4403d807a190c31e892a814700342b8856f162636dc58840a1801a2b540da857115a1024e0498af50ade14ca04dc29500ce0a8204ac277065e161a049cdb715ed01be316817900dd022e04d8e86810b0eec1e783150882077203fc333004d01e675b82d5065a02b2037c333015500f648e8635123500ae01e81f1023a356c02d4029966602e2012c5b70b75008e0a780f8804306d40ba400d80520264052805f0042008c006817308a2394c012802b1ab239a4228820308f900ae228817300be3b0c7344025885a108c6fb400d801a00a404c802107e2047c18c4023801a026401083f1004609d422f802909320c62011c00d0052026401083f1004637fc25284cf17e205ec1414023805209b4250400d801a008c01280990042029403c808f00520fc408f84dd146e022a012c099014a003403c808f004600a4010840307e2009427a84a1006e028a012c099014a00340108079011e100c0118bf1004a12bc0bd83d6804b00a404c80a500be28d403f4023801a00a4011857b0b4a1a142be402380520264052800d00f2023c0108403008a0fc4037802d004a047c2748d4f074a008c2a684dd09f2074411f8037019d008e02281bb00be05cc72982910466356401181df1b12071c1778148804b0264052800d00f2023c6d18099014a05c4037802d059a01e40478021008a0e941b5814d029200941008d88801b026402280a5005200841f8809100be01bc01684ed041e023c0428093141a003401583a5004a06741b484bf012a05c40f140958376017c011823302da02b2049c09900420fc408f809317e207141c78dfe81270264276808f005200841f88369097e01bc016820f008a0294048805f01ee0a94069408b823e09d40ee83d8810b00842bf858b01fe101a014c029013202942b58079011e00842018547036a13aa014c0990ad600841f880370052021405184a2810b02640108029006e0fc40da80a3089900a604c80210ad60fc40428029023e1532014c09900420fc4045803700de00b464b8c750c0212fc014408b823e15e2014c0a50ad601e4047805f064600842018047093e0fc4048808b1a1e04640a8842f01be02f401485188117029402f83230ad6127c03c808f008e00840f58241048a086c19b8d2702da07f410983ff0281021604c80a500be0c8c2b58079011e127c22881731ca6346c10d822f02a2343c0f5823d0686152c36181c9076d01fe01b802107e237ec06f8123094101be04c806f00fe0084201809280ff0294037807f0116021416b81e88117022c27682d70429022e052806f010901fe01083f1014a024416b8313018a0cec0ab811f0776024c02383fd00fe22c40d2821880ff017c03f808b0b2a35c4699407f83d60ae411e807f0689024e0528085811e01e42b580a080df026403780a50042017c1f8811f1c0e372c0f580a50042100c04780790ad6017c0488043037213742bd85b90aee1b1403fc21b1ae101be04c802107e2068c16b81570aea09cc037807f1b920864456825b09d501be01083f105ae055c05281a300f20da42b5821105ae068c0108273115a096c0d38c7f09e900360528085011e02d41fc800d023e01ba006c00d010a02d40498451020a023c04a807881a708040818a30812b305425f854f02e6137c28d8095145e026462e821b1b5e14ac0b98c5d18c20a4402f80210a36114468d80d301d216c473485191d860512069c21b0586082a05acdb709d5021604780b5010a057205ac00d011e034c07283e7145e04ec04c805f07f2024c60a84bf023e137422881731ca6041410d851b1b5e082c10483150586065c0228201062202d2069c08f01ce04ec1fc811f01a5039e04780e58ad6038603c80a4801b023c00680a501c2021604284f481c30fe401f8165094202162b58078801b00346db844c801b153c0428099001a0fc408f80850132111c07084f917e207741eb40e1810a0264047854f001a0fc401f40a3888e337422f81871bf502566db83c0810b023c0388095014635d46f58dff094a208c04284df0a89028e04780a301c2057204ac08f01460fe404a80e187ae137c27c8e5f09320f24204844a8147111c1a98a56805700ac1f581b2811f) (q (ReplayFast.packedGroup 6 0x386c00340e999f6001a073c00b0359037e6338006815302a400340db9a72001a06bcba7000d034e0058106815b02b4003406780ce001a068c00b0209033e1188006815f02bc003405f80be001a055c0ab000d029e0538006818f323c00340c382e6001a058c179000d01ae0358006814b200c42680731055028e00585ba814300bc01484bf1e1d027e222802880a3014404f88970c86223a04fc6350c7a223204ec89501a6170204dc00714a235640504099800e071c72d819d054101fe04d800680d3001c03481db191d018e0058007068e01fc055402580160092014c56f0ae200a2026c31f009a18fc31c864513190136026863d0c86269a026c9890c6a262a014c00b000e35b4109804d07be39e420083b306e2004400a84551c2600241b085bb0052027c286806302a6228c45c88bd117602742d082ad0bae2ccc21186b11cbe1a440f880990a09018e00580071c2611541d980631cf20ff420083f106e2004400d8009014a0ebc05180f5117e0cdc19280ad02e231f4058870f128a01cc43e40b1928201cc06b40a3921a228c4838909121e166c0ab863f0ba60b5c3558679014502960038011002a05cc729845103ca05ba051c00b026a0ebc030891108da387c47a80a31201027e003800b0a32392c210842f022a02740a98df7075e029404f890712162444487890506fa11a431a8c40813f01cc04f40a59286240c4a38945127e25042348efe813f21e443d887f10e621f443b84691e15027645188b300e621aa014c00707be0ff422a802917fa027c28785171ab222246748e4b015a044c2f4841d117e05cc2418153037e0c3c04e40a3801611ec0a184bb0b2d01360038e7907660dc40088c8f09a610ac02680a181421462026c00707660dc40088c8f1ada384c02640a194a2342a04cc4ad09a1011e003804700be0ecc05788fb07c210b4043409792ae256431f8950812b001c24d8e5e8123205410e880a80db001c254809480a7001c033816d014d014644a88930c6e222a026cbfd0ade356201fcca5000d008626f800680170244003c03f000e181c01080a4800f02640058007014a00fc029806d0952028402880970099028604c803f012e058c25289aa812f06d401f406d807e06d409b40538cea00fe052803f0ae201b201fc0a500161154003812d027200fc1cc812a807f080401f825704d2027478d81fb05c90136052834f06ca2a2c304833d026e12a41a588d6807f010c1018a4b097e025a005c0a5001600862b785710099002e052800700163bec709400b801602940038071036a04e41fc856f027a00fc7438e8901bd002e05285710042059a003c0070ade0292003c00b01421474004802f1a0e14ec30586050c0e14e406380b100b22bac5ba81f1098609041138101018606ac0038d1300ea0a9c02980a319561a3c33f844315ca0e5a061c02f053a014c65580a30cce1a3c76583f50186016a058c00b1a3e0284005851d1a0e14e425f853b0a6a02c4067400f88860d5c0178075001e062c1f2845e819f088c7118c7f1dc208d42e2882d101e065c0f5821506023624420804904aa054c33381350cf20b1a063c22503de0902051c34100a6194a050c04d013315c405240938aa20902026c00b1b6e01b2005c13b001606d409e400b8ae204c2004c00b019e039c004400b81a206d4051800b1cf60182005c0e901320134005812301260d4c06880db01fe028c2ac80f119d9002e04c804d0016028407480cf02d6053c1098ebd0146031c56d40d18132013400580a101d2028c0678b0b093203440b5814f0426294a068c0cf06ca028c2f840a1819e013400580a1029e028c081804d001602840a780168143013400580cd01d2034477580fd049e0282068c04d019e0342050c00b01d20134050811102e205b40668091019e11d40348c8f02be034602480d08223033405380ab1d9a0044033825106563bac0c140a18146033c4e3838d1382148452289b48017028c067800b0142040e585836515162c4a050c04d0132115400580db01fe028c327809306a633b4078813f014103c60518555078633ec57040db8242040c04940d184262032005c00b0146033c58581b5161d031e05180cf16160e6406d80928017028416b80a30c9e01340488099019e12640b081110426047c2308cdb0c02168c05e800b049a031c6ce844903220b0c164833706120c3413280f103ae03446018209138a0a32068c337043608ec06883df104d0446050804d01d20124134849907a101360268521013204a408b809281b702641d980e9022231d2026c0990252024c1d980e90146033c5858ac3006e0dbc73c811f009a12fc56e81990362036c2e741298146033c0948b0b092e2b0a094c12907f20d4c290812f1b823bf45228b0119f62c52097c0a3165e2c3a094c12f01462b042208353025104be0518ac108820d4c1f68ac4825333b41e18cfb1579048e1d9804b06dd048628e8099022f0ecc0748539022312fc1b6410386a6028c7978e890aa903fe0518b0d15d22a2c58a40f78792392c1ac84f30436155a074c3f101ee0fc407440f7836a028c07ac11f00c103a605180cf023e2c2a072c5811985028e05180e501cf06d409440e581ca15bc00640e5814606d458a8e871d12037c2238ae509be2c0206fcd1f1dc2372c7118c7f06820ce475f819b0cc2) (ReplayFast.packedGroup 6 0xf4032807300d318d40ca406580ca25cc0a0897480cb01944c9863d132d019631b806480c70f7c0034027804e015c31640539bc604d200ac3930691001e00a80b5000e021c0298063016e01a40848431085e03d42d681cd0636152421a80fd002204c2034c0150012001c043806880c7005405a80ed095203d449e81cd06361224210842901f1014e0768007010e005400480b500a612a40a4893d00fa145c04d8063085202c424540638a2e172c00d88570152084c288826900920262029c5cb003602dc031809f076a02a406788570c5e085410982cf02aa10ac2108ce90a22159408980c6800f03b400a80b50036014c2e6800700c6027c1da80a9019e215c31782150b1e0b3c04a83db0aca10ec13e80aa800f014c2e68015016a03b400d84a9029201f40038c230256097c17a8857019210ec24380a6800f00540768053029201f408b84a9016a001c631808500fe121c21d80eb086501fe0948237015501f610a80b4800f05440038cb680a703b400a80b500a6221c1af84a9039a0c6c2a483db016e009407e80490425010e09f813d0576023200ac07f01da00a4021801500c6027c067862f0b1e049c07883db02150056021801500a702d4076807d18460cfa021c0150b96021c2ee809101ea010c21880530246017c034c5170135014e0a9805300360a64034808d01370d0c05240918bba03b404385cb00fe005405a81570036018c04f83b50152033c10981110532054c0338091018e029c0de81b7021902461858cad0085021e15e813e80ff005405a80ed095203340b3881b027e0af41ad4015816a055c07682fd060a00542548813103618f43228821103a05241d0401582ae02d4179830505fa01fc0768151074a0ed40ae801507b60d7c28b809102120b04663401581da006c02f80bb014e048c043801502960d4467f8517011901fe07680b502ae15240ae801b00fe0114109407f81ce152401280f30cda15bc2a4858506060414109809b00fe107472d81630871055e05a8cb702ca0d2c05a80ed02ae05840b3c0ed09520d720b2c34b02ae010a0b1c109057e331a0b0c063076a08520afc37d0641001e18183050242006c2e681490bda001c30a80a90c5216dc2da8299042603e415f828a82bb15fc2c48614819f0cd406780aa82a33a9c17c80aa829f053c0a8899b0c6e26620a8c63d0c8626720a7c97b12f218d44bb40f581ea21544298635109d03d607a88690c86218a07ac6370c7a2182021c821102618dc40f400981ea010c00440b5816a20fc0a888310c7a18ec41a883b0a2e10c40a74151827e04f40a840b582ba02d4031415d82be0574418415f81da0f6c41a83b50c8a190c41d83a110790576764813f02a30aec0a7c7ff104e20cc039808c816b02d431480190aca12140554149876a15ac05a414789560e3c41a40ed801a032e06581b5174203b2065c56b001a36dc5d080ca828b0fc46ed82128287333c4b641418c6a25c203cc079025d04fe095834c827b04ac754413b9e5e3bf45f741378482344c10d804f018d04b60f58119039501e622880c307ba034c00c832f0ca203fa022c05f015e02ec0228087014d002e0058078824b222c039891881c3038404740f181e2158c081411180a602a414c40fb986231146408bec8113011405780fb011102ee02f80af018d021e0448125001101c603880ba8013021c004408981120022046c08d001103ee100800881eb04b4004404380860022057c0af00110116022800880bf017c0044035990200d204dc09b018d033609b8156816f033405b40b5816a04ca043c05f010d022602f808881db00b42a340cb805a13d2062c02d09d503060b5842304d502de00e80cb026102d602b800681430304522409f81da3aec055404b8096190c32288ee8097012c40f83df11d5012e320881d07be23a201cc039001203d40164039805a00a45158c1f03e200b401c8a2b181a13240b4402d813e012c00680710176028429880e10ad60f9c05a83cf09c631fc0cb8883005a3d041f480c509720f6205ac09f0096028429880e10ad6372c1f340a1813e012c0068e751d2612fc20783ce813f0034050808f01c215ac04f40a18206141c73a409f80e202ec0824085861a0f4c185406f821e0182025c00d00e20ddc05d809f0096023c070805d190215ac18a80b5018a0212025c09f0096075473a8567097e01ba025c00d00aa00bc0f880750232012c04f80710176100c73a84bf0006095c07d801d018e086c11e8343016d027e749808f01c2138c29a805d001a0e440d1805506ce38f41f883f301b207e401a81eb03e607bc08c811b0b9209bc72b802d04ae0cec17282e10962117452283ab1aa501be29f83b6808f0444247403d807a0bb2014c047001202840378ee3005212fc04f8ae30ade2fba04fc09f00df115401484e11dc6011c0048bed17422d9a005c00b08f5001e037800681ef03dc003407980f2001a062c0c5000d015e00580568273002c15141378512001a09ac00b03c104ce00583ae82630b7400340278016009a097c587000d00660058018825710dc003410d80160432094ccd3000d04260848006824729440034121935a001a08bce8f000d04564de80068227051c00341118c96001a083ce5f000d041678880068207392c00341019b1a001a07fcec3000d03d65fb800681e3))) (q (ReplayFast.packedGroup 6 0x1c0058009154a2aa40288060801b000c0058009072201542548e3d07e207e46be80348017001c62280e90016043c0038c5a8017001c01080608013001c61880058052000e00680070006047406240038002001c0178005000601c40c68159014e013c03a81f103d6007c00880df032a124c79b80e10b32152c00b83c1076e022c27482d31b1220342678627003100160008007000601c4016856b007e054c40980c5027e047415d87fa800700340038001018a0e3c73140018002003403880070002000c2b584cf00de001c000800d00060314018856b007e113432f8d831492023a001c00700020cec006802d018a04740188009001604840108163198e0f042ee82b500aa001403a80cd0005002e003800101c201840a38145023d00260038001001a031408e802d0ff61ffc06684ab071e2012002c0070002003419d883b105e060441340039022060440e4001800e001419b81fb0002000c0248269001201ac48981070042104c06080610016047c5dd849907e20f42005c01b076a002c3098052801709a400589fa8013001c00281fb000609a40008009005200bc01180550026009461884e300ea083c49a4023800e05a2009c02f01b2004c0fc812d1b49000e00380050012000401480030ae203ea001c0070042018401480031862043c4524003800e00840308499000603a40878bee8007001c1a9802100c2041c204800903e2000c07480070ae2316a001c4411b820f240498470800307ec00280090002003c0138003020613f4003802100c200a424c80f717de30cc26480408007001c0028009000207ec00780270052307c5ee8039099234ec08c8185000601ec1f8825700462eaa007c04904d207442b7800704d201246238107004203040308bbd093214dc1e84001800e00040028009005e00a40fd833700aa0e440078bd3009209a40128075047600aa012c007000a07ec1348049005204640c5818504d62e8c66d821f1bfd003e0038029000a0024000839114c60d54017805501ba0cec1a080d503e200cc0c58025033200bc00781af035616a426182e88003001c0028009005e00a40fd833906820cdc000835500aa35e406e80771bae08ec0f7811b031600dc5e98a291c7a281426384c1004a2952000c005001207ec19b8001043609040138037809209a4015c521192e05fc1834001800a002419c833b068207ec06a802b0476000409b818b030a0f7c48f894111c2144c180830505e2263c4b4899312de3b2c333867905ce3afa015c0090482230c013804902fd009e00381f100522f745e9802101d20d4c09d8060801302bc00440258c0a2afa002c571000e009401380610ade001402f80af022a00ac5c98037172a01645b4402b800e006c2de8bbd14222eec022805917310016003856f004a009c030833906760d04002800700c22e4c5ca80211d0e147405c8b80800b001c01d8b7107f2305408e8a2f0056016c0718005017e16a403a825d03de199c655802114f900de003801b14020112013c025004e001c1a98a8117263cbc5ca8037148a03a45c04037800e14845c94027800e009429a805d15021264220811f13fe11841fb856b004e2e542f1852301661adc0414027800e0d4c5408dc1172900960038027004a0182013c00700522de401e80af023a07ec013803702a611440618021183e015403a857103e208ec6188bd302fe1484158403d800e009c0a9802500c201b422880c30952036a013c00700522de40128061004e18042b88c971861009e00384a90052009c40d80d7103e06245d1845919b9009e00380290042307c01b8a63015e047402a807503de07c40138ba31c5e34fc0ad844703120b7c2304027895201e2012c0070052043c619856b1862148452280e9183d00760038060802b02bc006400781da15c400383dd002a028c2d6802500c60aac21e4015802a07ac5194019855e084a00ac007008e001c0388015007a019402685cd000e0f74034802100ae009c068801901a608e407f8411003a00440258583027214642a080e48097006c25b4027807a00540268065000e0f7403480571b8a121424080ad087610cc033856f004e0a0466380eb007a001c2f2804b11be18fc46e4069800e0f742b7813280cb001c1ef80ca809b001c334804c802b001c07683df007a005400383dd065215bc0134051823e00bc1f98c810142004a00ac01500a201a431a863900ca2552034c09700cb308c198405180a207c400383df06960b5c14283a300e60274040806900ca050c4d140699342333c4b540658c66253c61188e880a3001c023c0af01d90066003801907ba01c201ec0ed0ade001c1ee800707be014401e8325064e02b4008801f008e1444713841b1cb5011e028803d000e0c9419480af0a1a15c41098047094a2544483892f129a07c42a9860717d5011e0038213015e2564487893112a607c42a981b517d500f61a18051000e1444286857100ca02bc0238133007a01cc252898100d2260a023c281051e001c057801b0b9602c42528125126e10a41098047091633d42ed80ee80cb0d0c6d440518686001c6718063004e02bc01e806500e60144288842f029e10a40f881ef00fa25f44c283630b4e14340af898680fb018c013800719c602bc01e806500e60144217814f00fa11744c1407d80c6009c0038ce3015e) (q (ReplayFast.packedGroup 3 0x14013800101160082001c01904d20024001801300920744010c02d0045000e00180088033006400485351e360d3c10a8028803300840f580188043002477d8049069609a40e18e5b053e0bec6cd8ccb0cba02b200dc0090a3a02e4743400f8042006c10d810102b200ac24c801c801300bc0044003801e000a019c089000500060008e62806300045ba402f8ae2000a016c56f000500ae00081908053000449d4007800220c2002c007000a307a013c005000e2de2012c0071729008e00280071865007e0038baa8037000412140198002091200bc00717b900460038b80801b001c5f7400b800a001c5e94009801a) (ReplayFast.packedGroup 2 0x803300060004021802f0006084c0034003802a000600080030062002a001c00f001200040018399002d000e0008c81003600b40064001801e0014001801300220fe4540865f0002016c00e801f092602f4061812f08a20534016832e802728bc00d802d00490016001800f0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23732 : (runProg 6 (evenMask 217) (s23732,get4 s23732 0) p23732).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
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
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h16 h21 h24 h38 h46 h52 h70 h80 h85 h100 h103 h108 h116 h120 h128 h134
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u134 := posOk (f:=f) (i:=134) ((endpointIff z 5 (by decide)).mpr h134)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u46 (R u16 (R u6 Z686 6) 16) 46)
  have u22 := (R u24 (R u21 (R u6 Z1098 6) 21) 24)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u56 := (R u120 Z2859 120)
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
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3491 u197 197)
  have u149 := (R Z3517 u193 193)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3602 u200 200)
  have good : Claims4 f s23732 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4737 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u116 Z1031 116),(R Z6232 u128 128),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u108 Z2157 108),(R Z7704 u128 128),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3158⟩,⟨⟨Z178,Z4968,Z178,Z178⟩,⟨(R u91 Z1379 91),Z6609,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2420,Z3716⟩,⟨⟨(R u27 Z518 27),(R Z5315 u22 22),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1543,(R Z6855 u128 128),Z1543,Z1543⟩,(R u116 Z2630 116),(R (R Z4131 u14 14) u22 22)⟩,⟨⟨(R Z774 u80 80),Z5736,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1788 u163 163),(R Z7264 u128 128),(R Z1788 u163 163),(R Z1788 u163 163)⟩,(R u121 Z2931 121),Z4420⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4767 u8 8) u14 14),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z6390,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u108 Z2252 108),Z7743,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3233⟩,⟨⟨Z334,(R Z5072 u14 14),Z334,Z334⟩,⟨(R u27 Z1397 27),Z6702,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u46 Z2449 46),Z3833⟩,⟨⟨(R u16 Z582 16),Z5400,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u27 Z1571 27),Z7065,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u37 (R u21 Z2710 21) 37),Z4192⟩,⟨⟨(R Z878 u85 85),Z5850,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),Z7359,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165)⟩,(R u57 Z2951 57),Z4512⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4813 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56) u152 152),Z6525,(R (R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56) u152 152),(R (R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56) u152 152)⟩,⟨(R u46 (R u37 Z2278 37) 46),(R Z7790 u128 128),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,Z3277⟩,⟨⟨(R u1 Z411 1),(R Z5103 u14 14),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1430 91),Z6759,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2547,Z3881⟩,⟨⟨Z647,(R (R Z5466 u22 22) u100 100),Z647,Z647⟩,⟨(R u24 (R u16 Z1623 16) 24),(R Z7136 u128 128),(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,(R u120 Z2780 120),Z4272⟩,⟨⟨Z930,Z6012,Z930,Z930⟩,⟨(R u37 Z1962 37),Z7514,(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2998,(R Z4584 u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4887 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1331,(R Z6566 u128 128),Z1331,Z1331⟩,(R (R u46 (R (R Z2353 u14 14) u38 38) 46) u174 174),Z3509⟩,⟨⟨(R (R Z484 u14 14) u138 138),(R (R Z5150 u14 14) u100 100),(R (R Z484 u14 14) u138 138),(R (R Z484 u14 14) u138 138)⟩,⟨(R (R (R Z1521 u14 14) u22 22) u158 158),Z6830,(R (R (R Z1521 u14 14) u22 22) u158 158),(R (R (R Z1521 u14 14) u22 22) u158 158)⟩,(R u116 Z2579 116),(R Z4044 u8 8)⟩,⟨⟨(R u16 Z728 16),(R Z5544 u100 100),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1712,Z7186,Z1712,Z1712⟩,(R u120 Z2837 120),(R Z4344 u22 22)⟩,⟨⟨(R u91 Z977 91),Z6134,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z2059 u100 100) u103 103),Z7543,(R (R Z2059 u100 100) u103 103),(R (R Z2059 u100 100) u103 103)⟩,(R u57 Z3106 57),Z4664⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4751 u8 8) u14 14),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u149 149),Z6261,(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u149 149),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u149 149)⟩,⟨Z2170,(R Z7711 u128 128),Z2170,Z2170⟩,(R u46 Z3174 46)⟩,⟨⟨(R Z190 u100 100),Z4979,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u91 Z1383 91),Z6618,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2429 u103 103),Z3724⟩,⟨⟨(R u91 Z546 91),(R Z5321 u22 22),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1548,(R Z6862 u128 128),Z1548,Z1548⟩,(R u116 Z2675 116),(R Z4144 u14 14)⟩,⟨⟨(R u16 Z787 16),Z5750,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z7271 u128 128),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u121 Z2935 121),Z4440⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4785 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u24 Z1158 24),(R Z6399 u128 128),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u108 Z2259 108),Z7760,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3257⟩,⟨⟨(R Z349 u103 103),(R Z5081 u14 14),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u27 Z1401 27),(R Z6707 u128 128),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u108 Z2466 108),Z3841⟩,⟨⟨(R u108 Z600 108),Z5416,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1586 91),Z7092,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u37 (R u21 Z2719 21) 37),Z4212⟩,⟨⟨Z898,Z5958,Z898,Z898⟩,⟨(R u101 Z1893 101),Z7368,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u57 Z2955 57),Z4528⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4821 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6532 u128 128),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2287 37),Z7809,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3339⟩,⟨⟨Z429,(R (R Z5128 u14 14) u100 100),Z429,Z429⟩,⟨(R u21 Z1467 21),Z6769,(R u21 Z1467 21),(R u21 Z1467 21)⟩,Z2560,(R (R Z3991 u8 8) u22 22)⟩,⟨⟨Z668,(R Z5481 u22 22),Z668,Z668⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z7144 u128 128),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u120 Z2794 120),Z4288⟩,⟨⟨Z934,Z6022,Z934,Z934⟩,⟨(R u37 Z1972 37),Z7522,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 (R u27 Z3015 27) 57),Z4600⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4903 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1350,Z6570,Z1350,Z1350⟩,Z2388,Z3564⟩,⟨⟨Z497,(R Z5175 u14 14),Z497,Z497⟩,⟨Z1528,Z6837,Z1528,Z1528⟩,(R u116 Z2583 116),Z4072⟩,⟨⟨Z739,(R Z5610 u100 100),Z739,Z739⟩,⟨(R (R Z1737 u38 38) u162 162),(R Z7214 u128 128),(R (R Z1737 u38 38) u162 162),(R (R Z1737 u38 38) u162 162)⟩,(R Z2858 u103 103),(R Z4368 u22 22)⟩,⟨⟨Z985,Z6161,Z985,Z985⟩,⟨(R u121 Z2096 121),(R Z7560 u128 128),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z3118 57),Z4684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4755 u8 8) u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1142 u70 70) u85 85) u88 88),(R Z6292 u128 128),(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨(R u108 Z2197 108),Z7730,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3193⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z5039,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1388 91),Z6622,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R Z2434 u103 103),Z3780⟩,⟨⟨(R u91 Z555 91),(R Z5326 u22 22),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1553,Z6881,Z1553,Z1553⟩,(R u120 (R u116 Z2684 116) 120),(R Z4156 u14 14)⟩,⟨⟨(R (R u16 (R (R Z801 u8 8) u14 14) 16) u144 144),(R Z5771 u100 100),(R (R u16 (R (R Z801 u8 8) u14 14) 16) u144 144),(R (R u16 (R (R Z801 u8 8) u14 14) 16) u144 144)⟩,⟨Z1822,Z7290,Z1822,Z1822⟩,(R u121 Z2941 121),Z4468⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4802 u8 8) u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1194,Z6503,Z1194,Z1194⟩,⟨(R u108 Z2268 108),(R Z7767 u128 128),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R Z3262 u128 128)⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R (R Z5091 u14 14) u22 22),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u91 Z1421 91),Z6739,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u57 Z2493 57),Z3862⟩,⟨⟨(R u108 Z611 108),(R Z5429 u22 22),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1596 91),Z7123,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u101 Z2740 101),Z4236⟩,⟨⟨(R (R Z908 u22 22) u146 146),Z5993,(R (R Z908 u22 22) u146 146),(R (R Z908 u22 22) u146 146)⟩,⟨(R (R u101 Z1904 101) u103 103),Z7375,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,(R u121 Z2975 121),Z4548⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4856 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6550,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2317 101),(R Z7816 u128 128),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3349⟩,⟨⟨(R u65 Z443 65),(R Z5133 u14 14),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1494 u85 85),Z6776,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R Z2565 u52 52),(R Z4008 u8 8)⟩,⟨⟨(R (R Z718 u70 70) u80 80),(R Z5493 u22 22),(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1659,Z7164,Z1659,Z1659⟩,Z2821,Z4308⟩,⟨⟨(R u27 Z941 27),(R Z6027 u128 128),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2016,Z7529,Z2016,Z2016⟩,(R u121 (R u91 Z3041 91) 121),Z4620⟩⟩,⟨⟨⟨Z141,(R Z4914 u14 14),Z141,Z141⟩,⟨Z1357,Z6582,Z1357,Z1357⟩,(R Z2403 u175 175),Z3574⟩,⟨⟨Z502,(R Z5191 u14 14),Z502,Z502⟩,⟨Z1534,Z6843,Z1534,Z1534⟩,Z2592,Z4088⟩,⟨⟨Z764,(R Z5710 u100 100),Z764,Z764⟩,⟨(R Z1761 u100 100),(R Z7247 u128 128),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u120 (R u116 Z2897 116) 120),(R Z4384 u100 100)⟩,⟨⟨(R u24 Z1001 24),Z6194,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2117,Z7689,Z2117,Z2117⟩,(R u121 Z3137 121),Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4760 u8 8) u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1147 u70 70) u88 88),Z6369,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u108 Z2205 108),Z7736,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u135 135),(R (R Z5058 u14 14) u22 22),(R (R (R Z322 u5 5) u8 8) u135 135),(R (R (R Z322 u5 5) u8 8) u135 135)⟩,⟨(R u91 Z1393 91),(R Z6628 u128 128),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u46 (R u16 Z2439 16) 46),Z3786⟩,⟨⟨Z565,Z5366,Z565,Z565⟩,⟨(R u27 Z1564 27),Z7050,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u116 (R Z2697 u100 100) 116),(R Z4172 u14 14)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5800,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z7319 u128 128),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u57 Z2947 57),Z4488⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z4808 u8 8) u22 22),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1199 u88 88),Z6521,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 (R Z2273 u100 100) 108),Z7774,(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,Z3270⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z5096 u14 14) u22 22),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u91 Z1425 91),Z6746,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u121 Z2523 121),Z3875⟩,⟨⟨(R (R (R Z639 u5 5) u14 14) u141 141),(R Z5461 u22 22),(R (R (R Z639 u5 5) u14 14) u141 141),(R (R (R Z639 u5 5) u14 14) u141 141)⟩,⟨(R u24 (R u16 Z1614 16) 24),Z7129,(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,(R (R (R (R Z2776 u22 22) u38 38) u56 56) u182 182),(R Z4256 u22 22)⟩,⟨⟨Z920,Z5998,Z920,Z920⟩,⟨(R (R Z1957 u70 70) u110 110),Z7395,(R (R Z1957 u70 70) u110 110),(R (R Z1957 u70 70) u110 110)⟩,(R u121 Z2979 121),(R Z4564 u100 100)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4861 u8 8) u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1321,Z6560,Z1321,Z1321⟩,⟨(R u46 Z2332 46),(R Z7848 u128 128),(R u46 Z2332 46),(R u46 Z2332 46)⟩,Z3433⟩,⟨⟨Z463,(R Z5140 u14 14),Z463,Z463⟩,⟨Z1501,Z6798,Z1501,Z1501⟩,(R u116 Z2571 116),(R Z4024 u8 8)⟩,⟨⟨Z724,(R Z5508 u22 22),Z724,Z724⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z7171 u128 128),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R (R Z2830 u56 56) u183 183),(R Z4324 u22 22)⟩,⟨⟨(R u91 Z964 91),Z6105,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R (R (R Z2037 u8 8) u38 38) u56 56) u168 168),Z7536,(R (R (R (R Z2037 u8 8) u38 38) u56 56) u168 168),(R (R (R (R Z2037 u8 8) u38 38) u56 56) u168 168)⟩,(R (R Z3077 u44 44) u52 52),Z4644⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u132 132),(R Z4959 u22 22),(R (R Z164 u8 8) u132 132),(R (R Z164 u8 8) u132 132)⟩,⟨(R u27 Z1368 27),Z6596,(R u27 Z1368 27),(R u27 Z1368 27)⟩,Z2409,Z3589⟩,⟨⟨Z508,(R Z5214 u22 22),Z508,Z508⟩,⟨Z1539,Z6848,Z1539,Z1539⟩,(R Z2618 u52 52),Z4116⟩,⟨⟨Z770,Z5723,Z770,Z770⟩,⟨Z1770,(R Z7256 u128 128),Z1770,Z1770⟩,(R u57 Z2925 57),Z4400⟩,⟨⟨(R u116 Z1019 116),Z6224,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u46 Z2135 46),Z7697,(R u46 Z2135 46),(R u46 Z2135 46)⟩,(R u121 Z3144 121),Z4732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4740 u8 8),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 Z1035 116),Z6237,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u108 Z2158 108),Z7707,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u46 Z3161 46)⟩,⟨⟨Z179,Z4970,Z179,Z179⟩,⟨(R u91 Z1380 91),Z6610,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2421,Z3718⟩,⟨⟨(R u27 Z522 27),(R (R Z5317 u22 22) u100 100),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1544,Z6858,Z1544,Z1544⟩,Z2639,(R (R Z4132 u14 14) u22 22)⟩,⟨⟨(R Z775 u80 80),Z5737,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1789 u163 163),Z7267,(R Z1789 u163 163),(R Z1789 u163 163)⟩,(R u121 Z2932 121),Z4428⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4769 u8 8) u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z6393,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u108 Z2253 108),Z7745,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3234⟩,⟨⟨Z343,(R (R Z5073 u14 14) u22 22),Z343,Z343⟩,⟨(R u27 Z1398 27),Z6704,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u46 (R u16 Z2450 16) 46),Z3835⟩,⟨⟨(R Z589 u44 44),Z5401,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1580 91),Z7086,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u37 Z2712 37),Z4200⟩,⟨⟨Z883,Z5851,Z883,Z883⟩,⟨(R u101 Z1890 101),(R Z7361 u128 128),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2952 57),(R Z4516 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4815 u8 8),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56) u152 152),(R Z6529 u128 128),(R (R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56) u152 152),(R (R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56) u152 152)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z7794,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,Z3280⟩,⟨⟨(R u1 Z415 1),(R (R Z5105 u14 14) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1447,Z6761,Z1447,Z1447⟩,Z2548,Z3883⟩,⟨⟨Z660,(R (R Z5467 u22 22) u100 100),Z660,Z660⟩,⟨(R u24 (R u16 Z1626 16) 24),Z7140,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,(R u120 Z2783 120),(R Z4276 u100 100)⟩,⟨⟨Z931,Z6018,Z931,Z931⟩,⟨(R u37 Z1969 37),Z7517,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4588 u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4888 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1344,(R Z6567 u128 128),Z1344,Z1344⟩,(R (R u46 (R (R Z2354 u14 14) u38 38) 46) u174 174),Z3512⟩,⟨⟨(R (R Z485 u14 14) u138 138),(R (R Z5156 u14 14) u100 100),(R (R Z485 u14 14) u138 138),(R (R Z485 u14 14) u138 138)⟩,⟨(R (R (R Z1524 u14 14) u22 22) u158 158),Z6831,(R (R (R Z1524 u14 14) u22 22) u158 158),(R (R (R Z1524 u14 14) u22 22) u158 158)⟩,(R u116 Z2580 116),(R Z4048 u8 8)⟩,⟨⟨(R u16 Z729 16),(R Z5549 u100 100),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1726,(R Z7187 u128 128),Z1726,Z1726⟩,(R u120 Z2839 120),(R Z4348 u22 22)⟩,⟨⟨(R u91 Z979 91),Z6138,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u57 Z2067 57),Z7544,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z3110 57),Z4668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4752 u8 8) u14 14),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u149 149),Z6286,(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u149 149),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u149 149)⟩,⟨(R Z2193 u44 44),Z7724,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u46 Z3175 46)⟩,⟨⟨(R Z191 u100 100),Z5005,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u91 Z1384 91),Z6619,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2430 u103 103),Z3763⟩,⟨⟨(R u91 Z548 91),(R Z5322 u22 22),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1549,Z6875,Z1549,Z1549⟩,(R u116 Z2677 116),(R Z4148 u14 14)⟩,⟨⟨(R u16 Z796 16),Z5751,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R Z1814 u100 100) u103 103),Z7284,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u121 Z2937 121),Z4444⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4788 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 Z1162 21),Z6494,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u108 Z2261 108),Z7761,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z350 u103 103),(R (R Z5088 u14 14) u22 22),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u27 Z1402 27),(R Z6708 u128 128),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R (R (R Z2485 u80 80) u110 110) u128 128),Z3858⟩,⟨⟨Z605,Z5417,Z605,Z605⟩,⟨(R u91 Z1590 91),(R Z7094 u128 128),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u101 Z2732 101),Z4220⟩,⟨⟨(R (R Z904 u22 22) u146 146),Z5965,(R (R Z904 u22 22) u146 146),(R (R Z904 u22 22) u146 146)⟩,⟨(R u101 Z1898 101),(R Z7369 u128 128),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2956 57),Z4532⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4823 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6534,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2291 37),Z7810,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3340⟩,⟨⟨(R u65 Z434 65),(R Z5130 u14 14),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1470,Z6770,Z1470,Z1470⟩,(R Z2562 u52 52),(R (R Z3992 u8 8) u22 22)⟩,⟨⟨Z669,(R Z5487 u22 22),Z669,Z669⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z7149,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,(R u120 Z2795 120),Z4292⟩,⟨⟨Z935,Z6024,Z935,Z935⟩,⟨(R u37 Z1973 37),Z7523,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 (R u91 Z3029 91) 121),Z4604⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4906 u14 14) u22 22),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1353,Z6571,Z1353,Z1353⟩,Z2389,Z3568⟩,⟨⟨Z498,(R Z5176 u14 14),Z498,Z498⟩,⟨Z1529,(R Z6838 u128 128),Z1529,Z1529⟩,Z2584,Z4076⟩,⟨⟨Z750,Z5636,Z750,Z750⟩,⟨Z1755,Z7238,Z1755,Z1755⟩,(R u120 (R u116 Z2886 116) 120),Z4372⟩,⟨⟨Z989,Z6162,Z989,Z989⟩,⟨(R u121 Z2100 121),Z7564,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z3123 57),Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4757 u8 8) u14 14),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u88 88),Z6362,(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨(R u108 Z2198 108),(R Z7731 u128 128),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3202⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z5040,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1389 91),Z6623,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2435,Z3782⟩,⟨⟨(R u91 Z557 91),Z5329,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1554 27),(R Z6882 u128 128),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u120 (R u116 Z2686 116) 120),(R Z4160 u14 14)⟩,⟨⟨(R (R u16 (R Z802 u8 8) 16) u144 144),(R Z5772 u100 100),(R (R u16 (R Z802 u8 8) 16) u144 144),(R (R u16 (R Z802 u8 8) 16) u144 144)⟩,⟨Z1825,(R Z7291 u128 128),Z1825,Z1825⟩,(R u121 Z2943 121),Z4472⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4803 u8 8) u22 22) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1196 u85 85) u88 88),Z6504,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u108 (R Z2270 u100 100) 108),(R Z7768 u128 128),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,Z3265⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R (R Z5092 u14 14) u22 22) u100 100),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u91 Z1422 91),Z6740,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u57 Z2497 57),Z3863⟩,⟨⟨(R Z612 u80 80),(R (R Z5433 u22 22) u100 100),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1597 91),Z7125,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2748 u85 85),Z4244⟩,⟨⟨(R (R Z909 u22 22) u146 146),Z5994,(R (R Z909 u22 22) u146 146),(R (R Z909 u22 22) u146 146)⟩,⟨(R u101 Z1932 101),(R Z7376 u128 128),(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u121 Z2976 121),Z4552⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4857 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6557,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2320 101),(R Z7817 u128 128),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3403⟩,⟨⟨(R u65 Z450 65),(R Z5135 u14 14),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1495 u85 85),Z6777,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R Z2567 u52 52),(R (R Z4012 u8 8) u100 100)⟩,⟨⟨(R (R (R Z719 u70 70) u80 80) u110 110),(R Z5501 u22 22),(R (R (R Z719 u70 70) u80 80) u110 110),(R (R (R Z719 u70 70) u80 80) u110 110)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7165,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2824,Z4312⟩,⟨⟨(R u27 Z945 27),(R Z6028 u128 128),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u168 168),(R Z7530 u128 128),(R (R (R Z2033 u8 8) u38 38) u168 168),(R (R (R Z2033 u8 8) u38 38) u168 168)⟩,(R (R Z3073 u44 44) u52 52),Z4624⟩⟩,⟨⟨⟨Z161,(R Z4953 u22 22),Z161,Z161⟩,⟨Z1358,Z6590,Z1358,Z1358⟩,(R Z2404 u175 175),Z3577⟩,⟨⟨Z504,(R Z5192 u14 14),Z504,Z504⟩,⟨Z1535,Z6845,Z1535,Z1535⟩,Z2594,Z4096⟩,⟨⟨Z765,(R Z5715 u100 100),Z765,Z765⟩,⟨(R Z1762 u100 100),Z7249,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R u120 (R Z2909 u88 88) 120) u128 128),Z4388⟩,⟨⟨(R u24 Z1006 24),Z6201,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u46 Z2122 46),Z7692,(R u46 Z2122 46),(R u46 Z2122 46)⟩,(R u121 Z3138 121),Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4761 u8 8) u14 14),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1148,Z6370,Z1148,Z1148⟩,⟨Z2207,Z7738,Z2207,Z2207⟩,Z3211⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u135 135),(R Z5061 u14 14),(R (R (R Z323 u5 5) u8 8) u135 135),(R (R (R Z323 u5 5) u8 8) u135 135)⟩,⟨Z1394,Z6682,Z1394,Z1394⟩,Z2443,Z3789⟩,⟨⟨(R u16 Z570 16),Z5371,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u27 Z1565 27),Z7051,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2700,(R Z4180 u14 14)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5801,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u37 Z1879 37),Z7345,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z2948 57),Z4492⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z4810 u8 8) u22 22),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u24 Z1206 24),Z6522,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u108 (R Z2274 u100 100) 108),(R Z7775 u128 128),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,Z3271⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(R (R Z5099 u14 14) u22 22),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R u91 Z1426 91),(R Z6747 u128 128),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u121 Z2525 121),Z3876⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u141 141),(R Z5462 u22 22),(R (R (R Z640 u5 5) u14 14) u141 141),(R (R (R Z640 u5 5) u14 14) u141 141)⟩,⟨(R u24 (R u16 Z1620 16) 24),Z7132,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,(R (R (R (R Z2777 u22 22) u38 38) u56 56) u182 182),Z4260⟩,⟨⟨Z924,Z5999,Z924,Z924⟩,⟨(R u37 Z1959 37),(R Z7396 u128 128),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2980 121),(R Z4568 u100 100)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4883 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1324,Z6562,Z1324,Z1324⟩,⟨(R u46 Z2335 46),(R Z7852 u128 128),(R u46 Z2335 46),(R u46 Z2335 46)⟩,Z3437⟩,⟨⟨Z475,(R Z5141 u14 14),Z475,Z475⟩,⟨Z1504,Z6801,Z1504,Z1504⟩,Z2573,(R Z4028 u8 8)⟩,⟨⟨(R u16 Z725 16),(R Z5511 u100 100),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z7172 u128 128),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u120 Z2833 120),(R Z4328 u22 22)⟩,⟨⟨(R u91 Z967 91),Z6114,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u120 Z2051 120),Z7537,(R u120 Z2051 120),(R u120 Z2051 120)⟩,(R u116 (R u108 Z3092 108) 116),Z4648⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u132 132),(R Z4960 u22 22),(R (R Z166 u8 8) u132 132),(R (R Z166 u8 8) u132 132)⟩,⟨(R u27 Z1369 27),(R Z6598 u128 128),(R u27 Z1369 27),(R u27 Z1369 27)⟩,Z2411,Z3591⟩,⟨⟨Z509,(R Z5215 u22 22),Z509,Z509⟩,⟨Z1540,Z6851,Z1540,Z1540⟩,(R u116 Z2621 116),Z4120⟩,⟨⟨(R Z771 u80 80),Z5724,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1771,Z7257,Z1771,Z1771⟩,(R u57 Z2928 57),Z4404⟩,⟨⟨(R u116 Z1025 116),Z6226,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u46 Z2136 46),Z7700,(R u46 Z2136 46),(R u46 Z2136 46)⟩,(R u121 Z3149 121),(R (R Z4733 u8 8) u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4744 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1036 u88 88),Z6254,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u108 Z2159 108),Z7709,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u46 Z3166 46)⟩,⟨⟨Z184,Z4972,Z184,Z184⟩,⟨(R u91 Z1381 91),Z6612,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2424,Z3721⟩,⟨⟨(R u27 Z531 27),(R Z5319 u22 22),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1546,Z6860,Z1546,Z1546⟩,Z2646,(R Z4136 u14 14)⟩,⟨⟨(R u16 Z783 16),Z5741,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1791 u163 163),Z7269,(R Z1791 u163 163),(R Z1791 u163 163)⟩,(R u121 Z2933 121),(R Z4432 u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4777 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1155 24),Z6394,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u108 Z2255 108),Z7746,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3237⟩,⟨⟨Z347,(R Z5074 u14 14),Z347,Z347⟩,⟨(R u27 Z1399 27),(R Z6705 u128 128),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u46 (R u16 Z2451 16) 46),Z3837⟩,⟨⟨Z593,Z5402,Z593,Z593⟩,⟨(R u91 Z1584 91),Z7087,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u37 Z2714 37),Z4204⟩,⟨⟨Z885,Z5852,Z885,Z885⟩,⟨(R u101 Z1891 101),Z7362,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2953 57),Z4520⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4816 u8 8) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56) u152 152),(R Z6530 u128 128),(R (R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56) u152 152),(R (R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56) u152 152)⟩,⟨(R u46 (R u37 Z2284 37) 46),(R Z7795 u128 128),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,Z3283⟩,⟨⟨(R u1 Z417 1),(R Z5108 u14 14),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u21 Z1455 21),Z6762,(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2551,Z3885⟩,⟨⟨Z665,(R (R Z5471 u22 22) u100 100),Z665,Z665⟩,⟨(R (R Z1653 u80 80) u88 88),Z7142,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u120 Z2790 120),Z4280⟩,⟨⟨Z932,Z6019,Z932,Z932⟩,⟨(R u37 Z1970 37),Z7519,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 (R u27 Z3012 27) 57),Z4592⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4901 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1345,(R Z6568 u128 128),Z1345,Z1345⟩,(R (R u46 (R (R Z2355 u14 14) u38 38) 46) u174 174),Z3515⟩,⟨⟨Z489,(R Z5165 u14 14),Z489,Z489⟩,⟨(R (R (R Z1526 u14 14) u22 22) u158 158),Z6834,(R (R (R Z1526 u14 14) u22 22) u158 158),(R (R (R Z1526 u14 14) u22 22) u158 158)⟩,(R u116 Z2581 116),(R Z4052 u14 14)⟩,⟨⟨(R u16 Z732 16),(R Z5550 u100 100),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1734 u38 38) u162 162),Z7207,(R (R Z1734 u38 38) u162 162),(R (R Z1734 u38 38) u162 162)⟩,(R u120 Z2841 120),(R Z4360 u22 22)⟩,⟨⟨(R u91 Z980 91),Z6150,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u57 Z2074 57),(R Z7545 u128 128),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u57 Z3111 57),Z4672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4753 u8 8) u14 14) u22 22),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u149 149),Z6288,(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u149 149),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u149 149)⟩,⟨(R Z2194 u44 44),Z7725,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u46 Z3178 46)⟩,⟨⟨(R Z192 u100 100),Z5010,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u91 Z1385 91),Z6620,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R Z2432 u103 103),Z3775⟩,⟨⟨(R u91 Z550 91),(R Z5324 u22 22),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1550,Z6876,Z1550,Z1550⟩,(R u120 (R u116 Z2678 116) 120),(R (R Z4150 u14 14) u100 100)⟩,⟨⟨(R (R u16 (R (R Z798 u8 8) u14 14) 16) u144 144),Z5752,(R (R u16 (R (R Z798 u8 8) u14 14) 16) u144 144),(R (R u16 (R (R Z798 u8 8) u14 14) 16) u144 144)⟩,⟨(R Z1815 u100 100),Z7285,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u121 Z2939 121),Z4448⟩⟩,⟨⟨⟨Z35,(R (R Z4799 u8 8) u22 22),Z35,Z35⟩,⟨(R u21 Z1164 21),Z6501,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z2262 108),(R Z7762 u128 128),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z352 u103 103),(R (R Z5089 u14 14) u22 22),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u27 Z1403 27),(R Z6710 u128 128),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2488,Z3859⟩,⟨⟨(R u108 Z606 108),(R Z5422 u22 22),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1591 91),Z7118,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u101 Z2734 101),Z4224⟩,⟨⟨(R (R Z905 u22 22) u146 146),Z5973,(R (R Z905 u22 22) u146 146),(R (R Z905 u22 22) u146 146)⟩,⟨(R u101 Z1899 101),Z7372,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2973 121),Z4536⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4849 u8 8) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6538,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2313 101),(R Z7811 u128 128),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3341⟩,⟨⟨(R u65 Z437 65),(R Z5131 u14 14),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1476,Z6771,Z1476,Z1476⟩,(R Z2563 u52 52),(R Z3994 u8 8)⟩,⟨⟨Z670,(R Z5489 u22 22),Z670,Z670⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z7150,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,Z2804,Z4296⟩,⟨⟨Z936,(R Z6025 u128 128),Z936,Z936⟩,⟨(R u37 Z1974 37),Z7526,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 (R u91 Z3038 91) 121),Z4612⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4909 u14 14),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1355,Z6572,Z1355,Z1355⟩,Z2392,Z3570⟩,⟨⟨Z500,(R Z5177 u14 14),Z500,Z500⟩,⟨Z1530,Z6839,Z1530,Z1530⟩,Z2586,Z4080⟩,⟨⟨Z761,Z5637,Z761,Z761⟩,⟨(R Z1759 u100 100),Z7240,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u120 Z2888 120),Z4376⟩,⟨⟨Z992,(R Z6166 u128 128),Z992,Z992⟩,⟨(R u121 Z2106 121),(R Z7565 u128 128),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z3132 121),Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4758 u8 8) u14 14) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u88 88),Z6364,(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R u108 Z2201 108),(R Z7732 u128 128),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z300,Z5041,Z300,Z300⟩,⟨(R u91 Z1390 91),Z6624,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u46 Z2437 46),Z3783⟩,⟨⟨(R u91 Z558 91),Z5333,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1559 27),(R Z6883 u128 128),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u116 Z2688 116),(R Z4164 u14 14)⟩,⟨⟨(R (R u16 (R (R Z803 u8 8) u14 14) 16) u144 144),(R Z5773 u100 100),(R (R u16 (R (R Z803 u8 8) u14 14) 16) u144 144),(R (R u16 (R (R Z803 u8 8) u14 14) 16) u144 144)⟩,⟨Z1831,(R Z7292 u128 128),Z1831,Z1831⟩,(R u121 Z2944 121),(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4806 u8 8) u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1197 u85 85) u88 88),Z6514,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u108 (R Z2271 u100 100) 108),Z7771,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,Z3267⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z5093 u14 14) u22 22),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u91 Z1423 91),Z6743,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u57 Z2499 57),Z3864⟩,⟨⟨Z618,(R (R Z5454 u22 22) u100 100),Z618,Z618⟩,⟨(R u91 Z1598 91),(R Z7127 u128 128),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2753,Z4248⟩,⟨⟨Z911,Z5996,Z911,Z911⟩,⟨(R u101 Z1934 101),Z7390,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u121 Z2977 121),(R Z4556 u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4858 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6558,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2322 101),Z7846,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3408⟩,⟨⟨Z459,(R Z5136 u14 14),Z459,Z459⟩,⟨(R Z1499 u85 85),(R Z6778 u128 128),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u116 Z2568 116),(R Z4016 u8 8)⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u110 110),(R Z5506 u22 22),(R (R (R Z721 u70 70) u80 80) u110 110),(R (R (R Z721 u70 70) u80 80) u110 110)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7166 u128 128),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R (R Z2827 u56 56) u183 183),(R Z4316 u22 22)⟩,⟨⟨(R u27 Z947 27),Z6101,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R (R (R (R Z2034 u8 8) u38 38) u56 56) u168 168),Z7531,(R (R (R (R Z2034 u8 8) u38 38) u56 56) u168 168),(R (R (R (R Z2034 u8 8) u38 38) u56 56) u168 168)⟩,(R Z3074 u52 52),Z4628⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u132 132),(R (R Z4956 u22 22) u100 100),(R (R Z162 u8 8) u132 132),(R (R Z162 u8 8) u132 132)⟩,⟨(R u27 Z1362 27),Z6592,(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R Z2406 u175 175),Z3578⟩,⟨⟨Z506,(R Z5193 u22 22),Z506,Z506⟩,⟨Z1537,Z6846,Z1537,Z1537⟩,(R Z2615 u52 52),Z4100⟩,⟨⟨Z766,(R Z5716 u100 100),Z766,Z766⟩,⟨Z1763,Z7254,Z1763,Z1763⟩,(R u57 Z2916 57),Z4392⟩,⟨⟨(R Z1013 u52 52),Z6202,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u46 Z2124 46),Z7694,(R u46 Z2124 46),(R u46 Z2124 46)⟩,(R u121 Z3142 121),Z4724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4765 u8 8) u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 (R u21 Z1149 21) 24),Z6371,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨Z2222,Z7739,Z2222,Z2222⟩,Z3219⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u135 135),(R Z5065 u14 14),(R (R (R Z324 u5 5) u8 8) u135 135),(R (R (R Z324 u5 5) u8 8) u135 135)⟩,⟨(R u27 Z1395 27),(R Z6686 u128 128),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u16 Z2444 16),Z3792⟩,⟨⟨(R u16 Z576 16),Z5372,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u27 Z1566 27),(R Z7052 u128 128),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u37 Z2703 37),(R Z4184 u14 14)⟩,⟨⟨(R u65 Z859 65),Z5816,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1880 37),(R Z7352 u128 128),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 Z2949 57),Z4496⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4811 u8 8) u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u24 (R (R Z1222 u8 8) u22 22) 24) u152 152),Z6523,(R (R u24 (R (R Z1222 u8 8) u22 22) 24) u152 152),(R (R u24 (R (R Z1222 u8 8) u22 22) 24) u152 152)⟩,⟨(R u108 (R Z2275 u100 100) 108),Z7788,(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,Z3274⟩,⟨⟨Z406,(R (R Z5100 u14 14) u22 22),Z406,Z406⟩,⟨(R u91 Z1427 91),Z6755,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2537,Z3879⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u141 141),(R Z5463 u22 22),(R (R (R Z642 u5 5) u14 14) u141 141),(R (R (R Z642 u5 5) u14 14) u141 141)⟩,⟨(R u24 Z1621 24),Z7134,(R u24 Z1621 24),(R u24 Z1621 24)⟩,(R (R (R Z2778 u22 22) u38 38) u182 182),Z4264⟩,⟨⟨Z926,Z6000,Z926,Z926⟩,⟨(R u37 Z1960 37),(R Z7397 u128 128),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2981 121),(R Z4572 u100 100)⟩⟩,⟨⟨⟨Z113,(R Z4884 u8 8),Z113,Z113⟩,⟨Z1329,Z6564,Z1329,Z1329⟩,(R u46 Z2341 46),Z3463⟩,⟨⟨(R (R Z480 u14 14) u138 138),(R Z5145 u14 14),(R (R Z480 u14 14) u138 138),(R (R Z480 u14 14) u138 138)⟩,⟨Z1507,Z6803,Z1507,Z1507⟩,Z2577,(R Z4032 u8 8)⟩,⟨⟨(R u16 Z726 16),Z5512,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7178,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u120 Z2834 120),(R (R Z4332 u22 22) u100 100)⟩,⟨⟨(R u91 Z970 91),Z6125,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u120 Z2053 120),(R Z7538 u128 128),(R u120 Z2053 120),(R u120 Z2053 120)⟩,(R u116 (R u108 Z3098 108) 116),Z4652⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u132 132),(R Z4964 u22 22),(R (R Z167 u8 8) u132 132),(R (R Z167 u8 8) u132 132)⟩,⟨(R u27 Z1377 27),(R Z6599 u128 128),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2414,Z3620⟩,⟨⟨Z510,(R Z5221 u22 22),Z510,Z510⟩,⟨Z1541,Z6853,Z1541,Z1541⟩,(R u116 Z2626 116),(R Z4124 u14 14)⟩,⟨⟨(R Z772 u80 80),Z5730,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1773,Z7262,Z1773,Z1773⟩,(R u57 Z2929 57),Z4412⟩,⟨⟨Z1029,(R Z6230 u128 128),Z1029,Z1029⟩,⟨(R u108 Z2145 108),Z7702,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z3150 121),(R Z4735 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4748 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R (R u21 (R Z1063 u5 5) 21) u22 22) u149 149),Z6258,(R (R (R u21 (R Z1063 u5 5) 21) u22 22) u149 149),(R (R (R u21 (R Z1063 u5 5) 21) u22 22) u149 149)⟩,⟨(R Z2168 u110 110),Z7710,(R Z2168 u110 110),(R Z2168 u110 110)⟩,(R u46 Z3172 46)⟩,⟨⟨(R Z189 u100 100),Z4978,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u91 Z1382 91),Z6617,(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2427,Z3722⟩,⟨⟨(R u91 Z544 91),(R Z5320 u22 22),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1547,Z6861,Z1547,Z1547⟩,(R u120 (R u116 Z2674 116) 120),(R Z4140 u14 14)⟩,⟨⟨(R u16 Z784 16),Z5745,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z1812 u100 100) u103 103),Z7270,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,(R u121 Z2934 121),Z4436⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4784 u8 8) u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1157 24),(R Z6398 u128 128),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u108 Z2256 108),(R Z7747 u128 128),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3251⟩,⟨⟨(R Z348 u103 103),(R Z5076 u14 14),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u27 Z1400 27),(R Z6706 u128 128),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u16 Z2455 16),Z3839⟩,⟨⟨(R u108 Z595 108),Z5415,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1585 91),Z7090,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u37 (R u21 Z2716 21) 37),Z4208⟩,⟨⟨Z892,Z5872,Z892,Z892⟩,⟨(R u101 Z1892 101),Z7367,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2954 57),Z4524⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4820 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6531 u128 128),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u46 (R u37 Z2285 37) 46),(R Z7796 u128 128),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,Z3337⟩,⟨⟨(R u1 Z424 1),(R Z5115 u14 14),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u21 Z1461 21),(R Z6763 u128 128),(R u21 Z1461 21),(R u21 Z1461 21)⟩,Z2558,(R (R Z3980 u8 8) u14 14)⟩,⟨⟨Z666,(R (R Z5472 u22 22) u100 100),Z666,Z666⟩,⟨(R (R Z1654 u88 88) u128 128),Z7143,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R u120 Z2792 120),Z4284⟩,⟨⟨Z933,Z6020,Z933,Z933⟩,⟨(R u37 Z1971 37),(R Z7521 u128 128),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 (R u27 Z3014 27) 57),Z4596⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4902 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1347,Z6569,Z1347,Z1347⟩,Z2382,Z3563⟩,⟨⟨Z492,(R Z5171 u14 14),Z492,Z492⟩,⟨Z1527,Z6836,Z1527,Z1527⟩,(R u116 Z2582 116),Z4060⟩,⟨⟨(R u16 Z733 16),Z5553,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R (R Z1735 u38 38) u162 162),Z7212,(R (R Z1735 u38 38) u162 162),(R (R Z1735 u38 38) u162 162)⟩,Z2850,(R Z4364 u22 22)⟩,⟨⟨(R u91 Z982 91),Z6158,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u121 Z2093 121),Z7559,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z3112 57),Z4676⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u129 129),(R (R Z4754 u8 8) u14 14),(R (R (R u1 Z18 1) u5 5) u129 129),(R (R (R u1 Z18 1) u5 5) u129 129)⟩,⟨Z1139,(R Z6290 u128 128),Z1139,Z1139⟩,⟨(R Z2195 u44 44),(R Z7726 u128 128),(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3180⟩,⟨⟨(R Z193 u100 100),Z5011,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u91 Z1387 91),Z6621,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R Z2433 u103 103),Z3776⟩,⟨⟨(R u91 Z554 91),(R Z5325 u22 22),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1552,(R Z6877 u128 128),Z1552,Z1552⟩,(R u120 (R u116 Z2680 116) 120),(R (R Z4152 u14 14) u100 100)⟩,⟨⟨(R (R u16 (R (R Z799 u8 8) u14 14) 16) u144 144),(R Z5768 u100 100),(R (R u16 (R (R Z799 u8 8) u14 14) 16) u144 144),(R (R u16 (R (R Z799 u8 8) u14 14) 16) u144 144)⟩,⟨Z1819,(R Z7286 u128 128),Z1819,Z1819⟩,(R u121 Z2940 121),Z4452⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z4800 u8 8) u22 22),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1193,Z6502,Z1193,Z1193⟩,⟨(R u108 Z2265 108),Z7766,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R Z3260 u128 128)⟩,⟨⟨Z386,(R (R Z5090 u14 14) u22 22),Z386,Z386⟩,⟨(R u27 Z1404 27),Z6738,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u57 Z2490 57),Z3861⟩,⟨⟨(R u108 Z607 108),(R Z5424 u22 22),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1592 91),Z7120,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u101 Z2738 101),Z4232⟩,⟨⟨(R (R Z906 u22 22) u146 146),Z5990,(R (R Z906 u22 22) u146 146),(R (R Z906 u22 22) u146 146)⟩,⟨(R u101 Z1901 101),Z7374,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2974 121),Z4544⟩⟩,⟨⟨⟨Z88,(R Z4852 u8 8),Z88,Z88⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6540,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2316 101),Z7815,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3343⟩,⟨⟨(R u65 Z441 65),(R Z5132 u14 14),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1483,Z6774,Z1483,Z1483⟩,(R Z2564 u52 52),(R Z3995 u8 8)⟩,⟨⟨Z703,(R Z5491 u22 22),Z703,Z703⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z7151 u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,Z2806,Z4304⟩,⟨⟨(R u27 Z938 27),(R Z6026 u128 128),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z2011,Z7528,Z2011,Z2011⟩,(R u121 (R u91 Z3040 91) 121),Z4616⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4911 u14 14) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1356,Z6581,Z1356,Z1356⟩,Z2401,Z3572⟩,⟨⟨Z501,(R Z5190 u14 14),Z501,Z501⟩,⟨Z1531,Z6840,Z1531,Z1531⟩,Z2587,(R Z4084 u100 100)⟩,⟨⟨Z763,(R Z5665 u100 100),Z763,Z763⟩,⟨(R Z1760 u100 100),Z7245,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u120 (R u116 Z2891 116) 120),Z4380⟩,⟨⟨(R u24 Z995 24),(R Z6167 u128 128),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z2112,(R Z7566 u128 128),Z2112,Z2112⟩,(R u121 Z3136 121),Z4700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4759 u8 8) u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1146 u70 70) u85 85),Z6366,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u108 Z2203 108),Z7733,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R (R (R Z321 u5 5) u8 8) u135 135),Z5056,(R (R (R Z321 u5 5) u8 8) u135 135),(R (R (R Z321 u5 5) u8 8) u135 135)⟩,⟨(R u91 Z1392 91),(R Z6626 u128 128),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u46 Z2438 46),Z3784⟩,⟨⟨Z560,Z5339,Z560,Z560⟩,⟨(R u27 Z1560 27),Z7045,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u120 (R u116 Z2691 116) 120),(R Z4168 u14 14)⟩,⟨⟨Z830,(R Z5788 u100 100),Z830,Z830⟩,⟨(R (R Z1839 u44 44) u52 52),Z7312,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u121 Z2945 121),Z4480⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z4807 u8 8) u22 22),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R Z1198 u85 85) u88 88),Z6516,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u108 Z2272 108),Z7773,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3268⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R (R Z5095 u14 14) u22 22),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u91 Z1424 91),Z6745,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u121 Z2519 121),Z3873⟩,⟨⟨Z634,(R Z5457 u22 22),Z634,Z634⟩,⟨Z1606,Z7128,Z1606,Z1606⟩,Z2758,Z4252⟩,⟨⟨Z914,Z5997,Z914,Z914⟩,⟨(R u101 Z1937 101),(R Z7391 u128 128),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2978 121),(R Z4560 u100 100)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4859 u8 8) u100 100),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1307,Z6559,Z1307,Z1307⟩,⟨(R Z2325 u110 110),(R Z7847 u128 128),(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3432⟩,⟨⟨Z462,(R (R Z5138 u14 14) u100 100),Z462,Z462⟩,⟨Z1500,Z6797,Z1500,Z1500⟩,(R u116 Z2570 116),(R Z4020 u8 8)⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u110 110),(R Z5507 u22 22),(R (R (R Z723 u70 70) u80 80) u110 110),(R (R (R Z723 u70 70) u80 80) u110 110)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7170,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R (R Z2829 u56 56) u183 183),(R Z4320 u22 22)⟩,⟨⟨(R u27 Z954 27),Z6102,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168),Z7534,(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168),(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168)⟩,(R (R Z3076 u44 44) u52 52),Z4640⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u132 132),(R Z4958 u22 22),(R (R Z163 u8 8) u132 132),(R (R Z163 u8 8) u132 132)⟩,⟨(R u27 Z1367 27),Z6594,(R u27 Z1367 27),(R u27 Z1367 27)⟩,(R Z2408 u175 175),Z3579⟩,⟨⟨Z507,(R (R Z5212 u22 22) u100 100),Z507,Z507⟩,⟨Z1538,(R Z6847 u128 128),Z1538,Z1538⟩,(R Z2616 u52 52),Z4112⟩,⟨⟨Z768,Z5718,Z768,Z768⟩,⟨Z1765,Z7255,Z1765,Z1765⟩,(R u57 Z2918 57),Z4396⟩,⟨⟨Z1018,Z6222,Z1018,Z1018⟩,⟨(R u46 Z2134 46),(R Z7696 u128 128),(R u46 Z2134 46),(R u46 Z2134 46)⟩,(R u121 Z3143 121),Z4728⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4766 u8 8) u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 (R u21 Z1150 21) 24),Z6372,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u108 Z2250 108),(R Z7740 u128 128),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3221⟩,⟨⟨Z331,(R Z5066 u14 14),Z331,Z331⟩,⟨(R u27 Z1396 27),(R Z6688 u128 128),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u16 Z2445 16),Z3830⟩,⟨⟨(R u16 Z577 16),(R Z5375 u100 100),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u27 Z1570 27),Z7060,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u37 Z2706 37),(R Z4188 u14 14)⟩,⟨⟨(R u65 Z866 65),Z5829,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1885 37),Z7354,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2950 57),Z4508⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4812 u8 8) u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R u24 (R Z1223 u22 22) 24) u56 56) u152 152),Z6524,(R (R (R u24 (R Z1223 u22 22) 24) u56 56) u152 152),(R (R (R u24 (R Z1223 u22 22) 24) u56 56) u152 152)⟩,⟨Z2276,Z7789,Z2276,Z2276⟩,Z3276⟩,⟨⟨(R u1 Z408 1),(R (R Z5101 u14 14) u22 22),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1428 91),Z6756,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2541,Z3880⟩,⟨⟨(R (R (R Z643 u5 5) u14 14) u141 141),(R (R Z5465 u22 22) u100 100),(R (R (R Z643 u5 5) u14 14) u141 141),(R (R (R Z643 u5 5) u14 14) u141 141)⟩,⟨(R u16 Z1622 16),Z7135,(R u16 Z1622 16),(R u16 Z1622 16)⟩,(R (R (R (R Z2779 u22 22) u38 38) u56 56) u182 182),Z4268⟩,⟨⟨Z927,Z6009,Z927,Z927⟩,⟨(R u37 Z1961 37),Z7513,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2982 121),(R Z4580 u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4886 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1330,(R Z6565 u128 128),Z1330,Z1330⟩,(R (R u46 (R (R Z2351 u14 14) u38 38) 46) u174 174),Z3508⟩,⟨⟨(R (R Z481 u14 14) u138 138),(R Z5146 u14 14),(R (R Z481 u14 14) u138 138),(R (R Z481 u14 14) u138 138)⟩,⟨Z1513,(R Z6805 u128 128),Z1513,Z1513⟩,(R u116 Z2578 116),(R Z4040 u8 8)⟩,⟨⟨(R u16 Z727 16),(R Z5532 u100 100),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7180,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u120 Z2836 120),(R Z4336 u22 22)⟩,⟨⟨(R u91 Z973 91),Z6130,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u120 Z2057 120),Z7541,(R u120 Z2057 120),(R u120 Z2057 120)⟩,Z3105,Z4656⟩⟩,⟨⟨⟨Z172,(R Z4965 u22 22),Z172,Z172⟩,⟨(R u91 Z1378 91),(R Z6600 u128 128),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2418,Z3652⟩,⟨⟨Z511,(R Z5313 u22 22),Z511,Z511⟩,⟨Z1542,Z6854,Z1542,Z1542⟩,(R u116 Z2627 116),(R Z4128 u14 14)⟩,⟨⟨(R Z773 u80 80),Z5735,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1787 u163 163),Z7263,(R Z1787 u163 163),(R Z1787 u163 163)⟩,(R u121 Z2930 121),Z4416⟩,⟨⟨(R u116 Z1030 116),(R Z6231 u128 128),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u108 Z2147 108),Z7703,(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3155,(R (R Z4736 u8 8) u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23732 ok23732)
