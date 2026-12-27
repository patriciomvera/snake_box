import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s22209 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1035935128759353396) (lf 155655) (lf 155655)) (node (lf 132504104607919) (lf 7084360464600666636328) (lf 132504104607919) (lf 132504104607919)) (lf 8657838175) (lf 3227925)) (node (node (lf 96766755176584) (lf 1117015862219309152) (lf 96766755176584) (lf 96766755176584)) (node (lf 1531963) (lf 1080987068756918336) (lf 1531963) (lf 1531963)) (lf 139104396091627) (lf 3514795)) (node (node (lf 122608365592731) (lf 837764098355052588) (lf 122608365592731) (lf 122608365592731)) (node (lf 827477) (lf 1622152) (lf 827477) (lf 827477)) (lf 7852433461) (lf 139647641542782)) (node (node (lf 92919941079177) (lf 8264916049926136627228) (lf 92919941079177) (lf 92919941079177)) (node (lf 16711950549) (lf 9445795899922336022554) (lf 16711950549) (lf 16711950549)) (lf 115457138711704186634747998) (lf 1144001176099864606))) (node (node (node (lf 1597587) (lf 954870336271843392) (lf 1597587) (lf 1597587)) (node (lf 483379) (lf 9150620980841263448104) (lf 483379) (lf 483379)) (lf 7315693667) (lf 3244331)) (node (node (lf 5838725143) (lf 131956831510630) (lf 5838725143) (lf 5838725143)) (node (lf 12953493677) (lf 9298276022413756923988) (lf 12953493677) (lf 12953493677)) (lf 1957999) (lf 3375481)) (node (node (lf 6510092313) (lf 1008911879311720512) (lf 6510092313) (lf 6510092313)) (node (lf 1925327) (lf 9445471633052583362572) (lf 1925327) (lf 1925327)) (lf 2040055) (lf 131951597019160)) (node (node (lf 3288703013) (lf 1080980469271134236) (lf 3288703013) (lf 3288703013)) (node (lf 14967087323) (lf 1153030368070205488) (lf 14967087323) (lf 14967087323)) (lf 70927023841401) (lf 1026927928699289640))) (node (node (node (lf 92919001325703) (lf 1144021520621748288) (lf 92919001325703) (lf 92919001325703)) (node (lf 2023609) (lf 1080980470344876076) (lf 2023609) (lf 2023609)) (lf 131407143297191) (lf 3440955)) (node (node (lf 32437673631771) (lf 1144050654123114616) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362592315) (lf 1144052859924365436) (lf 4362592315) (lf 4362592315)) (lf 9372026984762365821102) (lf 3441023)) (node (node (lf 99517145063587) (lf 1117015862554853472) (lf 99517145063587) (lf 99517145063587)) (node (lf 16040714439) (lf 9445723834631716569100) (lf 16040714439) (lf 16040714439)) (lf 16980599019) (lf 1008913529384468508)) (node (node (lf 11611185293) (lf 1117024659453181980) (lf 11611185293) (lf 11611185293)) (node (lf 12839492372788973043740) (lf 140752253354076) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304358904001) (lf 954870334929666092))) (node (node (node (lf 95118293082253) (lf 1144030866671910996) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362543145) (lf 9372080991117006307372) (lf 4362543145) (lf 4362543145)) (lf 1925227) (lf 3244363)) (node (node (lf 51129237069837) (lf 1134992877669023772) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325167) (lf 12013928496) (lf 17114325167) (lf 17114325167)) (lf 2007219) (lf 105562781081664)) (node (node (lf 3154452519) (lf 8412426952121298173980) (lf 3154452519) (lf 3154452519)) (node (lf 12618104422856248672278) (lf 14898937870) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 139105067180253) (lf 878300893987373086)) (node (node (lf 1071961176731410598) (lf 9150611968144450551838) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 69825364418591) (lf 3318163) (lf 954870335063883822)))) (node (node (node (node (lf 1138821) (lf 1116999922052169780) (lf 1138821) (lf 1138821)) (node (lf 132503030833321) (lf 9371810772940340330536) (lf 132503030833321) (lf 132503030833321)) (lf 17248821471) (lf 3244315)) (node (node (lf 14161240211) (lf 1144037459983581280) (lf 14161240211) (lf 14161240211)) (node (lf 16845889723) (lf 1117024661869101120) (lf 16845889723) (lf 16845889723)) (lf 139104396091597) (lf 3244397)) (node (node (lf 122058542669978) (lf 1008900884195442732) (lf 122058542669978) (lf 122058542669978)) (node (lf 1035941177349128326) (lf 15838806124) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16712114357) (lf 774702708119928856)) (node (node (lf 101716168319113) (lf 7822203199355556839452) (lf 101716168319113) (lf 101716168319113)) (node (lf 136354475983060) (lf 13288898596) (lf 136354475983060) (lf 136354475983060)) (lf 141304358985967) (lf 810740301231980584))) (node (node (node (lf 11074084997) (lf 1008913531800387648) (lf 11074084997) (lf 11074084997)) (node (lf 1466515) (lf 9298275998224501112872) (lf 1466515) (lf 1466515)) (lf 7852630117) (lf 3211569)) (node (node (lf 14429659287) (lf 1135033559263707238) (lf 14429659287) (lf 14429659287)) (node (lf 16980123821) (lf 1135039062526099552) (lf 16980123821) (lf 16980123821)) (lf 110621361574202983892762670) (lf 3473785)) (node (node (lf 811043) (lf 1135012668878323776) (lf 811043) (lf 811043)) (node (lf 1925339) (lf 8707655913298387664908) (lf 1925339) (lf 1925339)) (lf 2039929) (lf 1134990678310223896)) (node (node (lf 7315234853) (lf 8265105201110486532124) (lf 7315234853) (lf 7315234853)) (node (lf 14967070931) (lf 130853695766576) (lf 14967070931) (lf 14967070931)) (lf 70927023808577) (lf 131954482937896))) (node (node (node (lf 6198790635083801870468) (lf 1008922877850550356) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1564839) (lf 9150548925446248644652) (lf 1564839) (lf 1564839)) (lf 1108016365720617126) (lf 3408193)) (node (node (lf 102815008792731) (lf 711654512695427100) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341791) (lf 1112473779751305228) (lf 4228341791) (lf 4228341791)) (lf 132507192107185) (lf 86871083409438)) (node (node (lf 99517145063557) (lf 1117018061578109028) (lf 99517145063557) (lf 99517145063557)) (node (lf 14698586323) (lf 9445795892225754628108) (lf 14698586323) (lf 14698586323)) (lf 17114816699) (lf 1035935127148740636)) (node (node (lf 1433647) (lf 6346436652957855711262) (lf 1433647) (lf 1433647)) (node (lf 139103322218653) (lf 130857722298476) (lf 139103322218653) (lf 139103322218653)) (lf 141304224686305) (lf 1026927928967725100))) (node (node (node (lf 7527046286980976582794) (lf 1035945571368353878) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8120639513) (lf 9150593962542034059310) (lf 8120639513) (lf 8120639513)) (lf 876643) (lf 3408215)) (node (node (lf 6241361933) (lf 1008893187614048286) (lf 6241361933) (lf 6241361933)) (node (lf 11806492703664705568816) (lf 14764703795) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 2056403) (lf 123154967126112)) (node (node (lf 11342766215) (lf 6420223628153316507676) (lf 11342766215) (lf 11342766215)) (node (lf 14430134423) (lf 90170288537626) (lf 14430134423) (lf 14430134423)) (lf 141304224719069) (lf 954849991749959710)) (node (node (lf 35737416622125) (lf 1135039058096914462) (lf 35737416622125) (lf 35737416622125)) (lf 105785658223678075989245982) (lf 3178765) (lf 1116988374428614702)))) (node (node (node (node (lf 1138823) (lf 864793392365174842) (lf 1138823) (lf 1138823)) (node (lf 106114751733905) (lf 1080987067146305576) (lf 106114751733905) (lf 106114751733905)) (lf 13060772241828668530722) (lf 3277089)) (node (node (lf 5704687641) (lf 131956697292900) (lf 5704687641) (lf 5704687641)) (node (lf 12953542813) (lf 9372062987713613070400) (lf 12953542813) (lf 12953542813)) (lf 139104127590573) (lf 3285391)) (node (node (lf 4362330141) (lf 1135001673762045996) (lf 4362330141) (lf 4362330141)) (node (lf 181426532859982) (lf 6493947545257412608012) (lf 181426532859982) (lf 181426532859982)) (lf 16443547861) (lf 878307490654584856)) (node (node (lf 792726454291169416) (lf 9150368772665060474908) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 136354475983000) (lf 130852890460196) (lf 136354475983000) (lf 136354475983000)) (lf 140204578824415) (lf 878307491728326696))) (node (node (node (lf 2617368583) (lf 1035935129564659776) (lf 2617368583) (lf 2617368583)) (node (lf 16443154597) (lf 9150368781461153497132) (lf 16443154597) (lf 16443154597)) (lf 134156258156770) (lf 3424565)) (node (node (lf 14429708439) (lf 136355549110392) (lf 14429708439) (lf 14429708439)) (node (lf 16980025501) (lf 9372081019704308629600) (lf 16980025501) (lf 16980025501)) (lf 132507192058031) (lf 3375485)) (node (node (lf 1351717) (lf 1135023663994601556) (lf 1351717) (lf 1351717)) (node (lf 15906611405) (lf 1153030365654286348) (lf 15906611405) (lf 15906611405)) (lf 17249018041) (lf 756690508633669660)) (node (node (lf 59926672416781) (lf 9150593952646429409308) (lf 59926672416781) (lf 59926672416781)) (node (lf 16846119067) (lf 14899789918) (lf 16846119067) (lf 16846119067)) (lf 70926889394241) (lf 1135014319756378152))) (node (node (node (lf 756688309946753158) (lf 1035944475614822484) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 2023591) (lf 9298167914032467279916) (lf 2023591) (lf 2023591)) (lf 6913040425) (lf 3178821)) (node (node (lf 8043618171440365453450) (lf 837755302262030364) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953575611) (lf 1112510063635562508) (lf 12953575611) (lf 12953575611)) (lf 140753663541424) (lf 94567664803884)) (node (node (lf 125906229436549) (lf 139654084034686) (lf 125906229436549) (lf 125906229436549)) (node (lf 14698569875) (lf 11006148622) (lf 14698569875) (lf 14698569875)) (lf 14020102025499227619436) (lf 1116999920441557020)) (node (node (lf 4228243471) (lf 8264916051025648255006) (lf 4228243471) (lf 4228243471)) (lf 9298167940976811344028) (lf 141303956250817) (lf 131954482970668))) (node (node (node (lf 1216014783430647814) (lf 1135024763170685014) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 16711622837) (lf 9150611976940543574062) (lf 16711622837) (lf 16711622837)) (lf 16040943843) (lf 3178845)) (node (node (lf 14832345229) (lf 1134993977180651550) (lf 14832345229) (lf 14832345229)) (node (lf 12953526449) (lf 15973376110) (lf 12953526449) (lf 12953526449)) (lf 2007157) (lf 126453502009446)) (node (node (lf 15503581351) (lf 8412471988117571960860) (lf 15503581351) (lf 15503581351)) (node (lf 122609976631495) (lf 8191147086930162090010) (lf 122609976631495) (lf 122609976631495)) (lf 17249050845) (lf 1026927928028200990)) (node (node (lf 1369129474381430828) (lf 8412490009113151242280) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 9371954918371161194702) (lf 3293453) (lf 878307492533633076)))) (node (node (node (node (lf 1204363) (lf 1026927929907249210) (lf 1204363) (lf 1204363)) (node (lf 8855301943827497320616) (lf 8486529186987256873000) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 15504007331) (lf 3326245)) (node (node (lf 1243039680132513816) (lf 1135032459752079460) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 16980074677) (lf 9298185950421209350228) (lf 16980074677) (lf 16980074677)) (lf 8855504637150434525356) (lf 3359091)) (node (node (lf 6510092319) (lf 1116988374764159022) (lf 6510092319) (lf 6510092319)) (node (lf 1925325) (lf 6493992581253686394892) (lf 1925325) (lf 1925325)) (lf 991351) (lf 1008889888743620632)) (node (node (lf 1342130966160048162) (lf 9150422815860589019164) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 6241869851) (lf 13288996912) (lf 6241869851) (lf 6241869851)) (lf 9445881521099733975230) (lf 963877533915988008))) (node (node (node (lf 13355901063) (lf 1116999922857476160) (lf 13355901063) (lf 13355901063)) (node (lf 1515699) (lf 9150449846254446313516) (lf 1515699) (lf 1515699)) (lf 1099008066820260004) (lf 3424567)) (node (node (lf 10268893321) (lf 139654083993726) (lf 10268893321) (lf 10268893321)) (node (lf 1135012671697289372) (lf 1117024664419237990) (lf 1135012671697289372) (lf 1135012671697289372)) (lf 140203773452463) (lf 3539325)) (node (node (lf 55528894341157) (lf 1144031962760986710) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449862223) (lf 130851279847436) (lf 7449862223) (lf 7449862223)) (lf 8389615723) (lf 864776899690758172)) (node (node (lf 130304007577765) (lf 9298185919634883772444) (lf 130304007577765) (lf 130304007577765)) (node (lf 53332555767837) (lf 1153042464174506076) (lf 53332555767837) (lf 53332555767837)) (lf 141304358969585) (lf 878297596391964716))) (node (node (node (lf 1155085) (lf 1117009268907638868) (lf 1155085) (lf 1155085)) (node (lf 4362543157) (lf 1135039059036438572) (lf 4362543157) (lf 4362543157)) (lf 991333) (lf 3293509)) (node (node (lf 1946378253) (lf 1026906486611935260) (lf 1946378253) (lf 1946378253)) (node (lf 12819325103) (lf 12013748250) (lf 12819325103) (lf 12819325103)) (lf 2023669) (lf 98965711314996)) (node (node (lf 8412526037914533249156) (lf 1080949682676662296) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14832804051) (lf 1622030) (lf 14832804051) (lf 14832804051)) (lf 14020102025498824900700) (lf 756691608145297438)) (node (node (lf 104465417232550) (lf 8264925058224903012382) (lf 104465417232550) (lf 104465417232550)) (lf 1826911) (lf 9482770506747171569856) (lf 1144021519279570988))) (node (node (node (lf 9731932296) (lf 1035951068926492768) (lf 9731932296) (lf 9731932296)) (node (lf 12416524441) (lf 1080980471284400186) (lf 12416524441) (lf 12416524441)) (lf 1639378441399517284) (lf 3211615)) (node (node (lf 6375596059) (lf 837761899331797032) (lf 6375596059) (lf 6375596059)) (node (lf 1153027620231119024) (lf 1114126) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 8121131061) (lf 136349106659448)) (node (node (lf 3288670245) (lf 9297915703657241051164) (lf 3288670245) (lf 3288670245)) (node (lf 14430150809) (lf 120956614574106) (lf 14430150809) (lf 14430150809)) (lf 16980484317) (lf 1116979578335592478)) (node (node (lf 106114751783081) (lf 8412499016312405999656) (lf 106114751783081) (lf 106114751783081)) (lf 9371954918370892693662) (lf 3260687) (lf 1008913530995081268))))) (node (node (node (node (node (lf 286727) (lf 131953476067380) (lf 286727) (lf 286727)) (node (lf 132503030849681) (lf 1080966176425066536) (lf 132503030849681) (lf 132503030849681)) (lf 8657838173) (lf 3277077)) (node (node (lf 221203) (lf 1117015865977405536) (lf 221203) (lf 221203)) (node (lf 8254873627) (lf 9150593972437638709312) (lf 8254873627) (lf 8254873627)) (lf 139104396091621) (lf 3309923)) (node (node (lf 104464276209814) (lf 864785696119324716) (lf 104464276209814) (lf 104464276209814)) (node (lf 21744091220) (lf 120959567724636) (lf 21744091220) (lf 21744091220)) (lf 16980582645) (lf 139651064135806)) (node (node (lf 97318121824393) (lf 1080958479038251036) (lf 97318121824393) (lf 97318121824393)) (node (lf 15101239449) (lf 96768029491236) (lf 15101239449) (lf 15101239449)) (lf 115457138711704186634747966) (lf 774711504212951080))) (node (node (node (lf 1597603) (lf 963875882702389312) (lf 1597603) (lf 1597603)) (node (lf 1482931) (lf 1117024660258488360) (lf 1482931) (lf 1482931)) (lf 893029) (lf 3309867)) (node (node (lf 10268893331) (lf 131956831969382) (lf 10268893331) (lf 10268893331)) (node (lf 12953493661) (lf 9150621006130030886998) (lf 12953493661) (lf 12953493661)) (lf 69826438291503) (lf 3408249)) (node (node (lf 1297089471254331416) (lf 1026926277821235264) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1695883) (lf 96766418878476) (lf 1695883) (lf 1695883)) (lf 2089207) (lf 131954482806808)) (node (node (lf 3288702989) (lf 9150539909450900865052) (lf 3288702989) (lf 3288702989)) (node (lf 14832853203) (lf 120958090969136) (lf 14832853203) (lf 14832853203)) (lf 70927023841377) (lf 1035920282600914984))) (node (node (node (lf 84122371432581) (lf 963886877818667092) (lf 84122371432581) (lf 84122371432581)) (node (lf 1564851) (lf 9150539918246993887276) (lf 1564851) (lf 1564851)) (lf 1108016365720846534) (lf 3522875)) (node (node (lf 10404224882845128286226) (lf 1144050657881211000) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362592303) (lf 1466504) (lf 4362592303) (lf 4362592303)) (lf 9372026984762097385646) (lf 83572548526104)) (node (node (lf 125905424130211) (lf 1135030261064368224) (lf 125905424130211) (lf 125905424130211)) (node (lf 16040845519) (lf 8707863078881247084556) (lf 16040845519) (lf 16040845519)) (lf 16980599003) (lf 1026906486276390940)) (node (node (lf 15906218149) (lf 1135039057962696732) (lf 15906218149) (lf 15906218149)) (node (lf 12839492374438441811996) (lf 129757271130206) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304358772929) (lf 963877534184423468))) (node (node (node (lf 6346382602072256233604) (lf 1008923973604081750) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362543129) (lf 1080966176827719726) (lf 4362543129) (lf 4362543129)) (lf 7449976939) (lf 3260747)) (node (node (lf 237581) (lf 1144000076923781148) (lf 237581) (lf 237581)) (node (lf 17114325151) (lf 1153018270221000752) (lf 17114325151) (lf 17114325151)) (lf 2023651) (lf 107215269789760)) (node (node (lf 6912548903) (lf 1080950782456741916) (lf 6912548903) (lf 6912548903)) (node (lf 1540295949585891350) (lf 15838576654) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 16980599021) (lf 837756401438113822)) (node (node (lf 130854635823270) (lf 9298185920734395400222) (lf 130854635823270) (lf 130854635823270)) (lf 105784551419033653416149022) (lf 3449251) (lf 1026916381881040942)))) (node (node (node (node (lf 1204357) (lf 1135006071473012788) (lf 1204357) (lf 1204357)) (node (lf 106114751766673) (lf 8265096200508301541416) (lf 106114751766673) (lf 106114751766673)) (lf 17248821469) (lf 3277083)) (node (node (lf 945853788618670227) (lf 1144037463741677664) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 16845856923) (lf 1135039060378615872) (lf 16845856923) (lf 16845856923)) (lf 139104396091565) (lf 3309933)) (node (node (lf 122058542669974) (lf 1026915282704957484) (lf 122058542669974) (lf 122058542669974)) (node (lf 1035945575395639430) (lf 15973023854) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16980549861) (lf 810731505138958360)) (node (node (lf 101716705222793) (lf 8264925057125391384604) (lf 101716705222793) (lf 101716705222793)) (node (lf 123159665344664) (lf 120957285662756) (lf 123159665344664) (lf 123159665344664)) (lf 141304358985919) (lf 878300894658461736))) (node (node (node (lf 11074117765) (lf 1026926277485690944) (lf 11074117765) (lf 11074117765)) (node (lf 1482805) (lf 9372080988917983051816) (lf 1482805) (lf 1482805)) (lf 7315693605) (lf 3309873)) (node (node (lf 10671546515) (lf 1135033563021803622) (lf 10671546515) (lf 10671546515)) (node (lf 16980123805) (lf 1144046261780856928) (lf 16980123805) (lf 16980123805)) (lf 140203907735787) (lf 3539321)) (node (node (lf 11208532131) (lf 1144019868133081152) (lf 11208532131) (lf 11208532131)) (node (lf 1794187) (lf 9445525676248111906828) (lf 1794187) (lf 1794187)) (lf 8658034745) (lf 1135014318682636312)) (node (node (lf 7315234829) (lf 1080981568782778396) (lf 7315234829) (lf 7315234829)) (node (lf 16846151899) (lf 140749300564016) (lf 16846151899) (lf 16846151899)) (lf 70927023611969) (lf 1116985075893731368))) (node (node (node (lf 684626317392527492) (lf 1026937272601968724) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1564823) (lf 9371909854331165917228) (lf 1564823) (lf 1564823)) (lf 9076870067985174806694) (lf 3440961)) (node (node (lf 6862900449933387776138) (lf 756690508969213980) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8523341883) (lf 12013633548) (lf 8523341883) (lf 8523341883)) (lf 141303419363505) (lf 107212988088350)) (node (node (lf 125906229469349) (lf 1144039659342381156) (lf 125906229469349) (lf 125906229469349)) (node (lf 14295916691) (lf 792718200033984526) (lf 14295916691) (lf 14295916691)) (lf 9372081034554964132026) (lf 131951865454620)) (node (node (lf 3288719375) (lf 6420223629252828135454) (lf 3288719375) (lf 3288719375)) (node (lf 139103053717661) (lf 140753327095916) (lf 139103053717661) (lf 139103053717661)) (lf 141304224686273) (lf 1035922481624170540))) (node (node (node (lf 7527046286980775231620) (lf 131955757768790) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953526453) (lf 9298167915131978907694) (lf 12953526453) (lf 12953526453)) (lf 16040960235) (lf 3424599)) (node (node (lf 10537361549) (lf 1026907586123563038) (lf 10537361549) (lf 10537361549)) (node (lf 12953575601) (lf 14764925020) (lf 12953575601) (lf 12953575601)) (lf 1859795) (lf 123158389719136)) (node (node (lf 15503532199) (lf 6862945485923151052828) (lf 15503532199) (lf 15503532199)) (node (lf 14967038151) (lf 8117306067439661121562) (lf 14967038151) (lf 14967038151)) (lf 17249050869) (lf 954870333990141982)) (node (node (lf 35737416622121) (lf 6420241649148895789096) (lf 35737416622121) (lf 35737416622121)) (lf 140202833862871) (lf 3195149) (lf 1116999921649516590)))) (node (node (node (node (lf 1204359) (lf 954870335869190202) (lf 1204359) (lf 1204359)) (node (lf 132504104607913) (lf 9150593959243499175976) (lf 132504104607913) (lf 132504104607913)) (lf 15504023779) (lf 3195173)) (node (node (lf 5704687645) (lf 131956697751652) (lf 5704687645) (lf 5704687645)) (node (lf 16980123835) (lf 9372081002112122585152) (lf 16980123835) (lf 16980123835)) (lf 130307497500845) (lf 3309935)) (node (node (lf 6509813789) (lf 1144008873016803372) (lf 6509813789) (lf 6509813789)) (node (lf 1695949) (lf 891797398010150924) (lf 1695949) (lf 1695949)) (lf 16443547829) (lf 954846693215076376)) (node (node (lf 828759099802173576) (lf 9297942725255005323292) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 136354475966616) (lf 140748495257636) (lf 136354475966616) (lf 136354475966616)) (lf 140204578824383) (lf 954855489308098600))) (node (node (node (lf 10134560903) (lf 131954281373760) (lf 10134560903) (lf 10134560903)) (node (lf 1098979476296319140) (lf 1080966176693501996) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1099008066820260004) (lf 3522869)) (node (node (lf 14429642887) (lf 136355549569144) (lf 14429642887) (lf 14429642887)) (node (lf 16979959965) (lf 1080990369707769956) (lf 16979959965) (lf 16979959965)) (lf 140203907735759) (lf 3391869)) (node (node (lf 29140078370853) (lf 1144030863249358932) (lf 29140078370853) (lf 29140078370853)) (node (lf 14832738445) (lf 120955675049996) (lf 14832738445) (lf 14832738445)) (lf 1153058410315284664) (lf 774704907143184412)) (node (node (lf 59926403915789) (lf 9371954881531346681884) (lf 59926403915789) (lf 59926403915789)) (node (lf 9224371956933029675162) (lf 15839314028) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 70926620958785) (lf 1144006673658003496))) (node (node (node (lf 756688309946753156) (lf 131955623551060) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 2023575) (lf 9371954890327439704108) (lf 2023575) (lf 2023575)) (lf 991335) (lf 3195205)) (node (node (lf 8043618172539877081226) (lf 864776900026302492) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575599) (lf 1112511163147206668) (lf 12953575599) (lf 12953575599)) (lf 140753663525040) (lf 107213927612460)) (node (node (lf 6641602578041397330052) (lf 1135043455203901560) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8043744303020015894674) (lf 11811553294) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 14020102025499227619420) (lf 1134992877333479452)) (node (node (lf 7449468943) (lf 1080958479172468766) (lf 7449468943) (lf 7449468943)) (lf 9298167940976811278492) (lf 141303419248833) (lf 1116987274916986924))) (node (node (node (lf 1216014783430770703) (lf 1144031962425442390) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12953526441) (lf 9150620984139798331438) (lf 12953526441) (lf 12953526441)) (lf 16846282987) (lf 3195229)) (node (node (lf 120956816408716) (lf 1144001176435408926) (lf 120956816408716) (lf 120956816408716)) (node (lf 17248559289) (lf 1112511168515915868) (lf 17248559289) (lf 17248559289)) (lf 8389599349) (lf 126456924602470)) (node (node (lf 15503515783) (lf 8486258964412544385052) (lf 15503515783) (lf 15503515783)) (node (lf 9076798001593970114710) (lf 8781442897289941483546) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139104664527069) (lf 1035935127282958366)) (node (node (lf 1369129474381414440) (lf 1080958479843557416) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 8265145767599913156766) (lf 3326221) (lf 954870335466537012)))) (node (node (node (node (lf 1335435) (lf 1116994971498381370) (lf 1335435) (lf 1335435)) (node (lf 8855301943827497320592) (lf 1080989266169593896) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15772442787) (lf 3457321)) (node (node (lf 1237015) (lf 1135032463510175844) (lf 1237015) (lf 1237015)) (node (lf 12550774941) (lf 1080990368634028116) (lf 12550774941) (lf 12550774941)) (lf 9298240007368015970476) (lf 3391859)) (node (node (lf 4362313753) (lf 1008908580776837178) (lf 4362313753) (lf 4362313753)) (node (lf 1679499) (lf 90169349013516) (lf 1679499) (lf 1679499)) (lf 1040503) (lf 1026904287253135384)) (node (node (lf 1342130966965370924) (lf 9297996768450533867548) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 6376087635) (lf 990900781484572720) (lf 6376087635) (lf 6376087635)) (lf 9445881518900173848766) (lf 1008898684836642856))) (node (node (node (lf 13356032135) (lf 1135012668542779456) (lf 13356032135) (lf 13356032135)) (node (lf 1564857) (lf 9298023798844391161900) (lf 1564857) (lf 1564857)) (lf 134156258156708) (lf 3506487)) (node (node (lf 12416393353) (lf 139654084452478) (lf 12416393353) (lf 12416393353)) (node (lf 1135009372759752860) (lf 1135039062928752742) (lf 1135009372759752860) (lf 1135009372759752860)) (lf 9372026984762366017742) (lf 3359103)) (node (node (lf 10773348923201055662114) (lf 1026943870007279712) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 6375989263) (lf 140746884644876) (lf 6375989263) (lf 6375989263)) (lf 8389615675) (lf 878307490923020316)) (node (node (lf 11879686285) (lf 9371972895929856196636) (lf 11879686285) (lf 11879686285)) (node (lf 68725987057693) (lf 122060555403356) (lf 68725987057693) (lf 68725987057693)) (lf 141304358969569) (lf 878300894926897196))) (node (node (node (lf 17985404941) (lf 1135023663659057236) (lf 17985404941) (lf 17985404941)) (node (lf 3825639465) (lf 1144046258291195948) (lf 3825639465) (lf 3825639465)) (lf 8120999977) (lf 3342661)) (node (node (lf 6241361947) (lf 1035913685866692636) (lf 6241361947) (lf 6241361947)) (node (lf 12819325087) (lf 990890334647713818) (lf 12819325087) (lf 12819325087)) (lf 2056437) (lf 107214464483380)) (node (node (lf 8412526040113556504708) (lf 1080987066072563736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16443482325) (lf 120959567364110) (lf 16443482325) (lf 16443482325)) (lf 141304224768237) (lf 878294296917508126)) (node (node (lf 1071961176731410598) (lf 8264979101420431556638) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 69825498701911) (lf 9482770506746634698944) (lf 878300895061114926))) (node (node (node (lf 96766755176584) (lf 1035951072684589152) (lf 96766755176584) (lf 96766755176584)) (node (lf 16711622825) (lf 1080990366889197626) (lf 16711622825) (lf 16711622825)) (lf 1639370194860933164) (lf 3277151)) (node (node (lf 6375596047) (lf 1026913083681701928) (lf 6375596047) (lf 6375596047)) (node (lf 1630403) (lf 10335879194) (lf 1630403) (lf 1630403)) (lf 8389566565) (lf 136352529252472)) (node (node (lf 3825541157) (lf 9371702679952213475356) (lf 3825541157) (lf 3825541157)) (node (lf 16711950551) (lf 122056126218266) (lf 16711950551) (lf 16711950551)) (lf 9445872513900345131228) (lf 1116999920575774750)) (node (node (lf 97318524493969) (lf 8486285992607378423848) (lf 97318524493969) (lf 97318524493969)) (lf 9371950412022486253726) (lf 3293455) (lf 1026919680415924276))))) (node (node (node (node (node (lf 286739) (lf 131954483036212) (lf 286739) (lf 286739)) (node (lf 106114751766697) (lf 8265006128515753967656) (lf 106114751766697) (lf 106114751766697)) (lf 15101321437) (lf 3162395)) (node (node (lf 10403111059) (lf 1135030260728823904) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957909018) (lf 9298167925027583557696) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 132507057823949) (lf 3178861)) (node (node (lf 122056462254230) (lf 954857688666898476) (lf 122056462254230) (lf 122056462254230)) (node (lf 1035945575865442498) (lf 14765064284) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16712114405) (lf 711652313336627224)) (node (node (lf 101716705222821) (lf 9150359765465805717532) (lf 101716705222821) (lf 101716705222821)) (node (lf 16711852185) (lf 8117360116132747804708) (lf 16711852185) (lf 16711852185)) (lf 115457138711704186634616894) (lf 878296496611885096))) (node (node (node (lf 7158066364012550996100) (lf 963877535526600768) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1532083) (lf 1135039058768003112) (lf 1532083) (lf 1532083)) (lf 7315693605) (lf 3326251)) (node (node (lf 10671562903) (lf 1117019160754192486) (lf 10671562903) (lf 10671562903)) (node (lf 16980123829) (lf 9298185957018279116896) (lf 16980123829) (lf 16980123829)) (lf 13503516619794991923246) (lf 3424633)) (node (node (lf 1335331) (lf 131954281414720) (lf 1335331) (lf 1335331)) (node (lf 1794243) (lf 8117360102938608271372) (lf 1794243) (lf 1794243)) (lf 2023655) (lf 1116976279800709144)) (node (node (lf 7315267629) (lf 9298113862040845713436) (lf 7315267629) (lf 7315267629)) (node (lf 16846135515) (lf 122057602613296) (lf 16846135515) (lf 16846135515)) (lf 70927023841345) (lf 1035935127954047016))) (node (node (node (lf 92919001325701) (lf 963886881576763476) (lf 92919001325701) (lf 92919001325701)) (node (lf 1466535) (lf 9298113870836938735660) (lf 1466535) (lf 1466535)) (lf 1108016365720846502) (lf 3350935)) (node (node (lf 10404368998033204142098) (lf 1144052853146370172) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362592287) (lf 2023560) (lf 4362592287) (lf 4362592287)) (lf 9372022478413690945710) (lf 85771571781660)) (node (node (lf 125906229436579) (lf 1144037460319125600) (lf 125906229436579) (lf 125906229436579)) (node (lf 5839167571) (lf 8781650055176219508748) (lf 5839167571) (lf 5839167571)) (lf 16980598971) (lf 1026927927893983260)) (node (node (lf 130303739076749) (lf 9298275991627431346204) (lf 130303739076749) (lf 130303739076749)) (node (lf 139103322218709) (lf 130856782774366) (lf 139103322218709) (lf 139103322218709)) (lf 141304224751857) (lf 1008900883859898412))) (node (node (node (lf 7526974222789667537028) (lf 1026938372113596502) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8120705081) (lf 9150422825756193669166) (lf 8120705081) (lf 8120705081)) (lf 893035) (lf 3342667)) (node (node (lf 761885) (lf 783713206245113886) (lf 761885) (lf 761885)) (node (lf 1581121) (lf 1622195) (lf 1581121) (lf 1581121)) (lf 2023603) (lf 116561319952468)) (node (node (lf 6912598055) (lf 9371657643955939688476) (lf 6912598055) (lf 6912598055)) (node (lf 1540295950055694358) (lf 15972810766) (lf 1540295950055694358) (lf 1540295950055694358)) (lf 16980599005) (lf 864777999202385950)) (node (node (lf 1450033) (lf 9371972897029367824414) (lf 1450033) (lf 1450033)) (lf 105785658228184424664121374) (lf 3547567) (lf 1026927929101942830)))) (node (node (node (node (lf 1335429) (lf 1144013270727770164) (lf 1335429) (lf 1335429)) (node (lf 132504104607917) (lf 1080980470076440616) (lf 132504104607917) (lf 132504104607917)) (lf 140752589668572) (lf 3326235)) (node (node (lf 3557007385) (lf 1035953267949748324) (lf 3557007385) (lf 3557007385)) (node (lf 1126004372998078618) (lf 1144046259633373248) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 132507057627309) (lf 3342701)) (node (node (lf 999903581552459926) (lf 131952939237420) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8486466157489704943750) (lf 17180983424) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16980549845) (lf 878300893584719896)) (node (node (lf 6789194545579406164104) (lf 8486285986010308657180) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1117015867253227672) (lf 122056797306916) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 141304358887647) (lf 837761898996252712))) (node (node (node (lf 1105927) (lf 1026927930309902400) (lf 1105927) (lf 1105927)) (node (lf 11363716797751741530148) (lf 8486285994806401679404) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 130307497681061) (lf 3375413)) (node (node (lf 14429642899) (lf 1144040758518464614) (lf 14429642899) (lf 14429642899)) (node (lf 12148121757) (lf 9298276029010826690656) (lf 12148121757) (lf 12148121757)) (lf 140203907735783) (lf 3187075)) (node (node (lf 15235063971) (lf 1008922874427998292) (lf 15235063971) (lf 15235063971)) (node (lf 1925259) (lf 13288701964) (lf 1925259) (lf 1925259)) (lf 13872528070710259515448) (lf 1143997877564981272)) (node (node (lf 26941055082509) (lf 9371909845535072895004) (lf 26941055082509) (lf 26941055082509)) (node (lf 14967070875) (lf 8707854091473201627184) (lf 14967070875) (lf 14967070875)) (lf 70926889590881) (lf 1116999921246863400))) (node (node (node (lf 756683911430455428) (lf 1026937276360065108) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 2023615) (lf 1080987067414741036) (lf 2023615) (lf 2023615)) (lf 8121016421) (lf 3522881)) (node (node (lf 8043492070650799079562) (lf 774704907478728732) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8523341871) (lf 16577036300) (lf 8523341871) (lf 8523341871)) (lf 141303419347121) (lf 92368641548328)) (node (node (lf 125905424130181) (lf 136355549151352) (lf 125905424130181) (lf 125905424130181)) (node (lf 14698602707) (lf 10334978062) (lf 14698602707) (lf 14698602707)) (lf 2072701) (lf 131954482839580)) (node (node (lf 7449485359) (lf 1080956280149180446) (lf 7449485359) (lf 7449485359)) (node (lf 9298167940976811344076) (lf 140753461313646) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304224555201) (lf 1035935128222482476))) (node (node (node (lf 1215997190170861574) (lf 1117010364661170262) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 12416622761) (lf 9371954891426951331886) (lf 12416622761) (lf 12416622761)) (lf 15906726115) (lf 3490135)) (node (node (lf 121506572230797) (lf 131951999713310) (lf 121506572230797) (lf 121506572230797)) (node (lf 17248559295) (lf 14899634270) (lf 17248559295) (lf 17248559295)) (lf 1859763) (lf 125353990381668)) (node (node (lf 15503515811) (lf 7822176177757792567324) (lf 15503515811) (lf 15503515811)) (node (lf 14967038103) (lf 96767358402586) (lf 14967038103) (lf 14967038103)) (lf 141304224653533) (lf 1008893187278503966)) (node (node (lf 35737416605737) (lf 6862963506918730334248) (lf 35737416605737) (lf 35737416605737)) (lf 140202833862815) (lf 3244301) (lf 1135014320159031342)))) (node (node (node (node (lf 1335431) (lf 1008908580441292858) (lf 1335431) (lf 1335431)) (node (lf 132503030800529) (lf 9298167911833444024360) (lf 132503030800529) (lf 132503030800529)) (lf 15772459235) (lf 3227941)) (node (node (lf 1243039678521868306) (lf 1117018061242564708) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 12550840493) (lf 8412724220483030745172) (lf 12550840493) (lf 12550840493)) (lf 9298240007368016167116) (lf 3342703)) (node (node (lf 4362330137) (lf 1008901983707070510) (lf 4362330137) (lf 4362330137)) (node (lf 1679555) (lf 84671790792716) (lf 1679555) (lf 1679555)) (lf 16443416757) (lf 954870333587488792)) (node (node (lf 828759099802157192) (lf 9371729701549977747484) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1794139) (lf 8707854084876131860516) (lf 1794139) (lf 1794139)) (lf 140203773386943) (lf 954870334661230632))) (node (node (node (lf 11208302727) (lf 131954483134528) (lf 11208302727) (lf 11208302727)) (node (lf 466967) (lf 9150422824656682041388) (lf 466967) (lf 466967)) (lf 129757741858980) (lf 3359031)) (node (node (lf 7895918115861830975622) (lf 138554572365948) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864793395117523100) (lf 9150621013826612281444) (lf 864793395117523100) (lf 864793395117523100)) (lf 140203907735727) (lf 3416479)) (node (node (lf 55528357437477) (lf 1008923973939626070) (lf 55528357437477) (lf 55528357437477)) (node (lf 15906480269) (lf 122055186694156) (lf 15906480269) (lf 15906480269)) (lf 2056315) (lf 878296495806578716)) (node (node (lf 11879686309) (lf 1080989265364287516) (lf 11879686309) (lf 11879686309)) (node (lf 1810525) (lf 15973531758) (lf 1810525) (lf 1810525)) (lf 141304359002353) (lf 1144021519011135528))) (node (node (node (lf 1155211) (lf 131955624009812) (lf 1155211) (lf 1155211)) (node (lf 9076653869361316282518) (lf 9150611975841031946284) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 8121016361) (lf 3227973)) (node (node (lf 1286173) (lf 954848892573876252) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 1466382) (lf 12953575583) (lf 12953575583)) (lf 1007733) (lf 95667176431662)) (node (node (lf 8412526040113757855906) (lf 1144050654458658936) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1744981) (lf 999895880608120846) (lf 1744981) (lf 1744981)) (lf 14020102025499227553884) (lf 1135014318951071772)) (node (node (lf 131403519221927) (lf 9150359766565317345310) (lf 131403519221927) (lf 131403519221927)) (lf 9298154428528259072156) (lf 9482770506747171700960) (lf 1116999921515298860))) (node (node (node (lf 97316510998665) (lf 1026943869671735392) (lf 97316510998665) (lf 97316510998665)) (node (lf 12953526425) (lf 1135039059170656302) (lf 12953526425) (lf 12953526425)) (lf 1941613) (lf 3277149)) (node (node (lf 1302559) (lf 774711504548495400) (lf 1302559) (lf 1302559)) (node (lf 17248559281) (lf 1153057309192093790) (lf 17248559281) (lf 17248559281)) (lf 8121131109) (lf 16107307147)) (node (node (lf 8486285992611741450374) (lf 1080956280014962716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15101255893) (lf 9445525683944693301274) (lf 15101255893) (lf 15101255893)) (lf 16980549869) (lf 131951999672350)) (node (node (lf 97318524526737) (lf 9297933724652820332584) (lf 97318524526737) (lf 97318524526737)) (lf 9371954918371161194654) (lf 3162383) (lf 963869285632622644)))) (node (node (node (node (lf 1597579) (lf 1116999922454822970) (lf 1597579) (lf 1597579)) (node (lf 8855301943827363070096) (lf 9150611973642008690728) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 8634112179769926238370) (lf 3162411)) (node (node (lf 2080579607) (lf 1144039659006836836) (lf 2080579607) (lf 2080579607)) (node (lf 16980074669) (lf 1117024663211278420) (lf 16980074669) (lf 16980074669)) (lf 9298226494919463764140) (lf 3539315)) (node (node (lf 6509797401) (lf 1116994971833925690) (lf 6509797401) (lf 6509797401)) (node (lf 1695939) (lf 8117306059743079727116) (lf 1695939) (lf 1695939)) (lf 974951) (lf 1026927927625547800)) (node (node (lf 1342130966965370914) (lf 8412580074508629049372) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 8255168603) (lf 999907980739330096) (lf 8255168603) (lf 8255168603)) (lf 9408965512754617893054) (lf 1008913530189774888))) (node (node (node (lf 84122371432583) (lf 1135014321366990912) (lf 84122371432583) (lf 84122371432583)) (node (lf 1515687) (lf 9371810775139363586092) (lf 1515687) (lf 1515687)) (lf 1892455) (lf 3522871)) (node (node (lf 101165338640520) (lf 1135043454868357240) (lf 101165338640520) (lf 101165338640520)) (node (lf 1135012671294636188) (lf 1135043461646352504) (lf 1135012671294636188) (lf 1135012671294636188)) (lf 9372026984762366017710) (lf 3383707)) (node (node (lf 10773348927599370608674) (lf 1035951069262037088) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 7449731087) (lf 8191345237617185357836) (lf 7449731087) (lf 7449731087)) (lf 8523833403) (lf 954870333855924252)) (node (node (lf 15906250925) (lf 1080990364875931676) (lf 15906250925) (lf 15906250925)) (node (lf 68725718556701) (lf 129757136912476) (lf 68725718556701) (lf 68725718556701)) (lf 141304358969537) (lf 864785695783780396))) (node (node (node (lf 17985536013) (lf 1135023667417153620) (lf 17985536013) (lf 17985536013)) (node (lf 3825639449) (lf 9298276000423524368428) (lf 3825639449) (lf 3825639449)) (lf 827433) (lf 3162443)) (node (node (lf 1946378253) (lf 131951865495580) (lf 1946378253) (lf 1946378253)) (node (lf 17114325179) (lf 1112511164086730778) (lf 17114325179) (lf 17114325179)) (lf 2007267) (lf 102264246198330)) (node (node (lf 8412526040113757855876) (lf 7895918118056491204636) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 134155184283858) (lf 140750776958990) (lf 134155184283858) (lf 134155184283858)) (lf 141304224768221) (lf 878296495940796446)) (node (node (lf 130853696299174) (lf 1080987066475216926) (lf 130853696299174) (lf 130853696299174)) (lf 53332690001951) (lf 9482770504547611443392) (lf 864786795295408174))) (node (node (node (lf 11812348044) (lf 131956428857440) (lf 11812348044) (lf 11812348044)) (node (lf 16711622809) (lf 1117024661466447930) (lf 16711622809) (lf 16711622809)) (lf 1639378441399517228) (lf 3318163)) (node (node (lf 52228882915343) (lf 131952670801960) (lf 52228882915343) (lf 52228882915343)) (node (lf 1728707) (lf 11006967844) (lf 1728707) (lf 1728707)) (lf 8389566549) (lf 138548129915004)) (node (node (lf 10920724719606218145828) (lf 6420241642551826022428) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 15101255833) (lf 129752707727386) (lf 15101255833) (lf 15101255833)) (lf 2089087) (lf 1134993976845107230)) (node (node (lf 132503030849705) (lf 9297942731852075089960) (lf 132503030849705) (lf 132503030849705)) (lf 70925010329693) (lf 3326223) (lf 1026927929504596020))))) (node (node (node (node (node (lf 1106053) (lf 1116991672963498036) (lf 1106053) (lf 1106053)) (node (lf 97318390276241) (lf 9150449844055423057960) (lf 97318390276241) (lf 97318390276241)) (lf 141302345490653) (lf 3195163)) (node (node (lf 14161207443) (lf 1135030264486920288) (lf 14161207443) (lf 14161207443)) (node (lf 12819325083) (lf 9371954901322555981888) (lf 12819325083) (lf 12819325083)) (lf 132507057823917) (lf 3195245)) (node (node (lf 999903581552459926) (lf 963864887921655852) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 963883583311200390) (lf 14899282014) (lf 963883583311200390) (lf 963883583311200390)) (lf 16712114389) (lf 756688309610414104)) (node (node (lf 97318121808009) (lf 9297933718055750565916) (lf 97318121808009) (lf 97318121808009)) (node (lf 16711950489) (lf 8707655926492527198244) (lf 16711950489) (lf 16711950489)) (lf 115457101795695841518534718) (lf 783718703467708456))) (node (node (node (lf 9463472261) (lf 1008911878976176192) (lf 9463472261) (lf 9463472261)) (node (lf 1466531) (lf 1144046258022760488) (lf 1466531) (lf 1466531)) (lf 827429) (lf 3178801)) (node (node (lf 10268893319) (lf 1117019164512288870) (lf 10268893319) (lf 10268893319)) (node (lf 12953428125) (lf 1117024664016584800) (lf 12953428125) (lf 12953428125)) (lf 13503584176538449985582) (lf 3449251)) (node (node (lf 303139) (lf 1116998270368809024) (lf 303139) (lf 303139)) (node (lf 1925315) (lf 8191147079233580695564) (lf 1925315) (lf 1925315)) (lf 2023639) (lf 1116999920173121560)) (node (node (lf 3020201997) (lf 9371900838335818137628) (lf 3020201997) (lf 3020201997)) (node (lf 14832853147) (lf 129754184122416) (lf 14832853147) (lf 14832853147)) (lf 70927023808609) (lf 131952670761000))) (node (node (node (lf 92919001391241) (lf 1008922874092453972) (lf 92919001391241) (lf 92919001391241)) (node (lf 1466519) (lf 8265105209906579554348) (lf 1466519) (lf 1466519)) (lf 1108012517094375590) (lf 3375425)) (node (node (lf 10404369013426366930962) (lf 1144052856904466556) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8523358271) (lf 806229005090111500) (lf 8523358271) (lf 8523358271)) (lf 141303419363565) (lf 107212853870620)) (node (node (lf 125905692598437) (lf 131956697333860) (lf 125905692598437) (lf 125905692598437)) (node (lf 14430150867) (lf 9445732841830971326476) (lf 14430150867) (lf 14430150867)) (lf 17114816731) (lf 1035913685531148316)) (node (node (lf 15906218125) (lf 9372062967922403770396) (lf 15906218125) (lf 15906218125)) (node (lf 123709890928797) (lf 140752387571806) (lf 123709890928797) (lf 123709890928797)) (lf 141304224751809) (lf 1026915282369413164))) (node (node (node (lf 7527046280383705464964) (lf 1026938375871692886) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8120639529) (lf 1080980470479093806) (lf 8120639529) (lf 8120639529)) (lf 909419) (lf 3359063)) (node (node (lf 6241361933) (lf 963857191340261406) (lf 6241361933) (lf 6241361933)) (node (lf 8657575985) (lf 2023622) (lf 8657575985) (lf 8657575985)) (lf 2056419) (lf 117660831580246)) (node (node (lf 11745435815) (lf 6346436651858344083484) (lf 11745435815) (lf 11745435815)) (node (lf 14430134471) (lf 17180917774) (lf 14430134471) (lf 14430134471)) (lf 141304224719085) (lf 878307491057238046)) (node (node (lf 26941189365801) (lf 1117024659587399710) (lf 26941189365801) (lf 26941189365801)) (lf 105785658228184424395685918) (lf 3383707) (lf 131953073414190)))) (node (node (node (node (lf 1597573) (lf 1144021519816441908) (lf 1597573) (lf 1597573)) (node (lf 132503030833297) (lf 9298113868637915480104) (lf 132503030833297) (lf 132503030833297)) (lf 6913040483) (lf 3211553)) (node (node (lf 5704491033) (lf 1035953271707844708) (lf 5704491033) (lf 5704491033)) (node (lf 12953542837) (lf 9298276011418640646208) (lf 12953542837) (lf 12953542837)) (lf 139104127590605) (lf 3211631)) (node (node (lf 2080612377) (lf 1116987275252531244) (lf 2080612377) (lf 2080612377)) (node (lf 876635) (lf 9395355660) (lf 876635) (lf 876635)) (lf 16980549813) (lf 864774700667502616)) (node (node (lf 828759099802173604) (lf 1080959578549895196) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 136353804877976) (lf 129753378816036) (lf 136353804877976) (lf 136353804877976)) (lf 141304358887615) (lf 864783496760524840))) (node (node (node (lf 1543626759) (lf 1035933476740448320) (lf 1543626759) (lf 1543626759)) (node (lf 12416622757) (lf 1080959579623637036) (lf 12416622757) (lf 12416622757)) (lf 134706081079461) (lf 3391797)) (node (node (lf 10671546503) (lf 1144040762276560998) (lf 10671546503) (lf 10671546503)) (node (lf 16980025517) (lf 9372063005305799114848) (lf 16980025517) (lf 16980025517)) (lf 132507192058063) (lf 3219847)) (node (node (lf 1017911383462019235) (lf 1117009265485086804) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8634058124478226382986) (lf 990900779068653580) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 17249018101) (lf 1144021517937393688)) (node (node (lf 59926672416805) (lf 8412724189696705167388) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698569883) (lf 14765572188) (lf 14698569883) (lf 14698569883)) (lf 70926889590849) (lf 1134999474403246120))) (node (node (node (lf 756688309476966532) (lf 1035944471856726100) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1368215) (lf 9150593961442522431532) (lf 1368215) (lf 1368215)) (lf 843877) (lf 3547567)) (node (node (lf 8043618172539944263818) (lf 783712106733486108) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8523341855) (lf 990890333708189708) (lf 8523341855) (lf 8523341855)) (lf 132507124990128) (lf 107213659177000)) (node (node (lf 125906229502117) (lf 138554572406908) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430134419) (lf 1071941381091704846) (lf 14430134419) (lf 14430134419)) (lf 70926889492573) (lf 1116978478823964700)) (node (node (lf 61026184060943) (lf 7895981169550786134046) (lf 61026184060943) (lf 61026184060943)) (lf 8265136760400524181660) (lf 141303956250849) (lf 131952939196460))) (node (node (node (lf 1216014782356905990) (lf 1117010368419266646) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 12416622745) (lf 8486529190285791756334) (lf 12416622745) (lf 12416622745)) (lf 16846266603) (lf 3539287)) (node (node (lf 14832345243) (lf 1116979578671136798) (lf 14832345243) (lf 14832345243)) (node (lf 141300197744817) (lf 15839158380) (lf 141300197744817) (lf 141300197744817)) (lf 9224480056518695862450) (lf 125357412974692)) (node (node (lf 11745419399) (lf 8264898035527627112476) (lf 11745419399) (lf 11745419399)) (node (lf 14430036119) (lf 8117360110635189665818) (lf 14430036119) (lf 14430036119)) (lf 17249050861) (lf 1026907585788018718)) (node (node (lf 1369121227842879528) (lf 7822194198753371848744) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 140202699579551) (lf 3260685) (lf 864790093830291508)))) (node (node (node (node (lf 1597575) (lf 1026922978950807610) (lf 1597575) (lf 1597575)) (node (lf 132504104607889) (lf 9371954888128416448552) (lf 132504104607889) (lf 132504104607889)) (lf 15772475619) (lf 3309861)) (node (node (lf 1243039680132513810) (lf 1117018065000661092) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 12550840477) (lf 8486511196778003169364) (lf 12550840477) (lf 12550840477)) (lf 9298240007368016167084) (lf 3482023)) (node (node (lf 6509813785) (lf 131953073455150) (lf 6509813785) (lf 6509813785)) (node (lf 1794253) (lf 8117261023746805940236) (lf 1794253) (lf 1794253)) (lf 9298276040562678857908) (lf 963853892469833752)) (node (node (lf 3959808045) (lf 1080966175619760156) (lf 3959808045) (lf 3959808045)) (node (lf 6376104027) (lf 9445795905419894161444) (lf 6376104027) (lf 6376104027)) (lf 9445881521099734106302) (lf 963862688562855976))) (node (node (node (lf 13355786375) (lf 1116998270033264704) (lf 13355786375) (lf 13355786375)) (node (lf 93696104730989123072213014) (lf 9371783753541599313964) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 134155788370084) (lf 3408183)) (node (node (lf 1253401) (lf 138554572824700) (lf 1253401) (lf 1253401)) (node (lf 1135012671697354924) (lf 1117024664285020260) (lf 1135012671697354924) (lf 1135012671697354924)) (lf 140203773485287) (lf 3441021)) (node (node (lf 55528894308389) (lf 1026938372449140822) (lf 55528894308389) (lf 55528894308389)) (node (lf 1695823) (lf 129751768203276) (lf 1695823) (lf 1695823)) (lf 8523849851) (lf 878300893853155356)) (node (node (lf 97318390243469) (lf 9150611967044938924060) (lf 97318390243469) (lf 97318390243469)) (node (lf 68725987057749) (lf 17181491328) (lf 68725987057749) (lf 68725987057749)) (lf 141304359002305) (lf 783720902490964012))) (node (node (node (lf 1269899) (lf 1117009265149542484) (lf 1269899) (lf 1269899)) (node (lf 1515577) (lf 1117024660526923820) (lf 1515577) (lf 1515577)) (lf 843817) (lf 3260741)) (node (node (lf 237595) (lf 1008892088102420508) (lf 237595) (lf 237595)) (node (lf 17114341567) (lf 2023438) (lf 17114341567) (lf 17114341567)) (lf 111830139851395718072385586) (lf 107214061830190)) (node (node (lf 8412490009117514285188) (lf 1144052853481914492) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 761941) (lf 1153018270220419086) (lf 761941) (lf 761941)) (lf 14020088513050675347548) (lf 1144000076588236828)) (node (node (lf 131404458762415) (lf 9371720695450234617886) (lf 131404458762415) (lf 131404458762415)) (lf 9298167940976408625308) (lf 9482770506747171700928) (lf 1144008872681259052))) (node (node (node (lf 96766755176584) (lf 1026943873429831776) (lf 96766755176584) (lf 96766755176584)) (node (lf 16711688377) (lf 8412580087702768582708) (lf 16711688377) (lf 16711688377)) (lf 68726792429613) (lf 3162463)) (node (node (lf 2080595983) (lf 783718703803252776) (lf 2080595983) (lf 2080595983)) (node (lf 141300197695665) (lf 9396355084) (lf 141300197695665) (lf 141300197695665)) (lf 8121131093) (lf 16107724944)) (node (node (lf 1384489) (lf 9150341751067296202780) (lf 1384489) (lf 1384489)) (node (lf 16711868629) (lf 13288816666) (lf 16711868629) (lf 16711868629)) (lf 16980549853) (lf 131954482855966)) (node (node (lf 132503030849709) (lf 9371720700947792756776) (lf 132503030849709) (lf 132503030849709)) (lf 9371954918371161129118) (lf 3211535) (lf 1008905281906409524)))) (node (node (node (node (lf 1335443) (lf 954868683447631936) (lf 1335443) (lf 1335443)) (node (lf 434227) (lf 1080990365681238056) (lf 434227) (lf 434227)) (lf 1876069) (lf 3195179)) (node (node (lf 5838675991) (lf 1144039662764933220) (lf 5838675991) (lf 5838675991)) (node (lf 16980074653) (lf 1135039061720793172) (lf 16980074653) (lf 16980074653)) (lf 9298240007367613317292) (lf 3252619)) (node (node (lf 6510092317) (lf 1135009370343440442) (lf 6510092317) (lf 6510092317)) (node (lf 1794255) (lf 8707601870102859120652) (lf 1794255) (lf 1794255)) (lf 974935) (lf 1035911486507892760)) (node (node (lf 1417261) (lf 8412670146501176623132) (lf 1417261) (lf 1417261)) (node (lf 6376087579) (lf 1071965574777389104) (lf 6376087579) (lf 6376087579)) (lf 2105473) (lf 1026913083346157608))) (node (node (node (lf 92918464454791) (lf 1144019867797536832) (lf 92918464454791) (lf 92918464454791)) (node (lf 1515671) (lf 8265096202707324796972) (lf 1515671) (lf 1515671)) (lf 131407143526599) (lf 3359035)) (node (node (lf 1269787) (lf 1135043458626453624) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 1144050660901109880) (lf 1564735) (lf 1564735)) (lf 8855513644349823500462) (lf 3408255)) (node (node (lf 95119098552483) (lf 131956428898400) (lf 95119098552483) (lf 95119098552483)) (node (lf 14966972615) (lf 8707854071681992327180) (lf 14966972615) (lf 14966972615)) (lf 17114833147) (lf 1008892087766876188)) (node (node (lf 130304007577741) (lf 9150620974244193681436) (lf 130304007577741) (lf 130304007577741)) (node (lf 12839366271999406669852) (lf 130856648556636) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304358904033) (lf 878307491996762156))) (node (node (node (lf 147337511141389) (lf 1144030862913814612) (lf 147337511141389) (lf 147337511141389)) (node (lf 8120639541) (lf 9372062976718496792620) (lf 8120639541) (lf 8120639541)) (lf 991273) (lf 3195211)) (node (node (lf 6241361947) (lf 1116978479159509020) (lf 6241361947) (lf 6241361947)) (node (lf 12819226783) (lf 12013830180) (lf 12819226783) (lf 12819226783)) (lf 2007251) (lf 107214867136570)) (node (node (lf 1368103) (lf 8264852999531353325596) (lf 1368103) (lf 1368103)) (node (lf 1761367) (lf 14764703758) (lf 1761367) (lf 1761367)) (lf 17249050875) (lf 783713205909569566)) (node (node (lf 130854635831471) (lf 1080989265498505246) (lf 130854635831471) (lf 130854635831471)) (lf 69825498701855) (lf 9482761497348356702400) (lf 878307492130979886))) (node (node (node (lf 11812348040) (lf 131956429316192) (lf 11812348040) (lf 11812348040)) (node (lf 9150449853405299277976) (lf 1135039059975962682) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1639378441399468076) (lf 3342687)) (node (node (lf 122606218076311) (lf 783720902826508332) (lf 122606218076311) (lf 122606218076311)) (node (lf 1859779) (lf 11812274224) (lf 1859779) (lf 1859779)) (lf 8389566517) (lf 138551552508028)) (node (node (lf 97318121824421) (lf 7822194192156302082076) (lf 97318121824421) (lf 97318121824421)) (node (lf 16711868569) (lf 130852219371546) (lf 16711868569) (lf 16711868569)) (lf 70927023726687) (lf 1135014319085289502)) (node (node (lf 106114751783057) (lf 9371729708147047514152) (lf 106114751783057) (lf 106114751783057)) (lf 6510338141) (lf 3195157) (lf 1035926879670681652))))))
set_option maxRecDepth 524288 in
private def p22209 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x178c35b855708ea11dc21a88948e4b2204392832b06360f34155885a8bcf1c9440383c70122215a1b1c7f5114213c43f78807117a13fc04d825b043e0cac18d87970fa604cc116862d0bce199c1b183cd06b6218a1b1c057080a0e0c1be810510ae21b43bc851f068a02841b1479782120a6c15384f111421fbc04d82b711621e5c2438435036a134a450c4f10fea042402b83c911020aac41b8c0302321de4439c0a510870b8c081410989e21d3c3fa87ef100e015c084884311020474089811f0e4a1de441b80a510e30b5408148438706023439241098e9e0cac18d805700aa0f3c20281050ef204444214105820a092c084486388ae117445888a5112a19a620986688feb13c43f7880700ae015443180f30e9e023439283831102015c02a84030fe921ae2918c3090d3065c3f4486389e21fbc02b805501e6215c40380930e9d19a600d80090cd1183e09185eb0d5e183a42fc50b090610c4273857a8e170b8c385485b824220da326c5e50c99210e37c88b1106e207e10b807c8feb038c06b8b168fdf13c404d80110012207c392826f0fea01343f7888108ba22c444a8513108622f42d885a3106e230410b82d705f1213e195831b00ae015407982b107991fbe278809b103e1c943fa80090022013400e832306fa0c1c609845708ba22c445288950a4a104c28987ef08611fd627887f49087115c45888a50906208e2098430903f002400880b7009e1fd602a8c288f2f117444a470b80ae02c460e44f18e1613c404d871706be0c8c00e8011060e115c3ff87970f2714842828847047a14ca38bc5210a1209c4299470b8a42026c38585330a0a141c3c983870e2d1fbe26484428f27148438585330a0a141c28184db01361fbc3fa879310b6212c2d1885310be0b5c2cb84ad08a2213a3c9c09b09e2148438585330a0a140c28387f50fde136c1af845d1132168c44e82d70b3230ac3c9471f895a1c7a3f7c7ef0feb117443a47ef8fde16c422e88988fdf207c180882a8d33179c34c84d68e1709f413b823d047613c41af852101360c8c00e8011060e1c2c1c087ef08ae1fd4417884708ba20aa3fac32300220074183823d10461fd4421884710f216ac45648478826111a421c45d113a16ac43a48239142111c209845d11211fd611e87f5024221e23fac4ad08911fbe3878c170e3216ac390872d0a7e165c25684570e3d1c2e008800904fa013c13b870b0fdd18be35a862e8fdf015461247ab847e08ec02b81028e170244385881e8ed315242cc470b847e08ec02b811502061da231ac5e70c6a08da278c5210e1613c429947a38fee211c04887188e17026c28285090e161e5e22e87fa8e171414283809b0e160dfc38bc71708ba212a3c9c0910e351c5e048845d0e351c4e00d80110b2e166425a84ad06da307a385c5050a06136c290809b10ca21c438588630b62168c411886b10e60b5c2288597095a21a2385c50710860e1c048871689e309dc13e84f106ee0e0441187170242218a278c70b04fa09dc27887131086207c1bd8121108d1c2e138827d04ee1c2c3f787f506f604843fb4669886e10c4243815289e3026c22b809104fa09dc11d85210e1e1c7c38b837b0e32305c2d587210e5a14fc256859681371eac2908c350f36026c3c78c190a0614cc13e81210e0d026e61a879b0f4e148402b801b002209dc29984db09c213c428285030a0e14243cf87af0f261e242d1821f0f660b5c2cc8597051a0f6425a84ad0f1a1e8c0ba853b0a3a103c12a809b06da1e5c1a2866906c130d60088009070e1b340278c2c9867140c2994c3185ae14fc6158598985f14fc2774c2d80aa01e2615c32b0646015c00e801b002200241f98bff020530a603c86f8984f144c1194c2580f21b0a611c05700aa03ca610c0790dc1307e0ba8254983b0fbc0864c1b844a148c2a484ee8467088c1194c198f5e1e3c2d8879a982f1c6439485b10e1d2ca60d381a916512e1e45e88c10b4a20da58ccb8703562c6260ac5b11179304e02a807c98231af433341df8a7e165a0eec1dd0492077a504ca090129303e09581749413195c301c6910c05281e1d380cc9403099412f8a00887714940b68419088910d621a84dd087528165048a050b4e281a544ca89157a169455f4c0d8a2210c2605c5c305ae166217bc27903250bbe17b82ef04a90cde19b833916b22d8417d8c0986d60c1a603c055038a0cd40158066980b1a2432ac69f0ca90d9628f836486130bec1844c03918222042d58836980306dc033419582d611220c8c191047a06525ffc0a501460fcc195802497fb05c420984448f971f2c22a878297f706b402e81ef0bd61abc314461d8d5a18725fcc42308f52fde2f786238d2219d22f0c5e10c45185e33e861697eb0ea4277461f8d5e187a5eecbdd0c3d2fce1d6832e97b32f6402e4bf188ce07340cc4bef82f2109c09d4bed809a012c13c818e8cd3135c334869b8d6a1a6a5f5c46508f52fa611b862d0d7a18d25f3c18700992f9630e86ad0bd12f8e2f485f58d5a17d25f0c6ad0c092f7e3038bdd8d5e17da5edc68b0cfa17c25ecc13b0bda185634f861497af0edc27e855286c30d141b04bd58a4a05ac12a414d828605340124bd382e2112a5e8cab908a2288a53bc25f04ca29da551c37301520e4a532c51d0a3e2a8a161c2c1058629925e7c25905d1) (q (ReplayFast.packedGroup 6 0x178e02b805501e6178a39fc1110ee91cb6396885305561d2c152809310051cb61e282ab0bc7178c3a5466785a61cfa299c5e30d89077e04d866703be1c9434b41df8cce026c13982ab0e5a142c08e88b10e9614cc285832d0646148c16b81df0e7e12fc20984310af2178a39fc16703f20762396c66701360aa400482a50036056c139872d031e084437a47398a4230ca396c32d06460924128816702d612fc0ef8533186622c2333c667054a0aa404d821304e6006c004872d0906056c0c7824905f11cb604d86670426134a333c09b0e5a1cfc124823b0cce1ce23abc36b07e51cfe3ab809b0e4a15ec29f85230b2e026c392857b095a1cb439f848309a51d5e04d872d0ccf0854333473f8e7e16cc415844d105d1cfe43a844d10f11ce604d87790e5a006c004818f09a615e4241815b0562178c39f85b30e711cb604d87250eae15ec3a387e90c661cb40cb87d30ef3122c10484d28eb30d64277475781361c94139821305260aa440d87d305f20b4c434474785c212d40b381e28e5b206c40885b310291c96290827b18651aa617084be8d2f21f445885b3106519a6124823b0325199e37485b30dc115ee3928c028a6721f42d388b88867148413d8532823b148429941098f06199a04dc09b086616cc2d381090cd2047435486970af61ecc22a845b115a2274209870b8a161c1e24184308af70aac13a832b0636148c43582d70a7e0de4385859705f21c1c1e784c90af51aa6396872488670424334809b003600243cd86a910fa1d1c22a845b10f221d4209850b090610cc15481528e8f042415286a9813619a43cd81090e4a14fc43e852308aa116c43c86a910e91cb6419853f0e8d1c963f788068e27006c00482330542055a084c109013619a438985e30e7e16b43a947138212308a383c52306560c8c26d84e10b321c4c1f94109813619a4195831b079a0d6c08446698136015c02a870701e60f2433482a308be1cb2334c6690e491cb63d785af0f1d19a60088009009a304c34b8217041e0adc3bc85a90b5e2314319c2dd0cd117962f286328e4b30b422f86cc8e3f04443704707823a1c9439880d700ae00741be832300220c1c02a80e31625178e02b805509e1047604d85e3023a1c1c2d0845f0f5d1c1e22f87b289e3038c06b80e5162d047639284f10239179e2928846823b178c08e809b0bce015400880090e0e013c610470780aa015c07985a90e5a046c3ab45e780ae10141e481050bce16a439681150f01179e02b81050e721c3c087876489e31c1c15582a509e1178e04d811d0bc6179c34bc45f0f4d179e2f3870908be1c1c3c781150eb1179e2a682d70e3e19a422f85e70d2e1e323c1c6bd0d41178e2f1811d0f061ca441d81150e121df23c1c09b0b5e1de622f878e8e431bf42d786e083ef07dc3ee45e380aa178c39087cf103e1b42390c2d70e421de437a82d70e421de438f86d48ef301543bc881f0fcd1de60ff873385f208f40ec47218e4201540088009009e01dc10b87a70e4b117c04d472185ae19a40cb86dc8e13015c1f681048cd3015c11285490519178e02a80110012067c2f18709009e01dc36145e381360a84153845f09e31e240468730823b026c2f1811d0e321f14334836305420a9c39984f08cd31c6439286690e661fda08ec5e30136169c3bc811d0e420aa43eb45e78f5e0aa43c1411d813616b42f387a30e52015c02a811d01e61d4a3d1c7790bc61e8c15487ce8f471de416b85230a7e165c2f1809b095a0aa43e54779813616cc2f183630f7a0acc3bc45e38136178c3f787a3100f20fc2d988888f47026c2f183630bce1e8c3cd887d08b6217c43a47ff8c961a9635386a48f47026c1b1853f0b6620cc3a3c78f0a46115422d882f10561aa62568413088a09242cb45e381361aa422f85e28e4316b42d388c48e3f08043ee46a981360aac15286a90e3e1c843a385a70e3202343fb47478e5a023440647218e7e169c3ab471f8a460b5c29f85970e421c7c22a874b095a1d1a390c803095a11543ff471f88aa023438f87208d53026c149879b0b4e1ecc16b853f0d5119a615582b30cd1179e04d85290bce0e3418d832b079a0f3c42782ab0fde1e8c2d9870f107e1c2c3fac1170ec9179e04d835906b6179a3f7c5a70b52209a3eec4b503b91aa63c687a70f66148c2cb84b50d2f065c3c3461b8c361a5c3544797890e0562384c709041a1c82399c08d0e7d179e08483cb0aca15e42f387070f36047439845e78bce1ccc38c87c50e7e0aa408d88268e6716cc3bc82a90e66047438447798e1e047439c4725854a0abc334c7bd0b661f122f3c32d003a006c0cf85e704460a9414c8669104e16a443e88890a4613bc39282330476165c256843508391c9600d800902ae104c22a88788cd3088c0cf801b0012169c2d9883f102220cc29184ef0cd208cc0ab841308aa20ba334c5230476165c25a81970fb9179e0cf801b0012054c2f3845b086a21d22f3c45b086a1d0c08e871a82130cac18d83d306c6178c15181088bc71e6c2d687ae89e31fdc2d6880a86c70d8c44285af104d0d8e2d685b31075042622a845b021216b443a887d0cd221e2084c8b5113219a4454409b8036002404d84f10fde201c10f825b0fea0ed408483630bce220439283cb117a13fc2d88837054e0a443e98153103604cc29d822d0c62) (ReplayFast.packedGroup 6 0x1a4e33e86928c6f11940d584b2894f15fc2534053806600d412a405180a2001c029415d846e135c34d863682ab0574006815490770e8c277463d846e193c31e46078d5e181a2f5c6af0bd520de0a3819090670bf4197482f905221042d388388ceb19d43488656904f151c2cc47bf945228542d38a2a8f731e143df81eb0f71206e49589210b4e249a406c0a505be040a3c6c01502ad1a7e2ed878d098117fe35785fe8c031a7c30040c78106031a302c6050d5a1942335c6a70cd5201e0b381da9007102c1e947f7865e11c6239847109dd1fd65d8833b16b11fbe20f822b02b51fa60d2847c8fa7008419747a38b2a0fda3cdc2ff09dd1e3e30e86848f1b072417281f08be719142f946118d221842339c6af0ce51e0e17381f08f03149c29183fa8efb0c5c189876d8a4e148c1f84769848a13b4222470f81b21c3c345460b8d22182a3b2c36b07e11d4e2af856b09dd1ca60ec84c48e3305e45fd470f8bd21ab430287bc8e130c5418d8229044e0092378c5310bbd18ae33e862a8d770064005833500d51a2e071805a8967017c5ed847a87f319f434543f587f20c7c1fa44ab896612ac19746658a460b743b445998a4616622e6c27b032513d65c384f51076168441f44f58b5216bc46243638fd20d8c60a888088931c8437c44078cca0c421b6c1d902e212ea141c28318261bf41b682ab080d0db62248c13080e1aec27a85cd080e16dc1b688028d771734141832b06361e6c3a945cd98260a0c37e84491826101c2e684f58e121b22224cc130fee13d422481130fde101437444f59826101c14182ab0df9112660986c4880f0a0c195805706461e3420381050e320fc4224883b110a1ca446285ab0e1e1eba224c40700ae0cac082878d06461c641f880b102060b6c15f82490a4e1e1c1ec832d03be1ebc1b58c130eca112425084c1098a171442386ed0e021b7437c84f50a3614f42c382650a5a1e0c35d444980ae101c082832b0f1a0c8c38c83f106d602c408182490a4e1124378476598261b82378cc1300ae101c082832b0f1a0c8c38c83f106d61e1c38086d50de2128c5cf471f8bee1a1e357868683bf167c0ef471980aa01f402b8407020a0a0c37e840903be1eba203c78d0506101c3d7871f0e321ebc141832b06461d943fb83fb00aa01f41be878e8ecb077c3be471f880e1ebc3c6832b06460fdc3fb876d0eca16ac3c044078f1a0cac191840707ee200a203c05700aa01f4401871f080e03ca394c72910751e3640d828300ae1e342da85bf1076221408c872910e61df23c6c7af0506304c0ef86fc8e33077c41d470f86fe1762382c705104e1e3438c47058f461c1438747a382421fd2361c50708650db6195805706460fdc1f8836d10e1178e16b85c105f10a0e2f1805700aa01f437482830f46201c36181170fa60b5408182a70522093c36886dd03b2065c36a480790061e8c14185e300aa1534195831b00ae201c1bc83cd01e5201e195832318560b5c1f8480380ae041440147a380aa01f42f1854d06560c6c362879b87a61fba141c5e300aa01f4374854d0656015c19186e10b621e8c3cd81210506176408286c306fe0fc22f1c0550bc6201c41987f7101a20bc202805500fa308c362482f80aa043c03e86c2901b203419588330fee0c8c417883705f20b5c427c37d07f520de41787af04e6026a419c80d0fa51cce1698732905f178c02a882f100d1fbe02b80550fde2c440738b6e905f174c40dc055102b01f437a428584420304142481184420a12406c057020a10242f180550e12201e03e86e08f9708fc11d81028e13015c3e545e380aa201c3d785a50bc61c2403e87008bc7178c3e9480b808e01da3b1c2c1058e1d8c3198780900f178c02b87d3081204123f7c0d901b62c9235ec6bd0d75178e3f782e500ae015407a807d0bc51fbe20287ef10071fdc3e9c0550fa51fde02b87f716e203dc5aa47f780ae03e407d8b4a8fdf015c02a8709020a101c03e87af0b4a1c023f4c363106d1f761cf80fd01891f5e12582f88f7b020c06247af80aa01f4141c05700aa1ef436280f30f5e1b241418057080a0412329c6af0ca51e1e02b87868f5f015c3d747d380fa1b22141c05718260a0c37087cb85aa0be411f81028507304c3de8b570d8a015c08283d915c62dd419583230f461c041f882c70162040c16d82df0dba1b5414181d3032e160436886bb055a1af436c8647179d1f165f085e88f7b015c5ba805501ba2caa3d9c5f30c8a196a3c3c2df03b2093c08141f783ee1e1a3a3c5fb00e507de02b8747013607dc3d7cb7501ee2d5a3c3cc130f461c2436441f78e8e01540fb81eb00fa1b320fbc7dd00aa1e1c03e81ed03d61b440fb86d48e8f304c3a382e50f461c243c7837d070e0c8c008801d060e1b5437c87211742072c5ae47a380ae007400d800900220c8c3cd810507de0b8c0818bff0dd20484361479b8d920464374478f8d92045436146318d4e18c231fc6bd0c7d1c1608c87048f1b0454090876c8e53221409087288ef30b7c0ec45e381e61c7a0efc5e303be026c02b80550ef210141e481050f121e3438fc71f0d891e36109857909a51c7e38f86c88f13085403e47798136178c3bc8c230a651de610a8c128eeb07a436a473f88a61164446472d82d6111a2f1c1df0e5a20cc02b85e3080a0f24082873f0e95))) (q (ReplayFast.packedGroup 6 0xcd40e3806891730e6445c406f872e19842fa83ff00de03ec0168c4e89030cc4194848107a933560d8805c99a70eb41b8808906a51f163e2805a99a315bc24b4c6b866231aa667c0a106c1333612f852c982b00e460a4c7781da31da665c24f0325332602382790179331e1d0833f07e1331634e8388907f0bec41f4cc3842e326a660c0d900b532fe46f8cbd91b2116c46547d38fa6034265dc02700c930860038c20818703dc0614cb9925a0c0449d4cb789ee14b265ac3ed05c6166a659c33301e201aa658c24902d60be410b804c814f06e464040a3814e028c0124be18ae20f42357cbe10bea0cec3574caf898e3202656c0ad004932ae2928523098932a628a8232994f14dc6448553194b198c35f4ca387b60d82650c5e50d7126f622a89bc94f7115453d4c9f8c7e1ac264ec5250a4612ea5efcbf317be1f7264dcc9b1446117455b4c9b88be116450d4c9980a6013a5fbc0e918e22fdc1df4627806e0c1a1ebc377060d0f461e8831707ad01b60d281cb03e218a4313861f0bea01b40cc4c3d804e30f264bc0f1037601a245ec39911790a760038013074e03b4068806b053a0f4a61ec33518793256027837f060d127e38b8152892f125c18c849e9927059c0c74543875a033a2a0c5410a860cba648c2cd0b05323e003801502b52f6e2128bda991b14f44084c8b89fa0ef42a94c898a6e160a643c037060e0df40254c85895a166a641c4f70b5231d663a852c990311ac24d4c7f8a7e166263ec3a106860cba63dc1b300b931e60db806a98d7102c635464f8056193a63bc3a7079d31d63ff82e898e70d641ad8bd298e3039c02d4c6f874e0342460c3431181186630c868c98db16341fa4c6b8ada0f325edc47b17b60172634c3990cb9319e2fa862698cb0cec07d80728fef0bec3fb4c63875a042a630c0751189317e23584c098bb049c09d4b7596ea0f8a616c1a51859316e3098bee98b3104c277488188ca0694440847a98af18f43554c5588560c0a629c36f060d3146127810a989f0f8c1af83068fef0d043fb4c4d839e01ca0ccc465034a0662625c4650331312601b867785f619da623c675140d0f0e2a784030785311620b830c98870f4c1e7850d0a8213ba25bc3a106d6101418684b707e1310604180c4987f198c2a84c3d80ea06fc0334c3b899e263a61cc16d083204ba61bc42b181530d620283cc986702ec05c825498630ce431d4c2d88ca2fe2503c3ff140d30ae0a28024818b03e41cf80c49853102c1e64c2586de0952611c4670331308600a8158983f2f740394c0185f6300260ec5f500dd3066014804b009e305e0c3807c982b00ec12a406f867603ec0374be380de2f8c02d4c0b88c611ea604c1d300e52296235805711492dc65b885f698070cd40e2802b00d53006235883e8f671ecc3d14bff8c0617ba5fec1ad00b92fce19d80fd00e52f960a0802497a711bc23684ee979f126c197854d072a0f025d0c1a710d7119c093886a973f00540244b8788b225da5bac65d0cf12dc6233865c96df0d9c1a94b5d803e055a5abc00317b12d56198842f085a2d52419c3af09dd15ce2b98561107620cc2774b5590760f4c1e785610eb128ae23581b914552d2e2b684948d5b17c42f485e10bea1ab2595c00300e1167616e85490b392c46209844495c70c4c190849895472f940cc4a658c2a17b402f4a2b89921262514c60b0621281e1cb83be8cb7196c2f9805a9403181445e406d800601b2462c02b036e018a460c58d07e122f604188b981be0312057c255015702ac0578024916b14441ae48b1878219d43d146058c0a1e8a456c127033122a621187a2914b0d0c5f948a1806e009223ec54f08f922361bc830691130dac1824885839622142fb8070910b119432e48818c761a12436c86d033121f633883be90f3014c024487188f630143d1486d8c4a101a435c1d3033121a61cb840690c703a402f47a386ae0c0a063c399018d1c4e014818700911ad61a083068d6717a42fa81cb00e51abe07e87dd000201ba0c5c18303160952356c07100060662353c1cb00e10cde19e83368d3b149c551468384d61c4a340c3430f4519f60d08b288cef0cfc604464f80aa30021b0c51f06c114b628c852c8b0b146c2c245818a3616022c3c51b0b0d160e28d8582845b087c116464585822f3a321c64f0c8518e635386388c4b191431246198c8a1862306c6450c1917f632285fc8cbb1abc32e46138d5e184a336c6810cd9198e35a86b2882319f4208463b8d5a18ea330c6ad0ced135e34e84d688231a0c20843118cc60c4232fc6610621197632f83108c77197418842378c7608da31cc639046d217e02b81048e5b1494396485b8a46302a42bc057140d214e1338a00908f14945fe41958a4a0652067c057019d032e02b80ca81a3015c06840d380ae034a186c2fb06190c1617d8304851b0894146459d8a4616722cbc5230b2d033602b80cc86a70bf41a9406980aa01a2035c05500d5018e02a80628b37148c2cd408b8452022a223c525088d1da62928bd28897149422544438a4a110a222c52508890c2e17d830a860f0bec183441d85fe1072097c227025d019e02a806680cb015403243738a4e0dca272c4e50ed11d8e16287628137167c04d46918a32299233dc6910cf520fe1a0832e90770e9441d4757867e1d5a34dc4230c6d) (q (ReplayFast.packedGroup 6 0x61444c4b8187320e5c5bd42258446089415d4b49845208940684a65835a29945f74833876220ca590c31712af0ca424e492b86ce13ba44ec00f0046054a44cc22f02a9225618983210939224626d84e7086d21d629380b104a921ce15b80c9057921962b78c7e894f0ce4253484b83a6307a14ec333053920ae01b8c94836706cc5ed44b7867e12da40bc2df02151a6619a869884bf097c683480d805233723ffc2cb19f11fee1998c968fc70b2c64640c781be031a3e3c33319e11ebe1378ca88f570c8424d479f92aa24ac2d789568f370cc467b4787874e20fa3b7c26b05f11ace2bc86b28ebf144c21846a98d5212ea3a1c0291a091cfe30185ef0d151c6e3d98c708e0b0d5c62a46ed835e30da360c3a118691ace1d380ef07a91a660e380668d0700a45f3464b9866013a324c33f065d191e34c86b10aa5160e17e879a8b03035c620455f838a127227cc05d098730742f444bd87da16621e0c39707810dde19d806e85d30ccc63b42cf81f60cec166c6b30d150b1e261832109790afe19a806a855f10c4198835c846b14ec2a9411189f604420fbc4770aa107ae28a8682822311dc29d855080ef01dc44c81f7057e07dc03b88990abe08d4415805703d6205c14f828d0e860b6c08841eb846a20ac16381f70b3e015c0f5853d0c8e18fc35e8c8d19f2160c1ec84a1055e1f8c07c876f05be33ec08642af83ee167c11a882b03d6192c35287ff00ee22640cb88910f8e171410482af112a1fec42984f90a590afe44e85b5112108d60fb805505ea1eba0f5c2c1046a21d40f580771132047c15f87430fc60acc0f487c683d701dc44c81f70b3e0b0432282350ff621d4158811f0e8501de0fb807703d620ac2e0889083d707ac43a82cd02421c6a166c1eb10ea01dc02b811910e61dba15fc12102321c6c406876e83d701dc3198817058207dc2cf85bb03d608d444a864b09e609a6352852c80ef01dc3f18269105615340fb82cf0bb6176429882cd04c2098c3cf871b02ce07f415f42cd859e21d403b87e304d220ac16681e502321e1a167c0770fc62274134882b058e14dc0fb859f081207ac42f876f046a191c35e85831a0612841f081dd10ca07941ba837b1096320c44a423583ee07ac2cf8055059d01de44e826910560b1c0fb859f00aa01dc0f58235059f0ba40f287ae846b07dc2cf864b0d4a22442e7889509e614b20f5c26504c622541c3871a80ef07dc134854d0bb221d4415889d0a6e167c03b823504c61c6c1c2837f109621945eb8ca318221ac203bc87503d609a441582cd03ca1bb402a812100ee011c38d42cd83ee09a42a685d910ea227441582c70b3e0b3442582e9113a14dc0fb859f0c92198c5eb42cd86560c8c1bb8385059907ae134832b064607ac27984fd112a212c1bb838507020b361f8870483d71e7c134882b03d609841668895113a0b1c0fb859f00ae0ba432386bd1a0622441ec85cf020a21d41ef876e859b2274134882b058e07dc2cf8c7484d3227428d81f70b3e0b3c3f182cd04d2095c13b827504d609cc3d588950e361fec3cf876f09e614b410f8161013a315a167c89d0a6e07dc2cf80570cce0b4c3cf86c10ba2080444a81dd03b213cc13384a1049e14b435086bd0b06160416783d90ebd1b06169836d03fe1bb21b6c32d06460db40ee4269913a2244166853703ee167c02b85d30ba221d444a84f304d21e7c133852d0d421af42c283d907be0f6c3b7886505aa02c4086426983ee174444a859f04260a0c0e68c910d821a9429682690e360afc0b5873e857f064c02386ec83ef0afc0ef889903ee22742d085a3112a21d438b838707021fec38d8091109507de15f809b03ee09cc16b82f9057e026c0fb82110dd907de31982bf03be226404d882b0b5e224444a81f70e2e082415b411182221dba15fc2bf0fff01543d7c07d0dd90afe15f87c70dda083c44842bf833e0cb418d805700aa2d2424e8b8116421ebc3f18197102e0a642a2828d0ff60a4c11d82bf10561ce412c889505d213e43ff47af96920c6c196819f093201545c08b210f5e080c3764b21834606845904b81833e0cb418d8b49093a126400d800902b6055c38b8299112a205c0cb87e303fa0774258873e9693067c02b8055003600246858b9702b6055c6868b491702068c3d780dd0dda1d0c0fd82970fc6065c40b4d0d803600240cf8157034a1ebc44882150dd9342e0d381a916912e5e02a8b9703562c823c3c7870edd342616c81d89a0f13e4116480d80ae2032666c4f9199934160c381569a07169429b85848fff1ffc666475f821a1dba07ec0fd0ebd3406296855319ff198c3514c1f867a307c4354cfd8ae20f4a67dc24f03c533e629e8584814f1324053426d84da144c0a582328e0b217c3824cf78af2126a32fc6550cbd1ba637586e9004933d6282843299e700a4117818902a533c60788ce899df03b40354bf1824e2fc2672c56919c933b62bb84ee99d70dbc220825498cf1a9c63381ee99d300ac0e0806a99cf09cc17c4ce58aba13ba0c6c24f0319338e0e581ee998f11042674889867e22223c6c36b198d1a5619380248c4b001c3c644a5894a189434a4ce1806e0c2266fc413088532ee19980ed197533760c0812b02a5336e217842d09dd336611082c90c791f4e02b83b105161f4a66bc15702aa04b411884ee989f) (ReplayFast.packedGroup 6 0x27c652a845f13e1286e63180ca9367116c3d449ad94362f4455b49a9877a0eec424492d877a0eec4964965877a0eec54b495f893610c24aec95d12be26a41f089b292bf0f7c1ee89ac92bb257c4ae83db12c9261e49888d7076e2352498c8e112620ee44a149819302261c1db897e951b0c241b946bf8a760b2c64486bf034a30fa0f0c16703c1063613c8cc9008e0632037c33b00dd2a2e07d8c4c94970d5c5fb48438a2a056a01cc0391085291e27584e70765106e011812f09d6139c20d8b969437291c50d844d143d291e22d845515651866564861917d5281e19d80e700dd1abe06c86af0bd23302338c671140d275e0d4886a8ab301440268035186515560d4884a89ab155426a85588fcf0b540854321863e0c842a547cf96522c623d3c7cf0f4e079c3f349cf939e291c4e883e114a5273e52589cf07b6275a525c3dd07be292a544ca8b1512360c5464d7980fe301a545c57d15152a162d48a848f0f015c3c34bf183422fc220ec42d0839352613b8d789a870cd46be4d0d875e3522234c4cd1a8504a62348128902f029440b4cb182e632c266bcd0d19ad310e1948c429b33020c06f8bde9b2f072c5ef406f80de17a402d488d862622320f8c11903e11076096843f083936560e28498827706bc09d4d938d5207626c8c4bb0d52209a626c33d1899211e25888469b1f092c0ec4d8d8976077230ec61d02ad362e25a82e10b2d362600580130099361e00a800d009936160d681b117292a2e5448d831515078616f81e09b0716a46c14a8b8b422a2a6c1c5af15812fbe2d18a82950b16842d38a8480bf2fbc02f465b8cb60c0a649c423084e2c7a0fec1fd1925360601d8416900715b44014b2b8362072c5954649875a015c17d864897bb2f740ce4d7f838e32ca6bec1c70f0715bc657447d834a072c23e8c970f0535ee0758ce8883305b420c84469a2b068468a4d798ba204726bbc7ab098124a62d0892888db34cc4a2441d88da10726bac1ab0d5935ce198856d195d02b61a780ad011531e60158c7899fb102c67e4d71848a08e40c98227044600ac0e281529adf068c3564d6d8d4614b26b5c1c3056d1e3e0e5878e9acf01546b34d69836a35526b3c0271141359603a87fa9aab061c6aa4d63866230026b0c58d0812176a450c22704520bec4504d5d81da3572408c63f102202fc0794d5f838e0afa6aec3a7169108960788579038e08926adc06100f9323664683d2882f105c2224d598a2613ba6abcbc107fe2f1a34dc0e30d3535261b38d48931710244c54195832a337c21d81569aa70c7c1ea4d4f88de0a326a4c0891a912fbe6a985ec917b133445e4be7899a102c2b6833117ce31cc24a4a298662353a45ec56d092d0f9607c8581073e0f9233fca2911790f8e2c083e30c1a19fa252c467094a2fba3ddc7bb026e1f22564c1a918b911ee23281a908f52b1e5648ac704a935560148d388cf3312459643e58c0e19e41f2430f861e0f926a9c6550605354615e887301e5353e2bc841099db15946764d4d88062eea6a5c1a71711318e63180d09a53061c31281550e2608ac6944d4986b20d4a6a3c3a10ead05fe0c2817f04a9351614880d29a8706f46684d4186520f52356c4670d5922e607b88b896d7069c5b54d3f8af20cc424e44818af2120269ec2d7098134de0ea8d369a7721cc14682b69a73088c11381529a6f075c12a4d1d84463472460c409118134d617a82189a6715f440d85a90b5625025cbc3b3065d218e0da8b968f671ecc4314d3183a6129a697cc05060518ee19d863a9a5b195c301809888ff11fc2f84d2b802a0034025430b806e0c2a694c0b7013111e62a78478929316cc4a44ceb8a42148c2ee45df8682177c2ed85310b1e30541838ceb0611349e60a8676895315f425446ad867a074c356805c9a4b20cc0694b2b80ba17c42f485e10bea2cac62544a9887a12a23acc35b0eb110461d380ef07a504a609484109a4715c462b47c584560552062c0d90f8a0312690c2ff025a00920aec39b02b931b62048c6c99ef335467b85f0818b03640624d1f845e09fa68ec26b04a928061cc8a009a3706845ca4d19886a251a68bc5270a460fd268ac1cd08ce049c4364d1388820c3225bc2fb096d1fa623287e89a230dac1864c7d8b22152a25bc4b718f91876156815888ff0fe423f41998c3a0662687c08b09d610c2686c223044e0562685c45b1299341e0c4818104a934160528254915b11940d488ac9a070fbc2ec4cfb803e054a67cc3f917d706945f547bd81ae1ef267bc3f9185933be1fd837d07ed2f861998cee8f1f06bc232878e90fb03bc2058be08c8f0e5c1ff80e506ae21f2214c4290c8d33c62028333074203c41e74cdd845e054a3c7c78f18e932a619980ed074e0f5263bc1cd034a31da3c7c78f11590f8e07c839f07c5328e1cf8a290b01325e3438628992b03941ab8a0699230e9c0674c8d86ea0f525bac39707fe2dd2641c40b186931de5f7878f0dd931d621581af08f5315e07783d098830b9c0f9478786661e1a61bcc35079e15dc41d4569986a15a441d4c3587a60f441ad883a985705446154b5d80162d72618c223044e056a611c3170652126a240c331092e120424e4c1f837a15e424b4c1d8a4a0c32608c1bd0f352fbe0938c2297cf0cc424a832907991eae18987aa97b70e5c2338c30972f)))) (q (q (ReplayFast.packedGroup 6 0x8cc26c818b0ab124be151892f01c62362497c90708b20c04497493988b2268a499c18711dd24b629d8285193e08d2483c26f120e02f248fc2f50e2d241e2848521054209bc119802911c6011c55c8d1d12030bb438b48e384de142411985210542088c477871705da341a2c2cd0711dd0f6e483891112022424471858512261ac41ed8b2a91e706ac5d648e9927226ba34ac98111d21a5452848e9877a0eec51f47a791d21e9c1dd83b712d923a65078a15077225e2471c5ad0b46297a3fdcd85167e06bc58e47a791e625ba34ac3b9148916164888901121e13cc11a436d85060db43d3432d865a1a52195c32b064a0092273c94b060224ca0fbc999032e2642095c2a1143a07dc1c182a50546282c006828f04de04ac0058013003e0e1c1be840b080a0c1c1d187e7019e022c26f84eb04661d0c0ab84d315490e8e1d383a3011504ae0fb837d143a0a9415181f70706139c09587fb062a16123fdc2a503ee0e0c1518a1d0256139c1ea83250b0b148427184d904a2149413782330616038454c412b83ee04ac16b8a1d04de170c17c87fb0446062c30d82a10b0a010c468cab904651616137891e825728740fb8383054a0a8c505800d04de04ac28482310b0923260138cb2903f010c659807c8ff708c4137800d03ee0a94151838314162874284858588160a8c111858505d6014c0c5830712e2326c10b87fb01c62cb22c2c2f909a609240c78c9a82570a9415181f70706287455b82a1051e09bc1118585025608ca2e8c1a30f9d139e18d85d08257139c17f84eb0052335c09580e10ba30cac1ea458590762aca27dcd1d0a4a28620fbc26f03ee02f2240c4d3193507de15182a507a21ebc150802903ee0b260c08ab883ef0a8c15283d10f5e00a4150837906b20e14164831f06560c941d3808b01c207da164c2a3054a0f441c2835906f2186c3d7828f07a60c4c1f882c90fce033a164c31b062600a4150808b025607de3128d2102d30c1c54c412b862a0c6c070c02900822f92006c2a105460a94590800d09020cc41c183d2801b0a8c1508a1d020e04ac00680e0820f009c15f400d844609bc152828f05460a84006861b1642225406782d510ea0fc408540e18256088c13782a5051e0a8c150800d0c362c8444a810701c205a446483df11c2234446c88cd11c6235c29d82c909f6168c0fb8ca50b0905a60708a1d008e0a941508497054617444b840e1854a0a8424b881f054a0a84006861b0256088c137889516420384083c2d510ea0fc408340e1854a0a84006861b025605a40708d1d05da0bac47440e18a4e0f745698af301c22b72095c2a50542125c2e9800d0c362c8444a812b1259236e46f88d9089a236a496ca1d001a0a94150849704de347461f84d9042e084c48fc8ef046523a615282a1092e174450e828f0546003459080cf189e2ffc4ab88e9005223bc0208141004a23c6056808b06960e22477c0290c4a0132474c26f0f5e063c478484f8a42149c1ee8add15ea23a4477412b85aa0116427840c801b0a84137891f001a04ac3a180bc801b09bc15282a1112a247c24b8217051e08041518c4f0ba2132417a804504921ebc24089870016001c0068a1b137e05d411984dd08860c1c1be88f1925a23c45948b6b162d261e13780bd05420a9424b891f042e31c248fc2a104de247c15180bd00860afc03e492d925a261a478c8ef11d223c465e491f943a01141508c890f5e04ac014815691e3037c06e8b4091d323a447880c111ae16b447048f1923e16b448d48e991d216b447848ef91be247406088ee991309bc15282a1092e0a8c0228249187e17442408c4f18e200a465f892d01c62ca459281a1163931c61378249008a0944111805300992ffe18d832d0939255e18a8327093905a644a88e712ae0fda0a4c0e918e22ffc04c4045854a0a8424b821302d201140a4819090170d2c1ae4169854a0a8424b8213112a05a415182bf101605ac50e81810ba20c245fb8b2898c7033c0564c3f8ba60be25fbcd4b165926be4dc899f076e26ba142c2c9050909a613486b697a31d1403b802491ab235427b88de972f238447185a111bd2e1e0f388ca938b13dc27e89c496571af43ff49c784ce32da194c447065211124d3c5ad0b46271a4bbc9a7060226ea4b9c97312ed25c64b8845d170d25c64db845f12e12ca6487845912152a963968a209533111c50c43df91ae23241ef88e2952f26c44d7845b12dd28865108a9694170c4c6a9493992720ee41dd8a9892732a541de8aa4926b04b4277493186762caa496c0d5125a24c2479ca0b077a2852473c313062e0fda1eec93507ba23cc1ed88e687bb0f741ef893896330b54083416f85a605bc68e4ac980760d0468949c38b5a270a55cc12b02ad17462e88716956f0c646a04a2387c2333a49ac945126a0f844744a1f86160c1c1a0843a8bab148429185d48e9f288c229845f143d1cc63a7845f0e612ad64e089bd12e926fe16a89be92e7114c22f897295670d4c2a584ee8c37148c16b8d1c82fb099c0be861b0a592956169852502e23472511cab908ae288a4dfca1b020525de4bb8457137d0ca61a084c106522dbc2384a21889e295250ec26f017926ce4d988b2942f168450b4a199432113c22e84591441286650c845308ae287250cca1908be2ad254bcab308a62ada52ac4591571) (q (ReplayFast.packedGroup 6 0x186c4c689950a4a16844748d1c8593099c05f804105460a3c152826f05910ef64e284f313490b2616488cb08be237a164c2c905f20b5c23e81e7077911f65d5847d08be25e42d0897a8593085c164447d832e26621dec19712d50b264e0845f12e9099e02082a10546099c4b3845f130909a616981ff05f10806169820105f1099e02082a1054a099c4fa845f14b9099e02082a104d2099c52b82c906fa2922164c041054209bc05f828f146a14ec1de847d05aa0b2417c447d94be275414286410cd6288a1dec5e30593085c487426785420a3c133845f13d9099e13484fd077a0a84147826f0a76117c4f9847d13ee16841338c8b0d6218fc35e82c888fb178c10b88f484d30e0c15089ef07060a84020845f1485099e4f6892d139105a61f687e6817f05a405f85d3070601041528267157a0ef454e426782d202fc2e9838305420a3c152826714aa09a41de8453153509a62e984531575099e13383bd14b229d40cb8a7e84cf2904533819714f105a62e982a105460a3c4cb898302d2065c4c741698546174c02089c1001a29544de826d12e902fe2e982a3051e02fc4cb80bf06da05a42e980410546065c4c781eb94aa2ad205fc59f03d609a405f84fd08fa14ec11a86b70d621a9431f86bd050a170c2e9859f0082099c4f382c9157d099e2cf826688fb09a405f84fd03d605a42e982ed0b3e0104006828f04de11f42928a551a3a057c6138131090205f453e448183ce298a23eca7b14f902fe2e9828f054a29fc2e9859f08fa18fc35e80bf054a170c2e98ac0817f0a9429e82850fc61ffc05f83d9163227a223ec26903d6174c2cf8041054a1a844e38abc84cf099c29642698ba60e0c1528a9f0ba60e0c1478a7903d6174c1c18041153a167c13384f304d208d20f5c36d0ba60e0c0f58a0c86db09b400641eb851e0a940f542c98fc61ffc05f83d9163107ae2e185d30b3e102450181eb017e030458c89cc83d7289c3f1853d0c861ae46458a2482d3170c2e9859f07060a84151828f054a102c0b48983148213c405f8a3314b2296c0f58c9f0fc507ae27e892e82d309bc20482a10ba6170c17682f5001a09b41b68c2702a202f428982a3051e300c031806b007a0c5418b87e71856033c687414185ae1662022cb91034e2ce2020c00d05420a8c1378c2704da054405e8041007a247c0958045180601ac18983190e2e144c6a4852105da34744118d8d181d04ae16b85bd05f103863d183571a590116006826f184e02f4020891f00f9010e2358d76808305441368521044624042ac400d808a0e1402287af054209bc00682eb017a05240c384fa801b09bc05e800d05460a8402287af0086145409582a5070623bc299880b0082050401480e10dd21b1c1dd86fe829300a4164400d825600340a48169034623ca0b4c04305422ca20a4c2a3054201143d78043013204ac5928b29025600340d28b3e813300ac0314043808a1ebc1aa812b001a0a8413780b719920de405e838300862ae40b481490132186c5928b3f15a2069468e82d507ea273c59e40998456038c39f8098829305a4150804519921ebc13780bd00862ae45ae838306f20d5400682a3051e02dc4df861b054608ac0f581490c360fd415082a3054a03944ae8b4315a6069468e847d05da2d1a0f5c3f501ca25740a48b2682d30a840228cc90f5e09bc05e8043157218940f58b5d1a420de4151806b062605a223ec54f080629420c1c46508f9044e18b831305aa0b5c1fd40458902108c26c82a30542011413780bd0d2a04ac483890511c60a3c152811319720df42c284e7136e26e44da85d3168216844bb861b0bc6060c4b844e7822632e406b8937162e033c2a183b110b62cf41f084e68b0b27844b089e301ae2c5c4ef80cf0a86174c1d8885b168216844f2411391d6044c46c44d992160a8c150804504de02f434a812b120e2414568800d04460b5426c8b250b0a1fea485c2a1008a1204211890a920b011415182a1054a24e448244d985460a3c13784d9001626fa49cc04505461204152893901ca238249cc47701ca2362474c2eb17551f3e0d287ce91a32e9c0d08b8e89030114483812b001a0a84151826f017a238c2408695804e018a022c9070256003415082a304de02f402288d1127201d415182a1001a04ac02288d1054a23a434a8bbc91d30e1c4744939967e0d5c072897e91a309bc05e804319920a8449c890111a124e6022826f017a010c664890702560034151848100ea23a41c4852705420a8c64d897109a60bb468e8ab901ca346c5d648e99992003464d85d309a5120659f835701ca24e44cf40459992003402282ed05d61c5c2404045808a09bc05e8043199204ac15082a3054a234464d8a19042e30fc2928d1d1572252c474845d0f4d252e0d281a91709011613780bd00863324483812b001a0a84151894b189225b438b8cc305f20b5416b8045143227c420c8157192501160358313062e0114473496d85420bb4468842313e1252e13780bd0086332400682a112960bb44b688d18a4214244688d1c92db0bb417a826f017a010c664800d0542326c50c85d30a4a0e2468e8ab90466137c663869c92971c5c661848087732ab41dc8aa0926733fc11a492f846a322c29b8a36920f241c49780e3054633244b84905922223341de890489b30a8411182eb1266) (ReplayFast.packedGroup 6 0xbac6b48ae085d701b427684e115be10dc21389de85931634134c4090ec9078e2bf83e48367034c079406d80da078c0d181b315c1078e0f18aef036601b40d28ae083c7078c0d98acb15be01540158d7111422b920f1c1b300da068457041b380da06cc0f18adf034e2b2c61e8ac283c706cc0368aef03522b7a0d9c06d033e3554561406d958601b405fc1b3159501b656a8ac3059201b46b48adf174217842f880bf18f62bba05fc2c915aa074c19e806d158635a456f84a5087a090c05f824503c6138411c84cd023a09a2164c0bf15e10afe50287bf0b4a16bc2d88aae84d309a422784531462121c5384269945a29cc243845914dd099e0e7833d18cd089e2d085a314d101b657080bf15e201b40bb8ad5039e07bc3148ac315ca17ac6b3805d159501b65708227017e2b0c03684ce844f2b8405f84cf017e2bc405f84e5048a090c0e681db13d627ec243844f13f102fe05f8ac283d72fac38f86a6817f02fc0d9cd6715c90656381817d8b521bea05fcad515ca02fc5618acb048a090c0f281d903961c6456f802911421edc0e18cf715dd02fe56180bf15c22b2c577846515de06cc6b48ade82d31a342f98cd48197072c5f58c9703dd02fe2648ae080db089c111817702f22b7c014879702a5010e22988968083072c56a403d87de0b8c058859909d20dca01ac941128616844a2400d943a022c006804302d200d40a8814b009a0bd403e403584de05a400681510296010c04582ed00820a8c1478223002600f40298a1b0a4a00d44b94043801a09bc61382a10546009c03583150d2a00f46598055001a144c615880b04de0a84151802700d60c641478695007a003402a83151856051418b804719660afc04582ed05ea010c02082a505ca0e2429380ad069e033c07a810b18920fbc2a581eb14aa2ecc03687a712e6117c22b8965077101b65cd806d16b5022e0218041001a144c15082a3051e09bc0b48151019600f405f805500d6318418a831705f230ac16a808b019e02b41c440bf84ce032c0ca82eb051e05a4137826902fa00340a2836d0086144c15182a5159a02fc06b80e508262c545998a1b0112104415783d084cf038c0be41eb8a26088c62c80be832b01f4065408b869607ac04540cb82fa05a41b680430082003415082a3051e0a941118099032a093416a82d705d6099c00980cb09e20f445aa837901c613c41da83f507ba0f6c5a181a5164d099e0a8804c832b09bc15182a102d202640be800d02a20db414780351b12286a01ac04d006a038c257417d84de05a4006815106da010c15082a3051e0a94111817d06f206540268d89137e00d401b80cb0c360fd44ae826705d6213c2ac426785f20b4c5ce88cf170e23320cac26f02d205f41bc800d02a205141b680430082144c15182a5007a065419581f718560a8c39841f785fa0c541e9835c832b0a3c150826902a2051428982a3054a088c1a5808b03d607dc067810b1892099c05f841309de0b242c8819485930c841f842678a4a25ca0fbc34b074e0d720f5c2d519220d720bec26f02d200340a8804300820a84151828f02fa015434a806b18c200f418a831705f20e2461582d518c505f6137816902620db4021804103d60e24293817d05d601f205ec151028a144c1118c2b065a0cac05e417d84d20a8c17c8d1d03ca085c0af817d1362117c4b7417d85420a8c14780dd05460a94150828f077a07dc4e1817d04ce259a0f5c26f06da010415181eb02d204c41b6804300820a8415182a5059107de15182a5132625a423e81f684cf065c4cd826712d50b2646788cb11c2235446f88d7119a079c133c16103ef16b40be4169801a09bc61340dd83ee261205fc2231a3a014c0ba40bd8a96160a021c00d04da0ca422f838305420a8c15280dd04ce139c137800d01ba309c13382a1054a308c15180bf06fa054405e84fb0592010414784f1019e1d3c0b487e714aa31240218cde84cf037400685130862003402084130e9d037613780bf04020ca416482670706003415082a3051e0a94613837d017a11c40a884fb09022adc50584050fce14cc6c4804d10ae00d430d84c509a20ed426c80dd11f1136617584af81ae2b1a240c4f1081a0eb42a180d105aa153c6c440dd840203740d58481032e27f2240c4f30a76155c358863f032e1f8c14289ff02d2272a194c53d065211c60068413017e09bc613837d017a05446588b11088e12bc3134329801a14f420984d9059202fc1c1851305420a8c14782a504de088c1948c2706fa02f40a884fb090213c42068a1b011231241d6854309de05a42a5847119bd120655b879b10450ca6175832906fa02fc00682a1054609bc61380bd02a213ec03e432985ae0924006853d0826136424083830a2609bc11180bd1b120ca229ec0410e9e120426c853c8a9f085c17c453d859202fc1c1800d05420a8c14782a504de088c613837d017a05140a884fb0a7a13c420683ad0a86034416a801302ea347229ecab7141614cc2ac82d705d613142684533842e207a27dc69500ea32cc03582f902261032273cab70f35136605f804104de149412682f909b2085c3a744d98902099c020828f1232065c48e448184de02fc134820100822532164c041054609bc05f82c903d708040f542c985460b244b482a30082117c4c8447d854a0a8c4c9815f02c6))) (q (ReplayFast.packedGroup 6 0x25d4225840f88a221dc161c2c3081d11463ce890108a221ea225c7290b620d1667a843310ee141c180884884c7023c01e82fb068a098c0cf840f12ae0e0438b838711be11dc5d9440f99ea23521a2c03d0eee0e1c08a872284c7023c01e8023001e005c01082630e6a0b0c5e8830107021cf2131c08f007a0e041318cf5068a0fae37283c786021bba1a2c789042a01844ab84d28587121c39f4263801e005c2ad87fa84071f2418087c082cb1f9418087e0814b1dc4180876a807b1ca42d782e50ea2211c483891d007a1dec0528203103a152433282dd1b160fac2cb873110de12b4050888502ca098c3ea814f0df5098e172891d05ba152442385af051a0a5c075880904b212bc37d81330f121e42101c7290b5e1ca416182630e520b9442386fb04061342131c2e504c6211a161c91d05ca211c25a82638e621bec0a781970fa9053e1078d5a814b1ca442382ff05f6147428f888510de12b422583eb0492166a01ec729123a241c17288470b5e0bec171891912960fb401e8c85096a20742cc886f110a1a4439882c3044214ec0b280a50e4e098c04f863d032e1f540a783c710b1053e2d784fd068a135c048840f1012225c0a78890814b1ca4483891d07da0b8c052810a84df0b8c25e411b860221da066c89306022152047c61b0e2e035439485af05ca241c48e80cd02360f5442c808f120a09bc28987f38602225a137c26f01aa0c541198ce909e10f5617e851506b9046e06a8729120e0c9418a83d50706046c393461b81aa1ca42d887f312d6186c1c387f9012621223f9c5af05ca241c404808d012624141c188588c37186c3f9808d0e2925ae1c0896a9053221c420883d0b4620a24b9c973106925de192831507a60e041ea4975916e16c443f488b99d20f72417c88b105d0336192802101a2252c066491d923a16bc2d488c68a7f148c29f806d0b051d7e17f875e8e7f0bfc39f48cb8046003c465815a911725d444585a9110525d62d985ab118525ce45d85ab10fd25c604883870e4525be43b85b3112d10e617f8505087125b645988bb0b4222da4b5c3250a0e07da4b4c327063a259e1698d3c92cb0c540078065041601aa4aec2d303b1252e1f6866492030bfc17d8900903f207c37947b18f62117444d49398fa2224c23b88b6926f26cc449492f85fe008c0078435086208c40a9492d8a1a0d723b4c2ff05f612c43b447bb8f7604cc09a87fc910f24b446385ab110d24b62d885a51115241e48388bf0b66221a48fc327062a0bfc24d84950386233a48ec8c30b4a22fa48cc729120e16bc2d28cb51185242e3d482731069241e2d785b11105241639385af0e21159e2a58cdb0acd2406256844291f3117422f889691eb0bfc17d888f0e5a1e82479c5230a7e160a1fac25907e923ae193831d11d31d9413982010989010e227804291c7113c42648df8ffa236642680910e391f7e0cb881c8e631cc43ef47918f221ec240fc81f0d9d235617f8023001e127c467c505086d232e67a815288ab22cc45184550f51221644288aa8f231e442d787ac910b229c2d7883090b722fc22a87b08e2730cc389484f917622cc2d48834908f22dc45985af1069209e03c86f6904722ec2d288b68d4f09cc353481f88aa1bea405c325063a33ba394c2fb176d0946292824d04a2148c39447ff862a003c03382a700c917ae1938315037a17aa3fdc2fb16011f5e11f87d68fc7015c1d38d628f9f33d424f47cd8b26317a114c2290112336a3d3c1710bce12ea1e0c5250f4d03a6074857900522c12074c0290056001c2a6841f0f46195c3118357160219dc57b8b0701d20f023dcc3a919b51ede1d58cda8f4f14843a744458492163c2224797806e05cc22344c386760e5c442447189861a2a13cc27908e11d9613982130bc51cfe28284308e631fb42d787ea8e33062401480511b0e09bc0a946c389e616b429646a785a61a9a2e3c5c709011ac626a86ad994208b2064c0c905191a9e0fc82f88d4314146a4467d87420f4a336cc1506190d962838480846f147c11b866d06c9186e049808f0e19027604e8cd882e312ec0b884c08c0b106422382ff00490d662b68331099a06e45f3849b184610bc5e9835918d517463e785d10cfa2c7a1c8c61b0c090e2e1c586c3072111c60b384708d1b070c24b4683954e2aa42d78a80887f10fc6704671928625042d789208cd730d461b835919d9190e0e58bfa860b149c29283048c7f2abc55885af150d189e11f823b021509ee13c827b0721186e30d8a3b0b4228e230dc5a90b4a2972302ca61147a16bc52f44e78af2139a2f5c53d093516160bb81ed0f721f543e8884708aa1f322b3c53d0386255a2adc387009d155e2ad85670b0514f62b185750b0514ce2138c5c815302a454644fb872e18ea276c3ad019911065ed867082d306c40b48c0a818f1814063403b8076110418444e5806e1a0a270c46b0992304226cc56309dd12be10f82c517d20fd2252c4f31a01042627b8a23021214b2240c277023911f616b8826815f0b7c057447185be34121fac4ff04590f1e1e3840c87bb14241388232816702cc65643db814600321e8c0f1189d0ef612282430472091c56380db159d0ee607380d915b50db6231833d080d0cb627888dc86530bac5614321834e1ab2175c2eb18922b92175caed048e090c0858ad501f6) (q (ReplayFast.packedGroup 6 0x3441098315001e019411c824305f215c41104213815209d40f280a90652084c28688f30e060b2c37580a905fa084c1e2892c8427084c37243e1842602a437283b98a1a0ee21dec50d11e50ee617e83cb06b90d9617f82fd08aa24dc29283450a1630ba1a2c2ff05f60a9c22142138dee02a417f870b06aa0b1417086fb0426116c37742e185860faa165c7290152169c0ed86fa858b02a413ac5cb0ded084e36782750dee02a410985cb09a109d636780a905fe0bec13a872d0b9623aa13ac6cf054e25a413a8273015216dc17c4275864e0bfc18e82fb042607e413a42af9176128c45140a981521fec007801700990a9e193800f003a005c18e802105f605c430284ba850b0bfc17e82231ab109e629085230bad09de0e681d316a502a605486f684eb1cb425f40a981521bfa130c23f1995096e27f84f3101102a613082ff05f61cb4036857d064e003c00b831d05f61bcc3fd804b04b602a413c84c50dae128c5da40a98afa0bf400b831d05f61b2c40580a90dce0f845d8425b8a42096a137c04311ea116445342638ea2114c3a44261807a0bfc17d872d0e0616e4379825b88a61bea12bc5d10da502c605082fd05f602c41b984091a05023601e808d118d0826193831505fe08b4282814712bd04e618a800f05f608243fd86d300ce04e211bc52905fe0bec2658443103d08b617f88ce84430ee41de421f866a157a106c037143d08161a0843e825709dc09541fb880a351a0f0c1fb03c1076e28185c680770d0401d403d8a9a00f20b1cceb0bbd058618b856882b30c64621411b8a220aba060c2ff05f61cb201ec0c1023622cc08d803d08be1ea201ec0a1007a0bec10882050ffe1f444138139830e2fda01ec0a1011a22ec16b803d05f2117c485411b8182028404682ff05f6046c3b2872d1186114c457411b8182046c48081390f5a114c3d241399202117c22b88a68237030404688c308be1ed2060c0a1011a09dc060838102360b0c22585e3042e0faa09ac7bb0f421e2c09c8784823703041c080a1011a046c1318861101e0e1c048872e8237028413b82fb0256046c3ff80751601046e05080c104ee04ac29081e5065217ac08d8135070201e439f83ea826b003c00b855a82370e0467a821107d5030605083650182028413b808d117604ac29081e5065217ac1928315079a033421c81b51196141419282ff05fa008460d82a301a22594278874c821f046c42440c1814209dc161810f02b2178c3b2813501810566161806d0a4202840468327064a112c407850704c104d60bb80a10e520c9418a8023001e005c01085e3041a085c4ab81570dd21b6c37786d3054604d423b83d308062e52087c0a10586023408783550602112c3b28901095d043e050808d090208ac16182770046003c17d85070896178c3b2820d02b21e543dd8b888183085c36740a1811a00f442080a1106a0b0c480882d089e20c2050c03d10721ca40468841108e2404110408f858620b41c283011041023601e87290afa023c4b682370b4220e416287290b4209bc05082d110120be41488275011a1d42050c7290b42202429b851b064a0bfc01082fb103a0b2c1378163054e1d4406880a10f5a09cc39688eb04020be445387eb05aa128c3bd80c116e6072c5a740a1843e096c11687eb02c2076c17c82d50ef60a143208639021e024c050872710b20de4437422d8402076e13a808d811a1c9a0b1c7290b42207413787d710120b2c27f821f0a6e146c17e82fb0faa0b843f582d30ed20804453823d04ae09cc13a822d03b61eb4393862d0942058c35e85870c6a0f6404f837310dd0b8639485a10fbe1f52116c25704e608b409987ac858b023c01e8729046e168441c857d12da0a8c13587290b421d4413782f90fae0b54006877b021e1c9a137c2170df508de01e883d0e52023c2be896d04de08dc162426f84de22ac047885a858b00f441e8729011e15f44b6806d064e0c9417e82730426063c26982f9049a0b442b3426f811e00f441e87290afa25b417f82fb088e08de37f8249047a153a047c57d046e023c131c22304c5023e394808f04de0e0442a8971100909be45b85a310fd023e161808f058601b411b857d0e52168c137887704c60e1c16187fd07022362137c7290b4608dc180826f06ca2122137c38105fe0bec22e87950e5a113c42842638a420c9c192850904c3160c147854a846f15f401e872910520e0441a882105860c04416403d8e520b9401e857d0b4a20a448e882307020b0c052c85d0602226a01ec03d014a22fc39482e5046e117c3c84237917e1ca417f82fb0e5a08862298884814b00f405282c3116d029601e808f91360c0442e850708661ec201ec7290b62023c01e8263014a221c4ba8d8b09b610cc20740a584c6023c01e838104de0d143b4844b06f60b8425a8d8b196a166c26d854907b20e1c21980a5058a08dc3ca88510e2a21141108812846f0c043d0888f0e3a219c40c822184c2058c04f8221046d0d16066826f870e0b0c42a872301221c5c4024263811e00f43948263068a0e04137845110460b0c2254451864e0c7417d8cb508a21e4c16184be88a303342568451060212be3d08457111d1146471885084df33d4225826f09b610ca225c89f060221821a2c7290b620d143948975081e221a131c08f007a1ca42d88263110e) (ReplayFast.packedGroup 6 0x9d40998457100102e60078017009e02e4033832505fa0c7417d85d307121a741fb82d500fa040c0fbc0eb1abd0656021819500ce01f40e08434832b06344978042831f010c3af80430a2602c409b80a9064e0c9418a82ff001e007400b831d00420bec2438caf15ce10dc2218285017a0a5c3e98d5f19fa13c4131418d8162010c17d8137031a2b9c0338b01008e0c54036841f01520c9c19282fd032a30a41c7839308120dcc11f824f031e336c2a5828105f60a2c0634195864e0c9418a82ff05fa14441ae84ef1906102c2a582910bb1063609b80b100860bfc606843505f61cb40548067064e0bf418e8b01099e011c0c084c5071e0e4c2048d8f06e5031e5d780c716ed05f60be8794821320e44108825108204243b3417d8f5a1e643da875b0213214c08440b1816222ca09bc0430152019c17f8729011a142c09b884f027205f4108827305f2093429e843082fb02a43948137109e04e41b2808c827308e41218138826f010c054808d0a16084a021c2ff05f623e4021826f11ea1cb422c87ac8243199c260411f83c2055a088c4f1078902a605480b1015222ca058c2ff05f6117c22980b10f5103261ab87a301ca311a058c72d114502a603680a90b8200f411b890104ae22ac22988be815301b405885bf01420ef412b8221015102c60be806d053e0acc39485b50162080c12d80c9058a099408f87410ff204444d481211ada0c94317866307ea154421588770a2207da090c9a900da148c17f82fd0a6a0ee2088cccd01261a8c31786630221047e14f82030192048408f8736824301b414f82b3016205f410180c9058a09940ca86a30c5e0c9439485b507ea04841dd83b70e7a0b840fb412182620654351866304b61ca42da806d0a460bfc17e855309aa14d429c847509de09b41aa84350a2d04461fa855309aa14e413640c982fa080c12d806d053e0acc05881e50a46097c15688831012044440e854905ba0464064877a8223019c160853b0536225c0908551046a044421583b50faa0fd403088110c59048603386b70c620fd40908131026e1c9c0c687ac853701b417f82fd0a2213bc448813107ea179435c829b04690ab60be820304b601b414f82b304ca14b412f817d0406096c036829f0566148c17f82fd0d46198c110851109de14d42a9829b876a0d72136cc55180a31d212fc17d0406096c036829f05661ca42da82ff05fa09b4180825f0a2e043c3f98a7718360edc0ca893307d5097e058829f02fa080c136806d05660794033825f0d6e18c4352829b07ea02440988ccd0e4e10d40c684870b0a1eb214dc7f9101209940ca425f80da0a7c159817d040609b4480825f0e5216d412d84d5046a11d4156829b1012114c400429b862a0c941e683f50c5e1a8c03382fb160633341c9881d008e0a6c497425f876e097c44142ad826210d2136c8591202114c428420382fa01b414f82b3016209b41e383e1055a216413284f304050ab63f984f704ca080e29686a30cc6080c14b83ea840714ec2a881a5055a080a1f5c813060220621f0c7290a460bfc17e851509de0f5429a858b0b120ed41f0826509490f860f28023001e220c09087270f5e0ab430e87d5100e07a43f543c7853e0b141368220878b1cf4180874484db05f4036829f05661ca42da8523064a0c5448082850a6a09b41e982c504ca13cc12f81950d46198c5eb855307760f5439e42c59106047c3a8426d853e05f405882c504da0ab43d681ed0fa90b1629182850a6a01b4159826509e614b435186630aa211d43af417d80da0a7c15987290b6a05f445f40b181620a7e41c890108a620c2058c29f024202c43938901114e019c17d8b01008e115c3d640b180da0acc39482c501610ee627782e18a220882165c04f02ea30ca162c2ff05f6088460684cd1731088622f8220816301b415981190e5216d448083890162114c3b942b3920e23cc1de850b12de0c0442485b310b10a7e441890104bf114c43d42578a1623ca11bc8f90443240413741958e5216d4361817d88a6240445541398652079417c40a98fe62162033c6f70272019c110817d0dca1bdc03680a90a1a23cc1f08139032a1ca2110c38105c105f61aa806704420e1c0be83ea8443019c11b837b078e05f61f081390e5205f437b80a90a16088211bc3550dee04e4170838e84270bfc383413980ce02a42e486f680cf02a400783150272019c1598064827302a412b81390a06097c39485c50ded04e60118021001e005c37482130dc6079405486fb0b661ca414f86db0446143c47985dd027208da14fc2130dc61bec2d980a9199a1aac32686450dbe0a7c08f86c684eb1f543ec87c10eba1f0c132810884af100c12b825f84ea1baa12bc72904ae02a437b85c50df5095e201825f04ae1ca212fc529042602a441783c511e616cc165425781520b1410983b905621b8c2cf80a904ca1b9436d8cb70d4618bc12f8131056615bc12b44038152140c20186fb0dd61ca410985b30dc5100e2b580a887c3084c37143c5842602a441788f300da21fa165c06d10690b161098023001e005c01086e30d8e047c374427584261b8c05485ab0dee088629f8702842702a41f086c704260c54007806505260aa436f86d304420b1413a82f905a6065c36b427585520a9412082730a7a22742e8422187c2008419280a90526))))) (q (q (q (ReplayFast.packedGroup 6 0x72426481a709822f6409e857d02f614041f481d102520e740ae421185423124150834104222c6c5a88a071719084607284270e36109c59a839707fe0292088c33500aa071c235883f0682084424e811104290a9e205816285430a845c48b59173205e40d082a9054e31046a18bb6854f049c0d082a685532e240bc864316590a9e62d8628854330f45c48b2d034e13845d784270f65085610a83b3069a2b2214fc1ad17fa17c430b8532814b1e8c33a80a485370d5c4584295872e292a142cac904a909d62f382c684e3061c01480330e25003e007825484df014c043802484cb070c44c426381ca2c1212fc02703ed09761aa81f484b7071c3cd40f981f203ec5a6413982e604e212bc3fd167508de03f8698846b011c1c5421191220842116c39103da2a3c5f78a9084430a8c169880d03b108561d9841b06a20092109c5470a46336c21783a906920d342cc840d047604741c44211948e0ecc26f8436841f077c04d88371901082e6c984be84132bfc0bc8afc840f09242f386a8831f2cdc0c78b3a840711bc3ac41fd8512152a0fac3310d6507860e18d3e832b070c0c7416b8662131c0b5416f88de05ba01ec03d0c09063e2638cd0831b01d4327417d88d605cc1a1849d01a60ac42ba83a9126a056a035c34300d505ce1a1817282df0eac0694033802a00cc0b7815282eb0eb44604173875611cc069416d84a60934081878082d711ac5a5401d866600720b2c253049a040c68b416198e60f320a7c3330af203c433e414d80ea06ec075869482730d0c64e813797ea034a055c4c9037a158c640400f801e02aa057c00f015d04d600783da8167003c05940a3801e028a099c00f114904ae0078c2a8223003c2a0410f801e2f3a084c00f09550366007814c81a7003c1974025801e0092066c24f001a2032063c3ad1a8a13b2060c08719b502e611480d28163106426240a9990605842ae8759079d02961ab83be8143187c5f8408f86a2336a046c1bb196501ae2c687a680cf05ac2f340438b4a16a44a9403d801e05b40b980248047342c4a340219936179c3a7401d81e233f200bc167097d003e0218067003a00f4007808d014204ac10b88b6801f010c2818021003a003c00b8433009e1fea010c01d00860e14011802100d6124424580cc80d7019c04680a1041604aa010c02300860c9c18a80210a06141424e4023803a010c011806b0142140c010406b80860e1401e852105fe0bf409c84ef0e7e140c052402389b60086021827d023a007617d804315ca01ac29082ff05fa14bc2778535011e155c054822d0162070c2908327062a008c007801d002e008424d81530b720a5c05e40b1808608b4098847505f62c042cf8067062a03040a3814b008e082465785b90d422ed405888c7115620f439584a3022a1fb40f0877e8163019c05880b9101e200438684a3022a1f6c0f08760817313fc1fa8ca10aa102c63f8871109fe0974356855081530bec0218ae50a42023c2ab806b00ce0c9c18a849d029e1252047c0430a420bec57282ff05fa14bc2778b0100d6019c011800f002e2ecc218808f015216e42c4858b1272110c030807d040e07d416540a9811e0bfc02182fb0a5e10c42908ae505fa13bc298806b00ce0c9c1928023001e0c742a580a9017201f426780610162030426281fd052e056a058c2fb0086008c00780b081730bec02180670046003c10782150163055c5c483dd026902a604782ff00860bec297843117662c040358067001e005c153834512722ed403082af00fa082c10381f50bb6013c1c18164811f0bec17f80430a422b9417e875280d7010c29082ff05fa0bec058850300d6171457284ef0aae157405c8431019901ae394806b00da0ca409c82e7106901ae0638729008602c428180a90a42019c19282ff001e0bf400b802109de23cc2a280d10aca1cfc03580d9056a10cc107807f009e0e141c3808e81b31ca4021806b12e60e04066406b8086140c18a800f055201ac05c8110818f010c05885210a7a1ca4192800f065204e45a48ad905ce1cec06c8d5f159502c6021852100ce02c4063808d014204ac09c82170bd5031e0218521062a0bfc17e82fb0a5e2b942778c830172042459680c7078a107c38d8bae821302a4021852f0a420c5417f82fb15ca320c05c80b1180608b45c483c50212109c42640b18152010c290831505fe0bec0588bb315ca14bc641843101720f1408484231099042618080930ff9031e1938315063a1f4c27840b985fa0d72058c04300ce0bfc17e803d011a0284095820b0e7e0aec05285071835023e047810f0b56112a054c0430a42088c17f82fd04e202a43a987388153010c290822305fe0bf428484ef064e0c7418a87d3015202c405c897709e102e602185090446148418a82ff0eaa00f4641843107aa0f12058c0b10086148411182ff05fa14242778327064a0c5418e82fb0a7a1f4c24e849b083e1a8416185cf05720f4c14080c68163010c290822305fe0bf428484ef064e0c9429e82a1052a02842a585b9123d02a618a888b00870bfc0218137016202e438580a88173019c1078215099a24ba054c18d016201b409b859f008602a418a82ff0046003c00b82fb031e06543fd8487195e013c5738153088610dc5c4851101721764204837d0212205c0ba8c3305b60ada084c17d0212) (q (ReplayFast.packedGroup 6 0x1e0c08a81f90682132410d8c7f0496084466482fc822b153420f873904fa04540fcc401053504560828a8113ba04544ad406f805e005c515841f03861e0c150806f005e0794194834108d6132464e8017145602ac66d869718020d440c2c34108d6132464e81e5065200bc0e1810f030a0872037c02f0992005c51581c30f0633d410e4017805e070c1a0846b002e158c24784890ade01bc152814102aa05c4260827303f2064a037c02f0386005c2ba848f0ade02e4244833500de31fc08782b284471894183406f80de00bc0e180170aea123c2b780b909120cd40408325161902e638b843302a901be235801709120d042608c9d091e00bc0f2886303ae0ca414f4017805e005c26480b9045e01bc2f1846b002e132401780b900de0a3c15184c70e2e08bc242806d066a0c5c0e18341015e2d74068808101cf13c465f406f802e02e4017822f04621214264806d038610740378523096a12b40738669053d06ce180890e831f245408dc909032e246a073c52306821894607830d06de0d9c12a859309dd01be00b84c7081a005c242802f038611ac1a0806d099202e411780af098e1c5c19a8475023601bc0c780e71781046e1c882cb057e021c11681ed150a16b454940b9802e121426484c7005e070c0aa866919ce02e2060c941089a24f205cc017098e103400b84c9005e12140e18155098e0adc33282bd01aa0c7419a847501020b04037c341031e2f1c5e0806f16cd02be334826103262f540b384c4810f2e8c1fe8ba4802f0c5c18d802f038610741a0846b193a125c2178017044608bc0a28151015e0a3c4b38135182a009405c80c1010e0be2060c2f5090210340a084e902360e4a05cc46b193a05c42a580c104a902be01781c3092e005c0a88145045e088c20f834108d6327419a8317063602bc0438665057203cc14f82ad0b2602e2043c5890b1e336c60a8025010e0d3c142412191fa0aec48640af84460d0464e8171098202bc09085db0bae0dec1c4830705b2004c0d982b882431c5c12b4017805e070c1a0846b02422b0c13f83270cd2005c11e81d9066a020457f81e9921a24940f4891684ff00bc19a81211586070c24b842f068211ac64e841d065e09fc4b3835305220bcc14f42bb83ce245a148c2f90cca0aec313829086a711ac1a0827f12ce0cd4090802f03862b0c24b841f193a05c41a982f307110d4e040840d07160a8213fc335024200bc0e1832f1586125c1a0846b193a0c5c15e82b701e60a1c1458cdb055e199413f8c1506ce1ad213fc6f10b7609fc1b3838306a50e2e1c7893e84af2a24150417f8346095a090c02f0386125c1a0846b193a0cd418d81e506520e2c087818502fe021404380f319b60aec15e854902410e3e4a885a3129d0a4607982911a490e2e01d8341005e070c10881e5065211ac64e833507120bc410e4389982a314c12a4387808e0e4a14dc29b1775023e1a08037058a00a44508025011e30021c2ccf5105502ce6198341006e0b14014804f0d6a050c0598d0686cb0d0401b82c500ae228409443498da20a0c36681e70da90d1667a86f8865f002c67d43278cd209cc00b412980ae04a2106c03700960dfc1064325924a25342d48950863b00ec2e64315929e25342d789248603240c2d78910806300ec01842ff8012006c0ab42fd869a0d241c642fb815a0092021c79f008624a4493422794d6089c53642e78f7e285c50942e1875631f2062c341095a031216ec8e1134e235a165c63f150a2ab42d28a82858b149c60e42c386820942160cd330f3d0ad6490891503d22422159c07b0cd2008e01188fc855f05c40ec84c085530d0425c82a9068e0c3200bc261002e064a156c2e305be130200bcbd5002d0aa62868c2e85432cec38d8bc084af2ccc12b8b34821f0d04087421d80f2087214fcc150076309435a42638036054a10dcaab154e16a4540410f805e06e40878211030e01e210ac36b07f506160c28c1501b1021623584c9193a06e4005801f010a02240a9815b19b606140bf8d370f99084626481d718be0b5c10c410f8992075c62f82d7043500c643a8c150d6900be018802f160100c6018810f00aa0cd460083a508d61e1c0e380f10af234fc0d0828d03a3068411d82d1184e0af20d0c2bb057209ac613410f868200bc5828afd084e0d5c3d186590cae185c311810f04122bfc0d08c5c821f00c40e3802f160a0cd402a846b0992098c08741c980fe313a0bdc575093905762d086be806300bc0188afc825320cc6004031805e2bdc017803109c204a2018c02f00622bda094c209053e2bfa018c02f00622c12088c83b0dea358a062c3ef061900c6213871a805f0a8401787e3006201546b18027068200dc67086b5015a30e41954031854200bc01880e30fc6035c58a403185423124150802f0fc600c45b48b1b16a21abc5c64031854200bc3f18031161e2d345b084e116a603140028a6480630a8401787e3006e138403e803100762fb40048d63072a044407b870e82232db45bd8a65035a000c27c403189c22c5459a8b230106365a017c2a1189200c4150802f004e00dc088403184be00be150821116be2e2c59980e3189200bc07d8bba805f2eec19d842715d22bac1a0803708d6016c5f185f10bd217b40018031005e185c2fa86610caa338435a8a6500e60c0c21e835f1746) (ReplayFast.packedGroup 6 0xd9401781c3005234e41a08037058a00ec35a804d009e0d9c0568c3319b608442b185930512304c05e82b680f700dc1628388802f00bc0038017005200dc384848f062e0d04162846b00760e2435a836719b6164c0fe4017800e005c0174057950229340f68a10802f08ec11e8029006e1c2418d8341058a02ca003c02f038610742358017010a001c03d8499093a01b42ba856300ae04a41b883a9159220fc0c982fe80af11ac01781c3093a158c2ba849900da10741a08241045e13bc647805680f700bc0038195010a005c03d80ff05f20dac089407b805e021419a8ac30386001c0ca80ab002e10741a0846b00f60314079848901020dac564819302aa189411882c509de0b84145829701cd03ce2358c9d092e031e2ba84d8818b070c1a083711592064c111407b866a0c5c0178007002e070c1a0822f191e01ec244836b061212b46a883fa80f7001c01781c3045e323c1208ac3002e10741a084970aea158c277805786e20c1a003c085002e00bc0e18341000e1e0c0808ac300f6015c08a80c50bc60be412682d506d605141fd40c583861e0c235824104e6051441f8733069102be36886e10d9a021c0f68baa80af11ac017841d0386005c042842f000e1e0c0808ac300f6015c08e809b0906107c1a08305028a20fc37c87210541015e0e1878308d6090411e823b045e051441f800900361b4437081d902a61dd42e68bab0df21c8424186f4800f001c0428017068211ac18b8335090a02bc4b3805705f2170c134405788d60d04017808515860c9c4b38007002e070c117832f0102015c06383ed055d02be1a08485005e0cd42478317085e005c057836b059200bc0428ac3068211ac00b80f3159202040c981c3023a0c545d580c5024103ce156859507f503161a08c9d0cda12e415740af8682005c057858d062e09a2057c335010a123c01781c3045e0af415b834108d6121464e8ac3000e005c0578cdb051603ca057c08101e6334c1c083151619001e0428017005e070c20e846b000e02bc24c849d00da15d42b180c502530b0c27740c586820dc41d483f3107e0fc400880c4815f00bc0e180070f06021400b8101158602bc03d811502520be412682d5028a1a02094c13303860d04235824104e61f2c0a283f7107e12d41a44115885e070c20e834108d60c9c24d8139054a03a413141019af200ba057c017000e04cc01781c30f0602145618081025204040b28483005e11ac0a2883f015e045436886e104921a045d587790ee90406017841d00f60402094c02f083a11ac120823d047601ec0808483025205161d487b6825320fc08a86d10dc207643ba8baa820310bc235809b8dea04e2003c085002e00bc18b8007032a026c07f82f905aa1a0207fc27304c9026e003802f066a2b0c00b877d062e070c04d848901fe02bc340810105b6043e07982b881ff0d0411f823b045e323c68884ad11ce21cc081409b866a0214040802f0386001c56180170efa0c5c20e834108d6125c2ba856309de0dc456483f3055a026c12a80ff00ad026e00b831706821df40178085066a2b0c00381c3092e15d420e856309de0dc41f88ac9010206540558265045e0bdc647838d0552026c0f48baa815f0d0460a836b07e603141f840ab8e2e0c740aa409b927e25342d98924801f248c4a4893a800f00bc56180170efa070c1a0846b090a003c4b3800706d6005a007c48f090a00bc56180170efa0c5c18d81c3068211ac1b58ac907e60fc415685911a7608bc0a28151001d001e33b8d2704f6001c00a8cdc810b005c017841d068211ac0f284c90652327404280ab1456336c2178371027200441834085805e005c0f2832901360d0423584c9193a0214431810f1a4d021618d802f002e0794194809b068211ac2648c9d091e043c04282f11a4d02161a084c903ca0ca401781c3043a06140a582bd010a03ca04dc34108d6132464e8055066a30040b987b91455015e27880f311b9005e01781c3002e1e0c206805680df0d04182829e80af026c0178d79013601bc01781c3002e1e0c1a0846b1586015c24e8563054a0504057815480af00bc04d806f0386005c3c1834108d6015c2b184830282259c1574057805e070c00b878300de10bc240809b00ae01ec082817b0252300423e84f103f102be13980ae83f30b741ef8bc682f7026c00b805701e504a603d84f10d89026e037802f0386005c3c1841d068211ac0f284c9015628ac0538329193a050421782ab0252130460181ff065901be01781c3002e1e0c206806e810f026c390834480df00bc0e1801700de015c04387831619015e01781c3083a11ac02b8c0105860ebc1d88ac31066336c0bd408780de00bc0e180170f060d042358087093212742ba8563017207e460083b3069a2b2417e82f702aa1894158830d180612b403d820f903634cc23685b312a907e6004801b0af6055c3348c7e810f01bc01781c3002e1e0c1a0846b03f2120c1078c011b22120c01780e9038611ac11b80870e7208ec43282ae810f01ec1928c7f097219a40908087127d07e6037802f00fe301c07984f111c2235c2d888d2822b002400d87cf06c501be01781c3002e1e0c206802f002e070c3c18b0d005e0794194834108d6132464e8017145602ac66d806f00aa30041ca80a718060354603841d085e04a42a6841f0386))) (q (ReplayFast.packedGroup 6 0x32043c24905ae0b4c13a4017901a02ba006c02f001a131c24b8caf063611ac3d58c9d000e081c036858919b6002400c8016809f03346194019805206240a1826f1a0d005e0178009002e0034263846b0f56327424b8007195e081c19a807d0052013438c8052802f00bc00684c708d61eac64e8009030e00a424b8007195e01b42c48cdb040e0cd418d8d7305ea34d40ea8017045200640c38d3503aa0bd46198d1f00a634dc095836910e602d200ccc330a62326200bc28d021d003601780170f8e00bc0e180170662001c006846b093a2edc00c807d19021a845cc804f010e12d4062404f805e10bc2168007009d021e05c8007010b068c596401988d6001c0068017066200bc24e8bb7085e10b4640800900fa0062027cae71075006605980430a4620ec2248108802f00240068007005e11ac00b8055066a301c60181c5043e103464080bd176e013c35087d71af608845cc8019044e00fc17381e714a2294c2d08a4e807f00fc47880d8809f005c004802f017a11ac10f842f038a0cd4640840d00aa013c16582130211013e0148cf5023a127c13e8015009d005e01781c3002d00d6235849515120c4c25d82af02e2111c11d84dd0239005e00b846b112a125c004800d000e00bc04380350cca12b405d840d017a23a404240bb9ad61c5c20680bd0ce22eda01ac007112a00bc0a48bff0052031c05d80b10e2e00d207ec1a301cf2cbc06f8b12818f001c20680bd176e24844a285a5128502c6235815b0cce02c205dc46b16ba189401e895d0989005e01781c3002d00d620680bd006a2eda00bc087005e002400680070176148c00b847d05ae022c05781d91902031608487650691022e014824f047a0604406808b10f1005e0178007085e199400b8bb7173206cc0bf840d0ce102ee003800d010e00bc2178009176e2e6405980b902fe103401a40b9921e24442d08912816700a467a811d093e02ec5cf40af8bce11ac18984850415005e08e8481002d02ae03388e8810f003403e408197721c6c598406d88d60c4c24287a6803311f40844017845e0ada006c007005e11ac26481b9014e1eac24b8331193a10bc10387a70b32199427480090052061c20680bd002e0064020800d097d010601781b903aa07fc138400d885a10642238153049e00341b988b5071900663418bb6802f1c5c24082b680132c04003c00718920022003c02f001200a400387e3002e00641238243048a0bac4508aed15b22b54020810d03b203f200cc0070af2006400b8007005e01b40e18d7280db0d040048037058a00bc0148007083a11ac25081c303c21f1c3cd842f070a20ec6b1801b050601f467986fd0df21b4417c85e309e60b44380815d0db9006600b8341001200dc162802f0052001c3f18331076a107423584a1038607842bc87c70f061e6c21783851076358c082807d0dc21b4437c86fd0ec61c842798bab194e1dd425a87008013001c017846b001201b40e1879a801300bc00384e1083a0d042358009098e05ac64e8086801300bc003801909c20d0423581c30f8e1e6c04080ab001209041008caa801311ac27081e1085e070c3cd841d107600246b18201069102ae3eb866904e62f5447440199586005c003802f083a0064263816b0ada09e4043c07f085e044200cc017000e0ed4017841d08d611d40e181e10af21f1c2178081010e20ec00c8d62810f0904126806e803304c405786fd0dc2021c0a586d909fe09643584017800e0cc4017834108d613245158c9d002d002620e823904d620ec6b1800904c5005e017842f066210741a0846b03ca029c19485610ae620ec66d875900322dba003c0071892005a03dc1c318620cd40be8c02802f00bc00b8195000e070c20680bd00f603fc0558085030e1a9c17c891505a2046a055c46b005e005c03d80ab032a02f42068007182e0212055cc030556087a042c195038611ac0aa8b5d0e2e0a9414782a3043e2c8406884f1152d01ee0178017032a02f4206800700f602ac0c38341006e02e401481c318620b1420e8ce10d6a02cc04240ab805e061c01b81c3008e1ad4062834d0156031c2448c0100aa3062063c037005e11ac24c8335183103160178029038630c41a08037058a107406380ab805e11ac10f807c80f70d0403d8017000e00dc183802f038600a41a08c31006e0b1420e846b19c20d9c0798cd7095a158c1448b210a9501ee0178017000e00a40e18c3102920d04055818900f5021624b808509620ad45d540b9805e001c01481c3002e30c40ca841d068211ac38b80b902aa056c26f8575041a03cc10f8788816715d42b1892a810b125c25682ca802f001c624802f083a001c2178029002e0d940e18783068211ac2068085090202cc0c3818902861f5c17c824305a20b5c4b38483068200dc162802908d61ad41b38cdb0a9623c419540b3810a02ac16a82d305a200bc0e180170f0602f4217840d083a001c0148365016502f66ab84011a9902ce05989d913b6065c4e840b381f22d8407b8b7a815700bc0e18007005234e4047c341006e0b1401d864a810b00bc0e180170f0610340038037005202140c3814b028602ac059808f0032015442f807d0dd21b2408c86e08167158c14482b6815700bc0c380ab030206241a0807a815700a40368d67102a2282042c02f002e1074003842f0052) (q (ReplayFast.packedGroup 6 0x96c07881c718e6139a008c3d101e2071c083807e801f07744c7400d8662200a004c1a50195001e003800915ca15bc0064009800e2b94006802f001e00241558c028013001c572800d0af2003c0038ae5001a00bc0088343002a002401480170036060400c848b054a010a00dc0170052008424584890045005e2488483010e005c00d8cf305f1005e235842d085e120c2478138802b00441a1800f000e2b94006802f08d613240dc8967193a0024014818700820a9425f841902a50046019800715ca0034017800f00222c040148017002a060400c848b03b6158c15582a5052605040ad80b1003e106418f80d1007e236a019c00715ca0034017800f00222c040148017002a06043c4801983860a9401e4015802e00bc0038ae5001a003c0088b010042122c00a4017805e001c572800d001e2c04241808715ce005c2b18018802f001c572800d0906003c0438c7f00222b9c248802f160200a4027807d011601242f38033058d0046007800715ca003401781b90012061c0088015854a0552008c02f030e00a40dc84c9001e001c572800d010e31fc152815308320b1c5738040801f003c00a833508d60d0c02a802f00560044515825100f500560038ae5001a15e40038ae5001a00bc008800f002a00240148017091612240118bb703be1e245cc800715ce04cc572802f02fa13c404288cc80470d0c235815502ae143c128801b025a05bc09b4017805e002401181810312001c572800d0022003c1a18015002e11ac64e8bb700fa014c1924023805e001c0088015001200860e18034802f1ce43928264802b0044003802f099206e400481870e86055420c87171359003e017800f180e004419a8a2b1806001c572800d00421c9400a83cb07920e1c03f4015800e2c04017800f180e00840038ae5001a300c008840d0056071439285750ac60ac40ad812d0045003e00a802f0386005c0038ae5001a0084392800f05321e2420680bd176e083c25a818e807f2e6407e803f1199003e206800e807f038c073400f800e00bc572800d0042005c58080290022056c20c87250f1202f45db80c1001d008e0238ae709de08d41a38392802f008c20680bd002d00f6571846b02b610641054023800e008400884c915ca00343928a210e5a13ac26e835d081a3312010c02f000e2b9400680110046122c0aa80210562300a010c02f0022001c572800d0046122c01080a31601008e235802f002200f4010800715ca0034580807d004600a438b8739184209f4024403d866a365201ac02908d62b8c24c8b5d0c4a0c6c0a4803d04150086008800715ca0034017846b099206e4515821915c62d74312831b066a075c63f84bb043a00a401e4011800e2b94006802f08d6120c00883430042019c25f81670416061c580402188d6001c572800d0906123c017842d085e004405a802100fa026a010c02f000e2b9400680e9092211ac241848f085a10bc00881390036054c09980b509c20ac4278874a8023001c572800d0af202f4206856300421c940048483091e00440178bb715ce077c00b8019180e35ec125803e8033120c2358c7f00320c8c3d340198032336a010c00715ca00340088483092215e420680bd00ae2e6200bc07d127d00560038ae50af20032008c00715ca00342488483005e00240c3821903ae07542488483030e30f40748ae5078230cc60c801502a61c5c010400d800e00bc235800d0686004400b84c70b1a259c3d38035055d005e017846b00da005c062406d805e005c0538011001a0d0c003846b00da121c05c80bb0e6601f4055834880db11ac0e1849a802f00bc003800d068600440048029002e1a34246803500da0cd4198807d176e03fc47782f90bc60b4416a80b105462e5c2a184f080db00a41a185210e2e120426f84db09ba070c0798cd700871d940584017805e0024008800d000e01b4249859500861dbc00b4043805e0c6c006800700da165429180090b22336c00c8011085e12042428493085a107c198833500520d0c1ec846b008212fc20c85e70f2e00f40a98135049e057c114834b069e0a3c151810309e2020406e85190a5626ac4cb89a112c6256404f8361013a19ba01ac4c90372125a008c00d0022131c6b04011805e11ac00880c5006a12340178009016606040c4800708d6004410f84c9001a01f45db80af0086148c029c5951866014c60c40af805e00240598181006a13242358011005200341a180070a421c5c6b5815b1a12106469580af098902ce017801108d602cc062c1c3093902ce2358035099200bc0088009043e123405140af8b2a30ca051c07d11dd00d60178011092e06e42358495063600341a18c9d043e002401a8595005202bc0c4813f1a0e014c0518c18815f00a40594035805e125c0dc8007006a2eda008c02f001a001c057848501722edc05d801119ea052c27a86331ad502e60178343000e11ac02a80b8802302bc24284c9005e002401480bb002201f402640bb805e00341a1800708d602e60698ae7028902be017842f085a00240068343000e11ac64e87a7040e164466d80b5015e051c00c831b190102d62358055066a04e2057c00d0686001c2358207193a00bc0048029015e02ce03e8558815f00bc006834308d632740038207001200a40dc821903aa30cc60c8c99002a33ca006c02f0386) (ReplayFast.packedGroup 6 0x81462480bf009200ec01b802717da0d04162804b08460d0406480091745012e21a842300ee0096199812f004a02a41d18061014d0126211808e806302041b7835f0682338401d8205189200dc16280bf00622cdc5e18b8f004e01d419d84270156321c025837906fe02d45e5840107c62a545be835719762ef2018c423006200ec102812f01020d7c624808500922cd2042c077010200dc0138025029a02b2024c33b1666119407d8b748063108c03b803b010208146248037025e00c459a8075010900c6211833b009201d458d846501f6328c0188b14810b009c65d82fa80930cec01d8205025e108c03b8081006e119402480ad004a009c026cca3162901262118cbb163603ec018c12703520e9c040836f06ce08146248341006e0b1405f8ced01de323418c803108f61a2430a8655027a024c62a4031868226e44b0862700620b8c3f382ad1376267426585a5167500a6052808500522c2467b8afe80530d046248049019200a2024cc49174e0b3c5e140298052016403e8037009a05dc079804919a903ce040803700b230641bc836700fa0d040148c87040a31241628ae117462e9435780dd16d9029604280a515ee1f1c5828aff005e2c22052c341014a3124064c0c91786039e1bb86468193119421187a30cb219441fc84fb185a2e92052c0a5166e02be3e38bbc814b3124211808f014a1f1c5dd40a586761f1c0378ba2811f2c8c59a833b00dd0216042808f0d362c22047cc49068200dc162818700520794194805910560814040808f0076338460c836f06fa02dc05a80a50d362f0a052c69b1796038c34580fb0802183a042c085014a2c2423280af160e0dac21187a30cb20fe423c8b0d18da05d407a8a0115f502be27d86511151029662484e500ea2cdc59a84230191021605780e901ce02bc0748c4915ee015404280a481d32c1403a8b3281cf039c3e38af681cf079419480b1006e2cdc5668b35040a0204232833b18320d9c1be8ca306f22c5406ecced18ad02be05784e5160902be27280af15ed036e59c8b7f0d5e2f1206cc0eb038225fa069c3970079031e07b80c6802b089400a40859aba0212054c00b01510336076884b0196067c1408be1001631ba065c33d08ce074c0938bdd00e5031e07d8b7a809f05e40e781af009d028605085f6818b21ac5c1404f84ce07bc001804f0c51030620f87c4817b03bc2a1409f8662027a05dcc49176902e60e781f1189902d626582ef088a1772027c613009d00d61ab803481670e84202876d0cd502c603a80af8666193a055c36f0316023a010c4cf004102a65f080ac814f33b464640a5866600e2051cbdb0c8d027e266856d117a102c24d8c230baa0f3420a820280a710140a74039880a0e843ab84b70072014a04ec1a7024e2a8c02e409b865201b6042806c8117119c698408581da0e9c6868333067e0dac2028649053a1db4622815880db0ccc02a833f06d60e840b681fb00a6034c3e582e30cda040c1278416802f1334205801680a710143c6404786d605d2020c7ef012d00fe376871f189900d6041839901b602943d18a01022e2822010c035174e008401a8bab0082011c5cc8ba315fe0ccc2058329004e00fc211839f16da03b41748be1010a0d540cf8ba906063014605403f96a60cec194842300a62db46518463007e2ea2029c33308160ca407682e9010a0d545d4830308c618ec3284047804200d40238b5301f60cec1cb805306be01b45d48aff010300dc35a406d96a60db42fe805784ee01ca029c0fb067611945ba4047806a2e62020c03500422c8c03e804716a61abc0208b6c808f2c8c5d183ff0529010607780e311b900d602b8021006a2f2c0208b090f8e2e3c0238b7d00822d8c464819f0396049c0368bf2808f01041d3801c80832d8c07d833b166e0b345b14035806a015c02987c70042011c01ac05701021f1c0108057006a0102040c02100ae00d45b3833b01f62e4c21581cb19f21d1a01ac081020a03e404587c70069022e03e88ec8103020420582e906aa108c6978c2c810302040778b0f01c601f446e408788c609b2040c0350f8e00d403e8081006e306404380ef006e0e9c43e888d19f9021e08280f911d902064988b2c806b020401a4085806e102c1028341058a02a2040c333084610d420585710822041407c89de80f7108c037cc2d039607ac34280030331015e02b8bbd00ae00845b1833b01f6072c03985f70ce63252036cc5b0bed014e03f8209032210d4029405780ae00840178b5f01f601b40e081a50396274c517877905be3142036cb5f171610ac004cb8b02f2002201ec03d1515019e2fb8072806b01f401a4057804233dc2118b33072e2c3c19d888080a7108c47d40498be218ac024404f82f2109409d40498346338a023caf712622be2021c33b072e130c0018465034a072c4364041967624c45b3403f8ae20a9c17982ed00dd00d62118d18806722d4421835c80432f1c01980350f8e008201acbc308462e945768b35036205a401a8cd5178a15342f88bb107f218ac2058341054e2fe4172846103e61a7c22f807d0b7a253201ec5fd06d900d60d8847f19a900ce5e18bbb174a00be211802388ca06944384021974a2f0c2118b8d003705e430c4019837e15e46088c1f0f8e03c40d081d11a9d005e1988579037a30446118160802b)))) (q (q (ReplayFast.packedGroup 6 0xb6004800100862ce40e98acb000a2ccc03e81b9013e2cec03c8b2d189200b459a40439806035419a8009000a1f1c5df8d7b16f2020c0e98bdf00822c12001c00300832eec6248bae80630cf402b402d98ca007e2fc867b0bf61a4c19e857f080203ec18784a68027004c5c78001163600140298b8a80272e3c5c680091722000458d801317062a2c2fb86070b0200b45b4401380022c6c61e8afc800b00040028047166a0e5c009833d16e200040028047166a03ec009833d1811003e23184a6800b001400783d900260cf402c846300620152007c00500260cf4233803101462dea002c00f029a001400980e506ae1104583400f8026007c0e78009001e03ac0ee802d01ca30ea016c0eb04be0722007c00f00b2004c00f80c7189a17dc3398607001e01640638b810f7a32545bd400f803e003c0278012801f039400f802d002611d40e7800900822da407584cf001d0106009801f01a60394004801f0026073c0ee81c1034a25f40758054805b004c231801f039e0cf402d401f8026007c02080eb005901065c1801318062e9c231833d00622db413b8005174a21a42fe8c64800b0014009401f80262bfc013804103ee2e9c4eb801f0c410106009802d96da0e6404188b90c1a00b41b68ba6805b2db40098045174a09dc6cc40138012000459c802d16fe004c5e4825f1615004e004802d16fe000459c8013029a2c2a009c0090026010c5e24013802600240168b7f00022ce4020806117510106004804106762f145da8c4900b2000459c81e5039606940ee807f038223fa020c00900ca2ea403d804080cb00240168b7f00022ce4030c0eb18c22c2a021c043175101060048001167200ac0168b7f03ee2f22016c00900022ce40168033178a01045e483351b322c2c0c681cb17510106004808301be00cc5e287dd0c160cec1cc8465062100ce00480bb00122c2a016c0091722037c041802d178a1f743048655084e1e8a016c39900b203dc3de8609003f1954382401380b200245c881a908ca10ac438400580b2011c00481d3000a17dc31480e500263124075814d03ba2e640c181a50172262c5db4013800a0eb40164005808e01640e9861f115a194c2ff8463075a0024009819f034a00145c1814d15f9001607580e5076a00ac04c8005033a0a0406880cf003e022401983570f46262420f811e800b00ac0728005024a0d5c02087a28027011c07580e500b2074c30f88ad08c60eb41da8c4b0336049414080d10016004c044867717120704019835701b101660228bb3008a3124584405580aa2dda022c047008a01640308c4908ce074c19e805b04be2dda030c059067a011c03f8aff180e2bf45f88d150c3e0e540164059801207740238ba903960184624805880c300245da4045808a00240238c3d161501160238c3d066a002419e81d308ce016c57d8b010cee22246c08648805b119c0e9833d0bee1a3c0388073005a2c0407a833f06d60c34254804480b703dc634806680b301fc6038209032223da025cc49009300045964047800219e457b4045867e0852017c40103c5000e0e98c648003000c6b780008007002434585e90bea2c2c0008bb518922f140e58c64800300240178b0b0d1617bc3118047177e18442f686010be2185c07180590092036c5e280fb08e2000c0168001008a048c04a840106aa21f45e6404581c6016405b8c1917220114213813d0122196a024c009005e02ec5854047992a02ec5e2402f864200bc34585e90bea17c42f085f3008e038c19e804b037a074c632807300e203d407b8003005a000402a8467033a101c1408395019e03bc33b8b07171a01245dd405595f631245bd404b95fe31245d2827718c900be0238321173206f434585e90bea17c42f080e3067a074c2338c6500e601c45808b89176203d407b80030002061c5bb819d005e0a0405e8bae808f35d40234049830e00ba023c68b0bd217d458480091792074c6328bc3007731245d9402f80b617b430083570e36030404b402986aa196a004c0070011009619980f100c9002601280091601009601280090d362eca012c009004a00a45d98009005d00d62158034805f2e640178bae8073020c06b80c280630e6407b867e80532ecc59687c717321e3c5c44025801200940148b2d00722ef45c78427006100e6211814d175e00d45bb4029804a00245968029176500c60a6803516f900a60c6831900ea231406a81b7001200a42118baf06ae1e8c23286590cae0fe430184791a522edc265806a805300243fa8baf17620d5c1cb84650846197c1814025801235945964009804a00240148b0901c62bf42158636804b00a421a800900622e3c6248427178600945d381ad02f22d5c2384025810231245e18b8f084e08141a08037058a0cec1b7836706be2bbc1a0868b01c603ec3578a070bd2196c5be8bbd0cc20d540128bcb19da03bc06e840113720dec1f385a1136d00c634d8008804b00ec265840b05de33940b140098052002457b8b0915fa10ac0128b050f46195c311835701ca00d464a83c315f62c1c0238b0c804b11941998055004a2bec01c8b070676328a012c33300aa2b0c5628d0d074e1fdc1ad8577195100261a08037058a10d405f8c49040a020401d836706de00c40048b371786015401380e717da00945de4009886a00c4040836f06ce) (q (ReplayFast.packedGroup 5 0x31245af8b6116ca069c5ed85e900b9000e57c8001800600040064003800a0006001801100022bda001c0030022012a001c0030022003c005800900022d1419e807a8023004c008800f000600243e38cf106aa021c5c48adf00d9004e0198011801600245e2800b001e000c3e38c771719003e007801300162e92007c00f00223594009800b160d004e0098015001e00446b28b00802b003c00880090135004e007801100122b840368b9880230124000800b0021003e0068005800a002c020400d800a2c12005c005001e003400580271609002e0078005000600245df84630676328c5bc800d01d60014007800d00162e8c07d8001002a2e2c00980e900c50056002800f001a002c5d18c611609002e001800515d22bac0048bbf0676002c545803d0bee0e6c1ce868700de1fa421084288027067c004800510962efa007c00d0026009c001833b01f61f1c04688c9033e00542318277006217dc2fd861f0cba1a4c0628395001e00fc00e8b92802b000c19d800917222ea4215806e8027000c006833b0012004c585846301f6328c57d833301da31e457e8009019a2c2a009c00d00fe00940068003001200ac5858aff15fa03ec01f400d800600240008b3908c60cec0268001001a2cec0048b3901f60cec0e9801f00e5003600083d9001a2c8c07d8013163600140008b3308160e9c5668acb00120bd40778d230ae206d415e8cfd057208bc189859d050e17645968c1507ad004e00180090002155459c400d8002000c0048b3907b211d40f2802100172a2c0e7801e800700340008003166e011c0008b3500122ce40058b2301422a2a005c001165a04c4002800116662b3456580171676002c58a800900022ce419e802f00232cd46248af6801700045668acb000a2ccc0de8d0d145207d41ad837517a634fc21b8af708260c2a001c00d000a004c0058003187a2c12001c005001600245df8b050006002c0028ba3001202845df400b802230f40048b0b001603c419a81bf00d21aec09881e5065215e400a802d042e0a0415e801903a6032c63280f700a9002e2fb8607026206fc0f28329187a0cd404683d10af203c4005802d050200e400a8217057a2bec00cc57903ea104442b835b080a189c1194015811a002c0788579037e0cd400a80190f56094c12684e310ae02cc085402d8af20ae40d08217183d004e5848005177a009c01d8bc301f602340048bc9001a04c4468884a801b004c0068001166e0014057400d80860004004802d008a2c8c0ee80470002002459c81d3000a2ccc59a80fb151623942fd81050d260e9c077808b001a2cea022c043000200b459684e515ed) (ReplayFast.packedGroup 3 0x10041f24013884e00a2008c1f506aa069c02f400f800200345b181b9030e001c56b8ad5001e0d64008874302aa10ec38b8a188023107c0008ad515ae00345b1800f06b22d9c005800716ca00245878b59006e19dc19b8b61005e196c12e8b4c801f00040048b0f16be003c20f871a801f00040068b630372061c003874302aa10ec132823108d2047450c400d801e108c006400f800200240d58b0e801b0004232800b001212cc587400b800200240718b0e801300040048b51187a2d8c01381bb196605345af8035169900260008075004e061c0588c61036e2d7c06a88ef1b0e014420f8153016e08ac07040058002))) (q (ReplayFast.packedGroup 2 0x40038b65000a00240138d7f16be028c5b08c4916b10026000800703ba2d4c5b281cd08ce2c3c03e81a3013a23fc0e18b50800b00040048b0f001600345b18007001e2d440028b58801700040048b0f001a2d8c0078b5100160cc4213800716ca2b5c56a80170af22d9c0088b4d00261b045b0857f0672) (q (ReplayFast.packedGroup 1 0x40038b63000a1a6c58740058002002c3e38b5f0012001c5b1800500462d4a005c0010012001c5b1800516a6006c5a840098002001c2118b62800f) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22209 : (runProg 6 (evenMask 217) (s22209,get4 s22209 0) p22209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h34 h36 h38 h52 h56 h71 h74 h80 h85 h94 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u100 := (R u36 Z1818 36)
  have u35 := (R u52 (R u36 (R u34 Z1821 34) 36) 52)
  have u40 := (R u52 (R u36 (R u34 Z1830 34) 36) 52)
  have u44 := (R u52 (R u36 (R u34 Z1832 34) 36) 52)
  have u4 := (R u52 (R u36 (R u34 Z1834 34) 36) 52)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s22209 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4452,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1236,Z5341,Z1236,Z1236⟩,(R u16 Z2445 16),Z3415⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4662,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1447,(R Z5734 u56 56),Z1447,Z1447⟩,Z2781,Z3763⟩,⟨⟨Z766,(R Z4801 u8 8),Z766,Z766⟩,⟨(R u36 (R u34 Z1726 34) 36),(R (R (R (R Z6848 u4 4) u35 35) u40 40) u104 104),(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,(R u57 Z2956 57),(R Z4046 u8 8)⟩,⟨⟨Z1018,Z5095,Z1018,Z1018⟩,⟨(R u108 Z2261 108),Z7396,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3232,Z4250⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4520,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5409,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u34 Z2547 34),Z3521⟩,⟨⟨(R u27 Z531 27),(R Z4694 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u94 Z1537 94),Z5814,(R u94 Z1537 94),(R u94 Z1537 94)⟩,Z2806,Z3858⟩,⟨⟨(R u16 Z796 16),(R Z4852 u8 8),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u101 Z1896 101),Z6958,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4106 u56 56)⟩,⟨⟨(R u21 Z1096 21),(R Z5161 u56 56),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 Z2304 101),(R Z7659 u35 35),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3265,Z4292⟩⟩,⟨⟨⟨Z175,Z4552,Z175,Z175⟩,⟨(R u91 Z1382 91),(R Z5477 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2639,Z3593⟩,⟨⟨Z621,Z4726,Z621,Z621⟩,⟨(R u27 Z1554 27),(R Z5871 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2856,Z3883⟩,⟨⟨Z911,(R Z4886 u8 8),Z911,Z911⟩,⟨(R u101 Z1996 101),Z7026,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z3136 121),Z4164⟩,⟨⟨(R u94 Z1138 94),(R Z5187 u56 56),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R Z2354 u38 38),(R (R Z7807 u40 40) u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3299,Z4336⟩⟩,⟨⟨⟨Z287,Z4620,Z287,Z287⟩,⟨(R u27 Z1399 27),Z5508,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2700,Z3665⟩,⟨⟨Z680,(R Z4766 u8 8),Z680,Z680⟩,⟨(R u91 Z1597 91),(R (R Z6462 u40 40) u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2934 121),(R Z4006 u8 8)⟩,⟨⟨(R u27 Z941 27),Z5067,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z2193 u44 44),(R (R (R Z7147 u40 40) u71 71) u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3192,Z4204⟩,⟨⟨(R Z1199 u71 71),Z5300,(R Z1199 u71 71),(R Z1199 u71 71)⟩,Z2401,Z3326,Z4388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4460,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1240,Z5372,Z1240,Z1240⟩,(R u108 Z2467 108),Z3445⟩,⟨⟨(R u65 Z450 65),Z4670,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1477 94),(R Z5747 u56 56),(R u94 Z1477 94),(R u94 Z1477 94)⟩,Z2793,Z3813⟩,⟨⟨(R (R Z774 u71 71) u80 80),(R Z4806 u8 8),(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R Z1814 u100 100),(R (R (R Z6860 u4 4) u40 40) u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 Z2976 121),Z4062⟩,⟨⟨Z1029,Z5106,Z1029,Z1029⟩,⟨(R u108 (R Z2270 u100 100) 108),(R (R (R Z7531 u35 35) u40 40) u104 104),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,Z3239,Z4262⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4528,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5415,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u34 Z2558 34),Z3546⟩,⟨⟨(R u91 Z548 91),Z4702,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u94 Z1541 94),(R Z5848 u56 56),(R u94 Z1541 94),(R u94 Z1541 94)⟩,Z2832,Z3862⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4857 u8 8),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 Z1901 101),Z6979,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z3052,Z4114⟩,⟨⟨(R u21 Z1102 21),Z5165,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z2313 101),(R (R Z7665 u40 40) u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3271,(R Z4300 u56 56)⟩⟩,⟨⟨⟨Z188,Z4596,Z188,Z188⟩,⟨(R u91 Z1387 91),Z5485,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R Z2645 u116 116),Z3615⟩,⟨⟨Z647,(R Z4751 u8 8),Z647,Z647⟩,⟨(R u27 Z1565 27),Z6040,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2889,(R Z3982 u8 8)⟩,⟨⟨Z923,(R Z4891 u8 8),Z923,Z923⟩,⟨(R u121 Z2096 121),Z7035,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z3144 121),Z4172⟩,⟨⟨Z1148,Z5193,Z1148,Z1148⟩,⟨Z2371,(R (R Z7815 u40 40) u104 104),Z2371,Z2371⟩,Z3304,Z4348⟩⟩,⟨⟨⟨Z297,Z4630,Z297,Z297⟩,⟨(R u27 Z1404 27),Z5569,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u37 (R u21 Z2719 21) 37),Z3718⟩,⟨⟨(R u10 Z689 10),(R Z4777 u8 8),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R Z1628 u30 30),(R (R Z6605 u40 40) u104 104),(R Z1628 u30 30),(R Z1628 u30 30)⟩,(R u121 Z2940 121),(R Z4022 u8 8)⟩,⟨⟨(R u91 Z970 91),Z5074,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u108 Z2200 108),(R (R Z7312 u40 40) u104 104),(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3196,Z4218⟩,⟨⟨Z1203,(R Z5308 u56 56),Z1203,Z1203⟩,Z2408,Z3372,Z4410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4470,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1244,(R Z5399 u56 56),Z1244,Z1244⟩,(R Z2511 u33 33),Z3472⟩,⟨⟨(R u10 Z475 10),(R Z4678 u56 56),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u94 Z1529 94),Z5751,(R u94 Z1529 94),(R u94 Z1529 94)⟩,Z2797,Z3823⟩,⟨⟨(R u16 Z780 16),(R Z4811 u8 8),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z6920,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,(R u121 Z2980 121),Z4080⟩,⟨⟨(R Z1038 u116 116),Z5112,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u108 (R Z2274 u100 100) 108),(R (R Z7544 u40 40) u104 104),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,Z3251,Z4272⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4536,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u94 Z1351 94),Z5428,(R u94 Z1351 94),(R u94 Z1351 94)⟩,(R (R Z2588 u98 98) u116 116),Z3566⟩,⟨⟨(R u91 Z557 91),(R Z4710 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u94 Z1545 94),Z5852,(R u94 Z1545 94),(R u94 Z1545 94)⟩,Z2839,Z3873⟩,⟨⟨Z883,(R Z4874 u8 8),Z883,Z883⟩,⟨(R u101 Z1939 101),(R Z7008 u35 35),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u108 Z3097 108),Z4126⟩,⟨⟨Z1111,Z5175,Z1111,Z1111⟩,⟨(R u101 Z2322 101),(R (R (R Z7771 u35 35) u40 40) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3280,Z4308⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4604,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u91 Z1391 91),Z5492,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u52 Z2651 52),Z3632⟩,⟨⟨Z669,(R Z4756 u8 8),Z669,Z669⟩,⟨(R u91 Z1580 91),Z6080,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R Z2910 u104 104) u116 116),(R Z3990 u8 8)⟩,⟨⟨Z929,(R (R Z4900 u8 8) u56 56),Z929,Z929⟩,⟨(R u121 Z2109 121),(R (R (R Z7087 u40 40) u71 71) u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R Z3180 u30 30),Z4180⟩,⟨⟨(R u21 Z1162 21),Z5215,(R u21 Z1162 21),(R u21 Z1162 21)⟩,Z2378,Z3308,(R Z4356 u56 56)⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z4642,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1424 91),Z5574,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u101 Z2738 101),Z3742⟩,⟨⟨(R u94 Z717 94),(R Z4782 u8 8),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 Z1643 94),(R (R Z6622 u40 40) u104 104),(R u94 Z1643 94),(R u94 Z1643 94)⟩,Z2946,(R Z4030 u8 8)⟩,⟨⟨(R u91 Z980 91),Z5082,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2207,Z7338,Z2207,Z2207⟩,(R u94 Z3200 94),Z4232⟩,⟨⟨(R (R Z1225 u8 8) u56 56),Z5321,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2429,Z3378,Z4428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4492,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1249,Z5403,Z1249,Z1249⟩,(R u121 Z2529 121),Z3496⟩,⟨⟨(R u10 (R Z485 u2 2) 10),Z4686,(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨(R u94 Z1533 94),Z5805,(R u94 Z1533 94),(R u94 Z1533 94)⟩,Z2802,Z3833⟩,⟨⟨(R u16 Z787 16),(R Z4823 u8 8),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u101 Z1892 101),Z6947,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 (R u27 Z3003 27) 57),Z4094⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5135,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z2285 37),(R (R (R Z7652 u35 35) u40 40) u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3260,Z4284⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4544,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1378 91),Z5461,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R Z2592 u98 98),Z3575⟩,⟨⟨(R u108 Z600 108),(R Z4718 u56 56),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u94 Z1550 94),(R Z5863 u56 56),(R u94 Z1550 94),(R u94 Z1550 94)⟩,Z2850,Z3879⟩,⟨⟨Z901,(R Z4882 u8 8),Z901,Z901⟩,⟨(R u37 Z1972 37),(R (R Z7014 u40 40) u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z3110 57),Z4146⟩,⟨⟨Z1134,Z5181,Z1134,Z1134⟩,⟨Z2342,(R Z7786 u35 35),Z2342,Z2342⟩,Z3295,Z4316⟩⟩,⟨⟨⟨Z247,Z4612,Z247,Z247⟩,⟨(R u27 Z1395 27),(R Z5504 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u52 (R u36 Z2661 36) 52),Z3639⟩,⟨⟨(R u16 Z673 16),(R Z4762 u8 8),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u91 Z1590 91),(R (R Z6262 u40 40) u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2930 121),(R Z3998 u8 8)⟩,⟨⟨Z933,(R Z4917 u56 56),Z933,Z933⟩,⟨(R u108 Z2144 108),(R (R (R (R Z7137 u35 35) u40 40) u71 71) u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R Z3184 u30 30),Z4190⟩,⟨⟨(R (R Z1195 u71 71) u85 85),Z5228,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,Z2382,Z3313,Z4368⟩⟩,⟨⟨⟨(R (R (R Z401 u71 71) u80 80) u104 104),Z4654,(R (R (R Z401 u71 71) u80 80) u104 104),(R (R (R Z401 u71 71) u80 80) u104 104)⟩,⟨(R u91 Z1428 91),(R Z5676 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R (R Z2774 u38 38) u56 56),Z3752⟩,⟨⟨(R u16 Z728 16),(R Z4787 u8 8),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R Z1657 u80 80),(R (R (R (R Z6740 u4 4) u40 40) u71 71) u104 104),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u57 Z2950 57),(R Z4038 u8 8)⟩,⟨⟨(R u52 Z1002 52),Z5086,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u108 Z2253 108),(R (R Z7371 u40 40) u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u94 Z3204 94),Z4242⟩,⟨⟨Z1232,Z5334,Z1232,Z1232⟩,Z2433,Z3386,Z4444⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4454 u56 56),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1237,(R Z5359 u56 56),Z1237,Z1237⟩,(R u16 Z2451 16),Z3417⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4664,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u21 Z1467 21),Z5735,(R u21 Z1467 21),(R u21 Z1467 21)⟩,Z2790,Z3773⟩,⟨⟨(R (R Z771 u71 71) u80 80),(R Z4802 u8 8),(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R Z6850 u4 4) u35 35),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,(R u121 Z2973 121),(R Z4048 u8 8)⟩,⟨⟨Z1021,(R Z5098 u56 56),Z1021,Z1021⟩,⟨(R u108 Z2262 108),(R (R Z7504 u40 40) u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3233,Z4254⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4522,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5412 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u52 (R u34 Z2553 34) 52),Z3524⟩,⟨⟨(R u91 Z541 91),(R Z4696 u56 56),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u94 Z1538 94),Z5829,(R u94 Z1538 94),(R u94 Z1538 94)⟩,Z2824,Z3859⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4853 u8 8),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u101 Z1897 101),(R (R Z6974 u40 40) u104 104),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 (R u91 Z3038 91) 121),(R Z4108 u56 56)⟩,⟨⟨(R u21 Z1098 21),Z5162,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z2307 101),(R (R Z7661 u40 40) u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3267,Z4294⟩⟩,⟨⟨⟨Z178,Z4590,Z178,Z178⟩,⟨(R u91 Z1383 91),Z5478,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2641 u116 116),Z3596⟩,⟨⟨(R Z639 u5 5),Z4728,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1558 27),(R (R (R Z5998 u4 4) u40 40) u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2857,(R Z3974 u8 8)⟩,⟨⟨Z913,(R Z4887 u8 8),Z913,Z913⟩,⟨(R u101 Z1998 101),Z7028,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z3137 121),Z4166⟩,⟨⟨(R u94 Z1139 94),(R Z5188 u56 56),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R Z2355 u38 38),(R (R Z7809 u40 40) u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3300,Z4340⟩⟩,⟨⟨⟨Z294,Z4622,Z294,Z294⟩,⟨(R u27 Z1400 27),(R Z5528 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u37 Z2703 37),Z3666⟩,⟨⟨(R u16 (R u10 Z682 10) 16),(R Z4767 u8 8),(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,⟨(R u91 Z1598 91),Z6491,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2936 121),(R Z4008 u8 8)⟩,⟨⟨(R u27 Z945 27),(R Z5069 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z2194 u35 35) u44 44),(R (R (R Z7149 u40 40) u71 71) u104 104),(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,(R u94 Z3193 94),Z4206⟩,⟨⟨(R (R Z1200 u71 71) u85 85),Z5301,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,Z2404,Z3333,Z4398⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4462,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1241,Z5383,Z1241,Z1241⟩,(R u108 Z2473 108),Z3446⟩,⟨⟨(R Z455 u74 74),Z4672,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u94 Z1483 94),(R Z5748 u56 56),(R u94 Z1483 94),(R u94 Z1483 94)⟩,Z2794,Z3816⟩,⟨⟨(R (R Z775 u71 71) u80 80),(R Z4807 u8 8),(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R Z1815 u100 100),(R (R (R Z6861 u4 4) u40 40) u104 104),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u121 Z2977 121),Z4070⟩,⟨⟨Z1032,Z5108,Z1032,Z1032⟩,⟨(R u108 (R Z2271 u100 100) 108),(R (R Z7540 u40 40) u104 104),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,Z3241,Z4264⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4530,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1307,Z5417,Z1307,Z1307⟩,(R u34 Z2560 34),Z3550⟩,⟨⟨(R u91 Z550 91),Z4704,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u94 Z1542 94),(R Z5849 u56 56),(R u94 Z1542 94),(R u94 Z1542 94)⟩,Z2834,Z3864⟩,⟨⟨(R u65 Z859 65),(R Z4858 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1902 101),Z6981,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u52 Z3070 52),Z4116⟩,⟨⟨(R u21 Z1105 21),(R Z5168 u56 56),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z2316 101),(R (R Z7666 u40 40) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3274,Z4302⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4598,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u91 Z1388 91),Z5487,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2646,Z3616⟩,⟨⟨Z665,(R Z4752 u8 8),Z665,Z665⟩,⟨(R u27 Z1566 27),(R (R Z6070 u40 40) u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2894,(R Z3984 u8 8)⟩,⟨⟨Z924,(R Z4893 u8 8),Z924,Z924⟩,⟨(R u121 Z2100 121),(R Z7056 u71 71),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3155,(R Z4174 u56 56)⟩,⟨⟨(R u21 Z1151 21),Z5194,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2374,(R (R Z7816 u40 40) u104 104),Z2374,Z2374⟩,Z3305,Z4350⟩⟩,⟨⟨⟨Z298,(R Z4634 u56 56),Z298,Z298⟩,⟨(R u91 Z1421 91),Z5570,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u101 Z2729 101),Z3719⟩,⟨⟨(R u94 Z705 94),(R Z4778 u8 8),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1634 94),(R (R Z6607 u40 40) u104 104),(R u94 Z1634 94),(R u94 Z1634 94)⟩,(R u121 Z2942 121),(R Z4024 u8 8)⟩,⟨⟨(R u91 Z971 91),Z5076,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 Z2201 108),Z7314,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u94 Z3197 94),Z4220⟩,⟨⟨Z1206,Z5313,Z1206,Z1206⟩,Z2414,Z3373,Z4412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4480,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1245,Z5400,Z1245,Z1245⟩,(R u121 Z2516 121),Z3489⟩,⟨⟨(R u10 Z478 10),(R Z4680 u56 56),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u94 Z1530 94),Z5752,(R u94 Z1530 94),(R u94 Z1530 94)⟩,Z2798,Z3824⟩,⟨⟨(R u16 Z781 16),(R Z4812 u8 8),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u101 Z1889 101),(R Z6923 u35 35),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2981 121),Z4086⟩,⟨⟨(R Z1040 u116 116),Z5113,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R (R Z7545 u40 40) u104 104),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,Z3252,Z4278⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4538 u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1357 u74 74),(R Z5450 u56 56),(R Z1357 u74 74),(R Z1357 u74 74)⟩,(R Z2589 u116 116),Z3570⟩,⟨⟨(R u91 Z558 91),(R Z4712 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u94 Z1546 94),(R Z5853 u56 56),(R u94 Z1546 94),(R u94 Z1546 94)⟩,Z2840,Z3874⟩,⟨⟨Z894,(R Z4875 u8 8),Z894,Z894⟩,⟨(R u101 Z1940 101),(R (R Z7010 u40 40) u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R Z3100 u116 116),Z4130⟩,⟨⟨Z1114,Z5177,Z1114,Z1114⟩,⟨Z2325,(R (R (R Z7773 u35 35) u40 40) u104 104),Z2325,Z2325⟩,Z3283,Z4310⟩⟩,⟨⟨⟨(R Z193 u100 100),(R Z4606 u56 56),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u91 Z1392 91),Z5493,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u52 (R u36 Z2655 36) 52),Z3633⟩,⟨⟨Z670,(R Z4757 u8 8),Z670,Z670⟩,⟨(R u91 Z1584 91),Z6084,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R Z2911 u104 104) u116 116),(R Z3992 u8 8)⟩,⟨⟨Z930,(R Z4901 u8 8),Z930,Z930⟩,⟨Z2112,(R (R (R Z7110 u40 40) u71 71) u104 104),Z2112,Z2112⟩,(R Z3181 u30 30),Z4182⟩,⟨⟨(R u21 Z1164 21),(R Z5218 u56 56),(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2379,Z3310,Z4358⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z4646,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1425 91),Z5578,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u101 Z2740 101),Z3743⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R Z4783 u8 8),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u94 Z1645 94),Z6656,(R u94 Z1645 94),(R u94 Z1645 94)⟩,(R u57 Z2947 57),(R Z4032 u8 8)⟩,⟨⟨(R u91 Z982 91),Z5083,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2222,Z7341,Z2222,Z2222⟩,Z3201,Z4236⟩,⟨⟨(R (R Z1227 u8 8) u56 56),(R Z5323 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2430,Z3380,Z4436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4502,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1251,(R Z5404 u56 56),Z1251,Z1251⟩,(R u121 Z2532 121),Z3512⟩,⟨⟨Z512,Z4688,Z512,Z512⟩,⟨(R u94 Z1534 94),(R Z5807 u56 56),(R u94 Z1534 94),(R u94 Z1534 94)⟩,Z2803,Z3835⟩,⟨⟨(R u16 Z789 16),(R Z4842 u8 8),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u101 Z1893 101),(R (R Z6951 u40 40) u104 104),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u57 (R u27 Z3012 27) 57),Z4098⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5136,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z2287 37),(R Z7654 u35 35),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3262,Z4286⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4546,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1379 91),Z5462,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R (R Z2593 u98 98) u116 116),Z3578⟩,⟨⟨(R u108 Z611 108),(R Z4720 u56 56),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u94 Z1551 94),(R Z5864 u56 56),(R u94 Z1551 94),(R u94 Z1551 94)⟩,Z2853,Z3880⟩,⟨⟨(R Z906 u2 2),(R Z4883 u8 8),(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R u37 Z1973 37),(R (R Z7015 u40 40) u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z3112 57),Z4148⟩,⟨⟨(R u94 Z1135 94),Z5182,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2345,(R (R Z7803 u40 40) u104 104),Z2345,Z2345⟩,Z3296,Z4320⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z4614,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1396 27),(R Z5505 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u52 Z2662 52),Z3641⟩,⟨⟨(R u16 Z675 16),(R Z4763 u8 8),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u91 Z1591 91),Z6270,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2931 121),(R Z4000 u8 8)⟩,⟨⟨Z934,(R Z5038 u56 56),Z934,Z934⟩,⟨(R u108 Z2155 108),(R (R Z7139 u35 35) u71 71),(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3186,Z4192⟩,⟨⟨(R Z1196 u85 85),Z5251,(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2388,Z3314,Z4372⟩⟩,⟨⟨⟨(R (R Z402 u71 71) u104 104),Z4656,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u91 Z1429 91),(R Z5698 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R (R Z2776 u38 38) u56 56),Z3754⟩,⟨⟨(R u16 Z733 16),(R Z4793 u8 8),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R Z6771 u4 4) u40 40) u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u57 Z2951 57),(R Z4040 u8 8)⟩,⟨⟨(R u52 Z1004 52),Z5087,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u108 Z2255 108),(R (R Z7372 u40 40) u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3205,Z4244⟩,⟨⟨Z1233,Z5335,Z1233,Z1233⟩,Z2434,Z3388,Z4446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4456 u56 56),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1238,Z5366,Z1238,Z1238⟩,(R u108 Z2462 108),Z3441⟩,⟨⟨(R u65 Z443 65),Z4666,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1470 u30 30),Z5736,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2791,Z3810⟩,⟨⟨(R (R Z772 u71 71) u80 80),(R Z4804 u8 8),(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R Z1812 u100 100),(R (R (R Z6857 u4 4) u40 40) u104 104),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u121 Z2974 121),Z4054⟩,⟨⟨Z1026,Z5099,Z1026,Z1026⟩,⟨(R u108 Z2265 108),Z7506,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3234,Z4256⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4524,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5413 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u52 Z2554 52),Z3525⟩,⟨⟨(R u91 Z544 91),Z4698,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u94 Z1539 94),Z5841,(R u94 Z1539 94),(R u94 Z1539 94)⟩,(R Z2829 u56 56),Z3860⟩,⟨⟨Z830,(R (R Z4855 u8 8) u56 56),Z830,Z830⟩,⟨(R u101 Z1898 101),Z6976,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 (R u91 Z3040 91) 121),Z4110⟩,⟨⟨(R u21 Z1099 21),Z5163,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z2310 101),(R (R Z7662 u40 40) u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3268,Z4296⟩⟩,⟨⟨⟨Z181,Z4592,Z181,Z181⟩,⟨(R u91 Z1384 91),Z5479,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2642 u116 116),Z3613⟩,⟨⟨(R Z640 u5 5),Z4730,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1559 27),(R (R (R Z6000 u4 4) u40 40) u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2858,(R Z3978 u8 8)⟩,⟨⟨Z918,(R Z4888 u8 8),Z918,Z918⟩,⟨(R u57 Z2067 57),Z7029,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z3138 121),Z4168⟩,⟨⟨Z1140,Z5190,Z1140,Z1140⟩,⟨Z2367,(R (R Z7810 u40 40) u104 104),Z2367,Z2367⟩,Z3301,Z4342⟩⟩,⟨⟨⟨Z295,Z4626,Z295,Z295⟩,⟨(R u27 Z1401 27),Z5529,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u37 (R u21 Z2710 21) 37),Z3670⟩,⟨⟨(R u16 (R u10 Z684 10) 16),(R Z4770 u8 8),(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨Z1606,(R (R (R Z6570 u35 35) u40 40) u104 104),Z1606,Z1606⟩,(R u121 Z2938 121),(R Z4016 u8 8)⟩,⟨⟨(R u27 Z954 27),Z5072,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z2195 u35 35) u44 44),(R (R (R Z7150 u40 40) u71 71) u104 104),(R (R Z2195 u35 35) u44 44),(R (R Z2195 u35 35) u44 44)⟩,(R u94 Z3194 94),Z4210⟩,⟨⟨Z1201,Z5302,Z1201,Z1201⟩,Z2406,Z3339,Z4400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4466,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1242,(R Z5386 u56 56),Z1242,Z1242⟩,(R (R Z2485 u80 80) u104 104),Z3449⟩,⟨⟨(R u10 Z471 10),Z4674,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1499 u85 85),(R Z5749 u56 56),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2795,Z3817⟩,⟨⟨(R Z776 u71 71),(R (R Z4809 u8 8) u56 56),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1817,(R (R (R Z6862 u4 4) u40 40) u104 104),Z1817,Z1817⟩,(R u121 Z2978 121),Z4072⟩,⟨⟨Z1036,Z5110,Z1036,Z1036⟩,⟨(R u108 Z2272 108),(R (R Z7541 u40 40) u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3245,Z4266⟩⟩,⟨⟨⟨Z88,Z4532,Z88,Z88⟩,⟨(R Z1329 u30 30),Z5426,(R Z1329 u30 30),(R Z1329 u30 30)⟩,Z2574,Z3563⟩,⟨⟨(R u91 Z554 91),Z4706,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u94 Z1543 94),Z5850,(R u94 Z1543 94),(R u94 Z1543 94)⟩,Z2837,Z3866⟩,⟨⟨(R u65 Z866 65),(R Z4869 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1903 101),(R (R (R Z7001 u35 35) u40 40) u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R Z3075 u44 44),Z4118⟩,⟨⟨Z1107,Z5171,Z1107,Z1107⟩,⟨(R u101 Z2317 101),Z7675,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3276,Z4304⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4600,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u91 Z1389 91),(R Z5490 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u52 Z2649 52),Z3619⟩,⟨⟨Z666,(R Z4753 u8 8),Z666,Z666⟩,⟨(R u27 Z1571 27),(R (R Z6072 u40 40) u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2900,(R Z3986 u8 8)⟩,⟨⟨Z925,(R (R Z4898 u8 8) u56 56),Z925,Z925⟩,⟨(R u121 Z2102 121),(R (R (R Z7060 u40 40) u71 71) u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3158,(R Z4176 u56 56)⟩,⟨⟨(R u21 Z1152 21),(R Z5204 u56 56),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2376,(R (R Z7817 u40 40) u104 104),Z2376,Z2376⟩,Z3306,Z4352⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z4638,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1422 91),Z5571,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u101 Z2732 101),Z3722⟩,⟨⟨Z706,(R (R Z4780 u8 8) u56 56),Z706,Z706⟩,⟨(R u94 Z1636 94),(R (R Z6610 u40 40) u104 104),(R u94 Z1636 94),(R u94 Z1636 94)⟩,(R u121 Z2943 121),(R Z4026 u8 8)⟩,⟨⟨(R u91 Z977 91),Z5079,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 Z2203 108),(R (R Z7335 u40 40) u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3198,Z4226⟩,⟨⟨Z1212,Z5315,Z1212,Z1212⟩,Z2418,Z3375,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4486,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1246,Z5401,Z1246,Z1246⟩,(R u121 Z2519 121),Z3491⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z4682,(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨(R u94 Z1531 94),Z5796,(R u94 Z1531 94),(R u94 Z1531 94)⟩,Z2800,Z3825⟩,⟨⟨(R u16 Z783 16),(R Z4819 u8 8),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u101 Z1890 101),(R (R Z6924 u40 40) u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2982 121),Z4088⟩,⟨⟨(R Z1041 u116 116),Z5114,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z2276,Z7554,Z2276,Z2276⟩,Z3257,Z4280⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4540 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z1365 27),Z5451,(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R (R Z2590 u98 98) u116 116),Z3572⟩,⟨⟨Z560,(R Z4714 u56 56),Z560,Z560⟩,⟨(R u94 Z1547 94),Z5854,(R u94 Z1547 94),(R u94 Z1547 94)⟩,Z2841,Z3875⟩,⟨⟨Z896,(R Z4876 u8 8),Z896,Z896⟩,⟨(R u101 Z1941 101),(R (R Z7011 u40 40) u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z3105,Z4132⟩,⟨⟨(R u94 Z1132 94),(R Z5179 u56 56),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2329,(R (R (R Z7774 u35 35) u40 40) u104 104),Z2329,Z2329⟩,Z3292,Z4312⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4608 u56 56),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1393 91),Z5496,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u52 Z2656 52),Z3635⟩,⟨⟨Z671,(R Z4759 u8 8),Z671,Z671⟩,⟨(R u91 Z1585 91),(R (R (R Z6138 u40 40) u71 71) u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u57 Z2915 57),(R Z3994 u8 8)⟩,⟨⟨Z931,(R Z4902 u8 8),Z931,Z931⟩,⟨Z2117,(R Z7113 u71 71),Z2117,Z2117⟩,(R Z3182 u30 30),Z4184⟩,⟨⟨Z1181,Z5219,Z1181,Z1181⟩,Z2380,Z3311,Z4360⟩⟩,⟨⟨⟨Z391,Z4650,Z391,Z391⟩,⟨(R u91 Z1426 91),(R Z5582 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2753,Z3746⟩,⟨⟨Z724,(R Z4784 u8 8),Z724,Z724⟩,⟨(R u94 Z1647 94),Z6688,(R u94 Z1647 94),(R u94 Z1647 94)⟩,(R u57 Z2948 57),(R (R Z4034 u8 8) u56 56)⟩,⟨⟨Z985,(R Z5084 u56 56),Z985,Z985⟩,⟨(R u108 Z2250 108),Z7342,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u94 Z3202 94),(R Z4238 u56 56)⟩,⟨⟨Z1230,Z5325,Z1230,Z1230⟩,Z2431,Z3382,Z4438⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4504,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1253,Z5405,Z1253,Z1253⟩,Z2537,Z3517⟩,⟨⟨(R u27 Z518 27),Z4690,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u94 Z1535 94),(R Z5811 u56 56),(R u94 Z1535 94),(R u94 Z1535 94)⟩,Z2804,Z3841⟩,⟨⟨(R u16 Z790 16),(R Z4846 u8 8),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u101 Z1894 101),Z6953,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 (R u27 Z3014 27) 57),Z4100⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z5142,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z2290 37),(R Z7655 u35 35),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3263,Z4288⟩⟩,⟨⟨⟨Z172,Z4548,Z172,Z172⟩,⟨(R u91 Z1380 91),Z5463,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2594,Z3579⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4722,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u94 Z1552 94),(R Z5869 u56 56),(R u94 Z1552 94),(R u94 Z1552 94)⟩,Z2854,Z3881⟩,⟨⟨(R Z908 u2 2),(R Z4884 u8 8),(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R u37 Z1974 37),Z7022,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z3118 57),Z4156⟩,⟨⟨(R u94 Z1136 94),(R Z5183 u56 56),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2348,(R (R Z7805 u40 40) u104 104),Z2348,Z2348⟩,Z3297,Z4326⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),Z4616,(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1397 27),Z5506,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u52 (R u36 Z2663 36) 52),Z3661⟩,⟨⟨(R u10 Z676 10),(R (R Z4764 u8 8) u56 56),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1592 91),Z6276,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2932 121),(R Z4002 u8 8)⟩,⟨⟨Z935,Z5065,Z935,Z935⟩,⟨(R (R Z2168 u74 74) u98 98),(R (R Z7144 u35 35) u71 71),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,Z3187,Z4196⟩,⟨⟨(R (R Z1197 u71 71) u85 85),(R Z5294 u56 56),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,Z2389,Z3315,Z4378⟩⟩,⟨⟨⟨(R (R (R Z403 u71 71) u80 80) u104 104),(R Z4658 u56 56),(R (R (R Z403 u71 71) u80 80) u104 104),(R (R (R Z403 u71 71) u80 80) u104 104)⟩,⟨(R u91 Z1430 91),(R Z5702 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R (R Z2777 u38 38) u56 56),Z3756⟩,⟨⟨Z739,(R (R Z4795 u8 8) u56 56),Z739,Z739⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z6798 u4 4) u40 40) u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u57 Z2952 57),(R Z4042 u8 8)⟩,⟨⟨(R Z1010 u4 4),Z5088,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u108 Z2256 108),(R (R Z7374 u40 40) u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3211,Z4246⟩,⟨⟨Z1234,Z5338,Z1234,Z1234⟩,Z2438,Z3390,Z4448⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4458,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1239,Z5370,Z1239,Z1239⟩,Z2464,Z3443⟩,⟨⟨(R u65 Z447 65),Z4668,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1476 94),Z5737,(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2792,Z3811⟩,⟨⟨(R Z773 u80 80),(R Z4805 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1813 u100 100),(R (R (R Z6858 u4 4) u40 40) u104 104),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u121 Z2975 121),Z4058⟩,⟨⟨Z1027,Z5100,Z1027,Z1027⟩,⟨(R u108 Z2268 108),Z7509,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3237,Z4258⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4526,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5414 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u52 (R u34 Z2557 34) 52),Z3545⟩,⟨⟨(R u91 Z546 91),Z4700,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u94 Z1540 94),(R Z5847 u56 56),(R u94 Z1540 94),(R u94 Z1540 94)⟩,(R Z2830 u56 56),Z3861⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4856 u8 8),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 Z1899 101),Z6977,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 (R u91 Z3041 91) 121),Z4112⟩,⟨⟨(R u21 Z1101 21),Z5164,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z2311 101),(R (R Z7664 u40 40) u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3270,(R Z4298 u56 56)⟩⟩,⟨⟨⟨Z184,Z4594,Z184,Z184⟩,⟨(R u91 Z1385 91),Z5481,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R Z2644 u116 116),Z3614⟩,⟨⟨(R Z643 u5 5),Z4732,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1560 27),Z6038,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2887,(R Z3980 u8 8)⟩,⟨⟨Z922,(R (R Z4890 u8 8) u56 56),Z922,Z922⟩,⟨(R u121 Z2093 121),Z7030,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3143 121),Z4170⟩,⟨⟨(R u94 Z1141 94),Z5191,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2368,(R (R Z7811 u40 40) u104 104),Z2368,Z2368⟩,Z3303,Z4346⟩⟩,⟨⟨⟨Z296,Z4628,Z296,Z296⟩,⟨(R u27 Z1403 27),(R Z5555 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u37 (R u21 Z2716 21) 37),Z3716⟩,⟨⟨(R u16 Z686 16),(R Z4776 u8 8),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u16 Z1626 16),(R (R (R Z6572 u35 35) u40 40) u104 104),(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R u121 Z2939 121),(R Z4020 u8 8)⟩,⟨⟨(R u91 Z967 91),Z5073,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 Z2198 108),(R (R (R Z7151 u40 40) u71 71) u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3195,Z4212⟩,⟨⟨Z1202,(R Z5307 u56 56),Z1202,Z1202⟩,Z2407,Z3341,(R Z4406 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4468,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1243,Z5388,Z1243,Z1243⟩,(R u57 Z2490 57),Z3470⟩,⟨⟨(R u10 Z472 10),Z4676,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u94 Z1527 94),Z5750,(R u94 Z1527 94),(R u94 Z1527 94)⟩,Z2796,Z3820⟩,⟨⟨(R u16 Z778 16),(R Z4810 u8 8),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u37 Z1885 37),(R (R (R Z6893 u40 40) u71 71) u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2979 121),Z4078⟩,⟨⟨(R Z1037 u116 116),(R Z5111 u56 56),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u108 (R Z2273 u100 100) 108),(R (R Z7543 u40 40) u104 104),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,Z3246,Z4270⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4534,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u94 Z1344 94),(R Z5427 u56 56),(R u94 Z1344 94),(R u94 Z1344 94)⟩,Z2585,Z3564⟩,⟨⟨(R u91 Z555 91),Z4708,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u94 Z1544 94),Z5851,(R u94 Z1544 94),(R u94 Z1544 94)⟩,Z2838,Z3868⟩,⟨⟨(R Z878 u85 85),(R Z4873 u8 8),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1904 101),(R Z7003 u35 35),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u108 Z3090 108),Z4120⟩,⟨⟨Z1108,Z5172,Z1108,Z1108⟩,⟨(R u101 Z2320 101),(R (R (R Z7770 u35 35) u40 40) u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3277,Z4306⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4602,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u91 Z1390 91),Z5491,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u52 (R u36 Z2650 36) 52),Z3620⟩,⟨⟨Z668,(R Z4754 u8 8),Z668,Z668⟩,⟨(R u27 Z1572 27),Z6078,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R (R Z2908 u104 104) u116 116),(R Z3988 u8 8)⟩,⟨⟨Z927,(R (R Z4899 u8 8) u56 56),Z927,Z927⟩,⟨(R u121 Z2106 121),(R Z7066 u71 71),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3172,Z4178⟩,⟨⟨Z1158,Z5214,Z1158,Z1158⟩,Z2377,Z3307,(R Z4354 u56 56)⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z4640,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1423 91),Z5572,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u101 Z2734 101),Z3724⟩,⟨⟨(R u94 Z707 94),(R Z4781 u8 8),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1641,(R (R Z6618 u40 40) u104 104),Z1641,Z1641⟩,(R u121 Z2945 121),(R Z4028 u8 8)⟩,⟨⟨(R u91 Z979 91),Z5081,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u108 Z2205 108),Z7337,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u94 Z3199 94),Z4230⟩,⟨⟨(R (R Z1224 u8 8) u56 56),Z5318,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2427,Z3376,Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4490,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1247,Z5402,Z1247,Z1247⟩,(R u121 Z2525 121),Z3495⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z4684,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨(R u94 Z1532 94),Z5797,(R u94 Z1532 94),(R u94 Z1532 94)⟩,Z2801,Z3830⟩,⟨⟨(R u16 Z784 16),(R (R Z4822 u8 8) u56 56),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u101 Z1891 101),Z6926,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2998,Z4090⟩,⟨⟨(R u21 Z1044 21),(R Z5134 u56 56),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z2278 37),Z7565,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3259,Z4282⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4542,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z1377 27),Z5453,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R (R Z2591 u98 98) u116 116),Z3574⟩,⟨⟨Z565,(R Z4716 u56 56),Z565,Z565⟩,⟨(R u94 Z1548 94),(R Z5857 u56 56),(R u94 Z1548 94),(R u94 Z1548 94)⟩,Z2843,Z3876⟩,⟨⟨Z898,(R Z4877 u8 8),Z898,Z898⟩,⟨Z1958,(R (R Z7013 u40 40) u104 104),Z1958,Z1958⟩,(R u57 Z3106 57),Z4140⟩,⟨⟨Z1133,Z5180,Z1133,Z1133⟩,⟨Z2341,(R (R (R Z7775 u35 35) u40 40) u104 104),Z2341,Z2341⟩,Z3294,Z4314⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4610,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1394,(R Z5503 u56 56),Z1394,Z1394⟩,(R u52 (R u36 Z2657 36) 52),Z3637⟩,⟨⟨(R u16 (R u10 Z672 10) 16),(R Z4761 u8 8),(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨(R u91 Z1586 91),(R (R (R Z6140 u40 40) u71 71) u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u57 Z2929 57),(R Z3996 u8 8)⟩,⟨⟨Z932,(R Z4903 u8 8),Z932,Z932⟩,⟨(R u34 (R u10 Z2135 10) 34),(R Z7117 u71 71),(R u34 (R u10 Z2135 10) 34),(R u34 (R u10 Z2135 10) 34)⟩,(R Z3183 u30 30),Z4186⟩,⟨⟨Z1183,Z5221,Z1183,Z1183⟩,Z2381,Z3312,Z4366⟩⟩,⟨⟨⟨(R (R Z400 u71 71) u80 80),Z4652,(R (R Z400 u71 71) u80 80),(R (R Z400 u71 71) u80 80)⟩,⟨(R u91 Z1427 91),Z5602,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2771,Z3750⟩,⟨⟨(R u16 Z726 16),(R Z4785 u8 8),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1650,(R (R (R Z6723 u4 4) u40 40) u104 104),Z1650,Z1650⟩,(R u57 Z2949 57),(R (R Z4036 u8 8) u56 56)⟩,⟨⟨Z989,Z5085,Z989,Z989⟩,⟨(R u108 Z2252 108),(R (R (R Z7362 u35 35) u40 40) u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u94 Z3203 94),(R Z4240 u56 56)⟩,⟨⟨Z1231,Z5326,Z1231,Z1231⟩,Z2432,Z3384,Z4442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4518,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5408 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2541,Z3519⟩,⟨⟨(R u27 Z522 27),Z4692,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u94 Z1536 94),(R Z5812 u56 56),(R u94 Z1536 94),(R u94 Z1536 94)⟩,Z2805,Z3854⟩,⟨⟨(R u16 Z793 16),(R Z4847 u8 8),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u101 Z1895 101),Z6956,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 (R u27 Z3015 27) 57),Z4102⟩,⟨⟨Z1095,Z5159,Z1095,Z1095⟩,⟨(R u37 Z2291 37),(R Z7658 u35 35),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3264,Z4290⟩⟩,⟨⟨⟨Z173,Z4550,Z173,Z173⟩,⟨(R u91 Z1381 91),Z5474,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2632,Z3589⟩,⟨⟨Z618,Z4724,Z618,Z618⟩,⟨Z1553,(R Z5870 u56 56),Z1553,Z1553⟩,Z2855,Z3882⟩,⟨⟨Z910,(R (R Z4885 u8 8) u56 56),Z910,Z910⟩,⟨(R u101 Z1995 101),Z7024,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z3132 121),Z4162⟩,⟨⟨Z1137,Z5184,Z1137,Z1137⟩,⟨(R Z2351 u38 38),(R (R Z7806 u40 40) u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3298,Z4328⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),Z4618,(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨(R u27 Z1398 27),Z5507,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u52 (R u36 Z2667 36) 52),Z3663⟩,⟨⟨(R u10 Z678 10),(R Z4765 u8 8),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1596 91),(R (R Z6370 u40 40) u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2933 121),(R Z4004 u8 8)⟩,⟨⟨Z936,Z5066,Z936,Z936⟩,⟨Z2170,(R (R (R Z7146 u40 40) u71 71) u104 104),Z2170,Z2170⟩,(R u94 Z3188 94),Z4198⟩,⟨⟨(R (R Z1198 u71 71) u85 85),(R Z5299 u56 56),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,Z2392,Z3316,Z4380⟩⟩,⟨⟨⟨(R (R (R Z404 u71 71) u80 80) u104 104),(R Z4660 u56 56),(R (R (R Z404 u71 71) u80 80) u104 104),(R (R (R Z404 u71 71) u80 80) u104 104)⟩,⟨Z1446,(R Z5703 u56 56),Z1446,Z1446⟩,(R (R Z2779 u38 38) u56 56),Z3757⟩,⟨⟨Z763,(R Z4799 u8 8),Z763,Z763⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R Z6821 u4 4) u40 40) u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u57 Z2953 57),(R Z4044 u8 8)⟩,⟨⟨Z1016,Z5093,Z1016,Z1016⟩,⟨(R u108 Z2259 108),(R (R Z7375 u40 40) u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3219,Z4248⟩,⟨⟨Z1235,Z5339,Z1235,Z1235⟩,(R u16 Z2439 16),Z3413,Z4450⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22209 ok22209)
