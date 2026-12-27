import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s26560 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 117656804573242) (lf 90117) (lf 90117)) (node (lf 10625756950164884652048) (lf 864791191127326774) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57729259987013) (lf 1130514567077117972) (lf 57729259987013) (lf 57729259987013)) (node (lf 974935) (lf 828750302701420570) (lf 974935) (lf 974935))) (node (node (lf 106507) (lf 1117009263874179083) (lf 106507) (lf 106507)) (node (lf 12416491657) (lf 117654858416186) (lf 12416491657) (lf 12416491657)) (node (lf 1728595) (lf 1130512369261789222) (lf 1728595) (lf 1728595)) (lf 3260687)) (node (node (lf 12013707411) (lf 900805692213379100) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 8043744296414825070664) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101305045) (lf 630578721601978376) (lf 15101305045) (lf 15101305045)) (lf 3522881)) (node (node (lf 50031738724379) (lf 98963160514612) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691421857) (lf 8412724223781565628506) (lf 106115691421857) (lf 106115691421857)) (node (lf 1071983720075411622) (lf 666609717644263436) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3408255))) (node (node (node (lf 1138823) (lf 963875879145439243) (lf 1138823) (lf 1138823)) (node (lf 2886000675) (lf 8043744286519220420662) (lf 2886000675) (lf 2886000675)) (node (lf 1646729) (lf 1130507970141470742) (lf 1646729) (lf 1646729)) (node (lf 1153058410315284664) (lf 7305658338692754096160) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13758603405) (lf 1026940571136852058) (lf 13758603405) (lf 13758603405)) (node (lf 12684927117) (lf 7896107289032050409536) (lf 12684927117) (lf 12684927117)) (node (lf 186922681647172) (lf 134703462531120) (lf 186922681647172) (lf 186922681647172)) (lf 3375389)) (node (node (lf 12147925139) (lf 864776897476165660) (lf 12147925139) (lf 12147925139)) (node (lf 9076626847213796245654) (lf 1117002666804592712) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 712735) (lf 675614717875765256) (lf 712735) (lf 712735)) (lf 3375445)) (node (node (lf 18143888236557) (lf 900818888634728500) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 1117019159479009382) (lf 13624713411) (lf 13624713411)) (node (lf 876645) (lf 7305658327697637818380) (lf 876645) (lf 876645)) (lf 981870486713761799))) (node (node (node (lf 2483134469) (lf 981894678989979720) (lf 2483134469) (lf 2483134469)) (node (lf 1351843) (lf 918839882200645690) (lf 1351843) (lf 1351843)) (node (lf 42336231399437) (lf 1103490770692259866) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105569) (lf 909828290939273254) (lf 2105569) (lf 2105569))) (node (node (lf 1695889) (lf 1035953265466703883) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 8412670166292385923136) (lf 7449600047) (lf 7449600047)) (node (lf 14430036119) (lf 138004682702958) (lf 14430036119) (lf 14430036119)) (lf 3260711)) (node (node (lf 10256777031044682629126) (lf 9150539909450900865052) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638576050203) (lf 1035940071595622476) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789603) (lf 7231871349203642138632) (lf 15369789603) (lf 15369789603)) (lf 3490145)) (node (node (lf 121506572181645) (lf 8265123228703135580212) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111747289283) (lf 138001058430984) (lf 117111747289283) (lf 117111747289283)) (node (lf 974947) (lf 7305604288900155785236) (lf 974947) (lf 974947)) (lf 900818890580885556))) (node (node (node (lf 319495) (lf 1026932871938015243) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 954875276826345530) (lf 1368103) (lf 1368103)) (node (lf 1695947) (lf 134700912672800) (lf 1695947) (lf 1695947)) (node (lf 3547567) (lf 8781541999571487998020) (lf 3547567) (lf 3547567))) (node (node (lf 3288473609) (lf 8412526031313100505116) (lf 3288473609) (lf 3288473609)) (node (lf 3691405347) (lf 1008911876761583680) (lf 3691405347) (lf 3691405347)) (node (lf 2040033) (lf 1130534361507938372) (lf 2040033) (lf 2040033)) (lf 3506485)) (node (node (lf 1319063) (lf 9150620974244193681436) (lf 1319063) (lf 1319063)) (node (lf 4362592303) (lf 9150611997831264501844) (lf 4362592303) (lf 4362592303)) (node (lf 61029942616163) (lf 7453367386077380771848) (lf 61029942616163) (lf 61029942616163)) (lf 3473779)) (node (node (lf 253975) (lf 918834384642457654) (lf 253975) (lf 253975)) (node (lf 47833655337027) (lf 1130507969470382092) (lf 47833655337027) (lf 47833655337027)) (node (lf 2056403) (lf 909808495569223700) (lf 2056403) (lf 2056403)) (lf 1116991672695062580)))) (node (node (node (node (lf 155659) (lf 123154362794042) (lf 155659) (lf 155659)) (node (lf 12953329823) (lf 8265042165009354391606) (lf 12953329823) (lf 12953329823)) (node (lf 1477237857281687620) (lf 1130488178931875862) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16712130775) (lf 7305649328194964455450) (lf 16712130775) (lf 16712130775))) (node (node (lf 1155211) (lf 1008923970718318603) (lf 1155211) (lf 1155211)) (node (lf 101166211170440) (lf 1117012562409111610) (lf 101166211170440) (lf 101166211170440)) (node (lf 5839151171) (lf 138000118186026) (lf 5839151171) (lf 5839151171)) (lf 3227925)) (node (node (lf 14161240211) (lf 1008892084880883740) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 963880278534307912) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832803997) (lf 7231790284410349322248) (lf 14832803997) (lf 14832803997)) (lf 3211591)) (node (node (lf 85232590957989897410068490) (lf 7822284277342989189172) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 869299194305118368) (lf 1026940568922259546) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66527500755045) (lf 6272586616372495335436) (lf 66527500755045) (lf 66527500755045)) (lf 116557292929035))) (node (node (node (lf 1204363) (lf 1026926277485690944) (lf 1204363) (lf 1204363)) (node (lf 11476967587) (lf 8265123229802647207990) (lf 11476967587) (lf 11476967587)) (node (lf 58829979639883) (lf 1130514567211335702) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056381) (lf 87967909937184) (lf 2056381) (lf 2056381))) (node (node (lf 647185) (lf 119856096428122) (lf 647185) (lf 647185)) (node (lf 103365502861452) (lf 8486403099391829803072) (lf 103365502861452) (lf 103365502861452)) (node (lf 14295916741) (lf 16845176880) (lf 14295916741) (lf 14295916741)) (lf 3490077)) (node (node (lf 117110136283283) (lf 8043681221830785957916) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416639157) (lf 9150539935839179931724) (lf 12416639157) (lf 12416639157)) (node (lf 1843421) (lf 6125039683181291503624) (lf 1843421) (lf 1843421)) (lf 3490133)) (node (node (lf 1279039888305635340) (lf 8265060178308352278580) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15235342531) (lf 1103464381204840456) (lf 15235342531) (lf 15235342531)) (node (lf 1957999) (lf 891789696731316236) (lf 1957999) (lf 1957999)) (lf 1026906486007955484))) (node (node (node (lf 9463472261) (lf 1026930675263766600) (lf 9463472261) (lf 9463472261)) (node (lf 15369281699) (lf 1008911876090232890) (lf 15369281699) (lf 15369281699)) (node (lf 13758980237) (lf 1130534358689366042) (lf 13758980237) (lf 13758980237)) (node (lf 3187075) (lf 891803992664358950) (lf 3187075) (lf 3187075))) (node (node (lf 1302663) (lf 126450951569419) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 8043744292016778559552) (lf 12819226791) (lf 12819226791)) (node (lf 1761493) (lf 1130512370872401982) (lf 1761493) (lf 1761493)) (lf 3195179)) (node (node (lf 10671546515) (lf 963856089278496796) (lf 10671546515) (lf 10671546515)) (node (lf 1414162721943142426) (lf 8265105231896812109908) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7047258211) (lf 7453250292487068925960) (lf 7047258211) (lf 7047258211)) (lf 3457383)) (node (node (lf 8117414157133615939724) (lf 9150566944242804670516) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125908377215173) (lf 1130512367248523272) (lf 125908377215173) (lf 125908377215173)) (node (lf 811059) (lf 7453205263087864905748) (lf 811059) (lf 811059)) (lf 963869282075574283))) (node (node (node (lf 1368199) (lf 1117004865827602443) (lf 1368199) (lf 1368199)) (node (lf 10847144912193109417990) (lf 1026932871938015290) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 16040714443) (lf 137999715532836) (lf 16040714443) (lf 16040714443)) (lf 3227913)) (node (node (lf 1187981) (lf 819740897981153308) (lf 1187981) (lf 1187981)) (node (lf 12148170915) (lf 9150611986836148224064) (lf 12148170915) (lf 12148170915)) (node (lf 6107521051) (lf 1130534361642156102) (lf 6107521051) (lf 6107521051)) (lf 3522871)) (node (node (lf 12416458901) (lf 7527091336166825705524) (lf 12416458901) (lf 12416458901)) (node (lf 864796144030826654) (lf 8486484176279750525014) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 57731273252903) (lf 5534689831825006821388) (lf 57731273252903) (lf 57731273252903)) (lf 3375481)) (node (node (lf 12819112095) (lf 1008906378532044854) (lf 12819112095) (lf 12819112095)) (node (lf 98530627489893313900199942) (lf 1130514566540247052) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1728691) (lf 720658410730946582) (lf 1728691) (lf 1728691)) (lf 900819990092513334)))) (node (node (node (node (lf 548883) (lf 7114014731) (lf 548883) (lf 548883)) (node (lf 12953329821) (lf 7896125297933001785398) (lf 12953329821) (lf 12953329821)) (node (lf 13490512069) (lf 1130494776001740822) (lf 13490512069) (lf 13490512069)) (node (lf 16577650871) (lf 7305676349792728727578) (lf 16577650871) (lf 16577650871))) (node (node (lf 1155085) (lf 1035945568885194763) (lf 1155085) (lf 1155085)) (node (lf 32438747488291) (lf 1117015860944044090) (lf 32438747488291) (lf 32438747488291)) (node (lf 14295916691) (lf 1130512369530224682) (lf 14295916691) (lf 14295916691)) (lf 3277079)) (node (node (lf 46732801122323) (lf 7379562406379015110684) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437512780695877238806) (lf 981894677043822664) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 794715) (lf 5682272789415183171592) (lf 794715) (lf 794715)) (lf 3342663)) (node (node (lf 120407194820755) (lf 8412580087702768582708) (lf 120407194820755) (lf 120407194820755)) (node (lf 1153027620096901280) (lf 8486529217773582450784) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1621361843598311496) (lf 7453178237092054122508) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 85765799510023))) (node (node (node (lf 1597603) (lf 1116998268757737479) (lf 1597603) (lf 1597603)) (node (lf 12013887651) (lf 8486511180285328752694) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385855918090) (lf 1130491477735243802) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007261) (lf 882793494874718240) (lf 2007261) (lf 2007261))) (node (node (lf 385055) (lf 1026943869403299936) (lf 385055) (lf 385055)) (node (lf 3288719399) (lf 8043699256020504772672) (lf 3288719399) (lf 3288719399)) (node (lf 9003002017000365523092) (lf 134703329247300) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3244321)) (node (node (lf 14295408773) (lf 8412634117704157593628) (lf 14295408773) (lf 14295408773)) (node (lf 1515703) (lf 963882477557563468) (lf 1515703) (lf 1515703)) (node (lf 17248821409) (lf 7231844327605877866504) (lf 17248821409) (lf 17248821409)) (lf 3391835)) (node (node (lf 88521223397517) (lf 8265096207105371308084) (lf 88521223397517) (lf 88521223397517)) (node (lf 46734412161093) (lf 1130491476527284232) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449960495) (lf 7453376395475658784780) (lf 7449960495) (lf 7449960495)) (lf 1035913683047514123))) (node (node (node (lf 11074117765) (lf 109958276907015) (lf 11074117765) (lf 11074117765)) (node (lf 1876133) (lf 918844280247222330) (lf 1876133) (lf 1876133)) (node (lf 990904631520952460) (lf 137999447097376) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3252619) (lf 891817192172601406) (lf 3252619) (lf 3252619))) (node (node (lf 1695903) (lf 6715425576528734748700) (lf 1695903) (lf 1695903)) (node (lf 167129056133136) (lf 963875880487796800) (lf 167129056133136) (lf 167129056133136)) (node (lf 1761481) (lf 1130534361105285182) (lf 1761481) (lf 1761481)) (lf 3178801)) (node (node (lf 14429905047) (lf 981870487788011548) (lf 14429905047) (lf 14429905047)) (node (lf 1548469) (lf 8412697198885266473044) (lf 1548469) (lf 1548469)) (node (lf 7047258149) (lf 74773770403848) (lf 7047258149) (lf 7047258149)) (lf 3342701)) (node (node (lf 2214846491) (lf 9150593965840568942644) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311429) (lf 1130534357481406472) (lf 125907840311429) (lf 125907840311429)) (node (lf 2007267) (lf 891794094777827348) (lf 2007267) (lf 2007267)) (lf 1008905279020367883))) (node (node (node (lf 9740205138888510980100) (lf 1008922873824018516) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282355879) (lf 1026937269984591930) (lf 12282355879) (lf 12282355879)) (node (lf 1843407) (lf 1130514568150859812) (lf 1843407) (lf 1843407)) (lf 3178765)) (node (node (lf 1543675923) (lf 7822239228152575868956) (lf 1543675923) (lf 1543675923)) (node (lf 819754100241744018) (lf 8412634141893413404744) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1126020867820241050) (lf 5534653800828964536328) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3473723)) (node (node (lf 1515669) (lf 8412535051706494795828) (lf 1515669) (lf 1515669)) (node (lf 864796144030826654) (lf 8486511197877514797142) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 108203214755541699262988326) (lf 6124985642184786214924) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3473785)) (node (node (lf 855771900802187414) (lf 7379562420672666271798) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 127007083520195) (lf 1130496974890811412) (lf 127007083520195) (lf 127007083520195)) (node (lf 2007253) (lf 747680008495218710) (lf 2007253) (lf 2007253)) (lf 1008906381149601846)))) (node (node (node (node (lf 1138821) (lf 918839882200645643) (lf 1138821) (lf 1138821)) (node (lf 8265006124671624773776) (lf 8265096208204882935862) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13490512009) (lf 137998776008726) (lf 13490512009) (lf 13490512009)) (node (lf 206716307161192) (lf 7305793443383040573466) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10537279629) (lf 1008926172358901850) (lf 10537279629) (lf 10537279629)) (node (lf 95668988559498) (lf 1117019159478976570) (lf 95668988559498) (lf 95668988559498)) (node (lf 14698569923) (lf 16443179056) (lf 14698569923) (lf 14698569923)) (lf 3195163)) (node (node (lf 10182836931262867980292) (lf 8043645193033766928412) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015642742935) (lf 8486529204579442917448) (lf 105015642742935) (lf 105015642742935)) (node (lf 794655) (lf 675614714117668872) (lf 794655) (lf 794655)) (lf 3195211)) (node (node (lf 981870491076804746) (lf 7896107282434980642868) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5033746499) (lf 1117015860944126048) (lf 5033746499) (lf 5033746499)) (node (lf 7181459499) (lf 828750301761896460) (lf 7181459499) (lf 7181459499)) (lf 918820094950866972))) (node (node (node (lf 1409359877) (lf 954873081225707592) (lf 1409359877) (lf 1409359877)) (node (lf 55528894275589) (lf 1026920777712959542) (lf 55528894275589) (lf 55528894275589)) (node (lf 927853687049044106) (lf 138001058578458) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 909375) (lf 101166210220070) (lf 909375) (lf 909375))) (node (node (lf 1187979) (lf 123154362876000) (lf 1187979) (lf 1187979)) (node (lf 4228243499) (lf 918839884214009920) (lf 4228243499) (lf 4228243499)) (node (lf 47834326425623) (lf 134703731900490) (lf 47834326425623) (lf 47834326425623)) (lf 3309861)) (node (node (lf 117110136283269) (lf 8265096193911231774748) (lf 117110136283269) (lf 117110136283269)) (node (lf 16711622837) (lf 8412724216084984234060) (lf 16711622837) (lf 16711622837)) (node (lf 6913024067) (lf 7453223270889304653832) (lf 6913024067) (lf 6913024067)) (lf 3318163)) (node (node (lf 121506572230797) (lf 8265105214304626065460) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042086981) (lf 1130496974085505032) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911023) (lf 7305586274501646270484) (lf 16040911023) (lf 16040911023)) (lf 1116978478555529244))) (node (node (node (lf 7231862348606289805445) (lf 954875280248963148) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148056197) (lf 1008916274136809530) (lf 12148056197) (lf 12148056197)) (node (lf 7449731147) (lf 1103489671583268896) (lf 7449731147) (lf 7449731147)) (node (lf 3318163) (lf 107764488405060) (lf 3318163) (lf 3318163))) (node (node (lf 1140957193) (lf 7527082315773431414812) (lf 1140957193) (lf 1140957193)) (node (lf 3959857203) (lf 981890278997311552) (lf 3959857203) (lf 3959857203)) (node (lf 16711852233) (lf 1130514570298343492) (lf 16711852233) (lf 16711852233)) (lf 3309873)) (node (node (lf 10805764245) (lf 1008892085552283676) (lf 10805764245) (lf 10805764245)) (node (lf 35738356244535) (lf 1008922871877861460) (lf 35738356244535) (lf 35738356244535)) (node (lf 134155788370084) (lf 101164197412872) (lf 134155788370084) (lf 134155788370084)) (lf 3342703)) (node (node (lf 2080595991) (lf 9150620987438333214772) (lf 2080595991) (lf 2080595991)) (node (lf 8412634141899923931268) (lf 1130494775330652172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2023651) (lf 7305793440084505690132) (lf 2023651) (lf 2023651)) (lf 1035926877187244043))) (node (node (node (lf 1122437) (lf 1026937272601968724) (lf 1122437) (lf 1122437)) (node (lf 8486322024707295297670) (lf 981902372551442490) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1843401) (lf 134702523793446) (lf 1843401) (lf 1843401)) (lf 3293453)) (node (node (lf 3422740499) (lf 8486322014807327686684) (lf 3422740499) (lf 3422740499)) (node (lf 1387137825643986964) (lf 8412670170690432434248) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101305051) (lf 630578717843881992) (lf 15101305051) (lf 15101305051)) (lf 3375425)) (node (node (lf 1515657) (lf 918833285130829876) (lf 1515657) (lf 1515657)) (node (lf 175926223028272) (lf 9150611998930776129622) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143297191) (lf 7010429357724455305228) (lf 131407143297191) (lf 131407143297191)) (lf 3219847)) (node (node (lf 53328528777233) (lf 8043645207327418089526) (lf 53328528777233) (lf 53328528777233)) (node (lf 8486466154191170060422) (lf 138001058529300) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8121147495) (lf 7305793441184017317910) (lf 8121147495) (lf 8121147495)) (lf 109960223064122))))) (node (node (node (node (node (lf 155653) (lf 117653516009483) (lf 155653) (lf 155653)) (node (lf 87046201075363972919820304) (lf 9150449851752004452406) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 40136939708425) (lf 134700107366420) (lf 40136939708425) (lf 40136939708425)) (node (lf 974903) (lf 7305631313796454940698) (lf 974903) (lf 974903))) (node (node (lf 221195) (lf 981902375571374166) (lf 221195) (lf 221195)) (node (lf 101166211170440) (lf 1008926169741606970) (lf 101166211170440) (lf 101166211170440)) (node (lf 5839167571) (lf 1130514568285077542) (lf 5839167571) (lf 5839167571)) (lf 3293455)) (node (node (lf 14161191059) (lf 918820090991296540) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 8265105225299742343240) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101305037) (lf 5534689829625983565832) (lf 15101305037) (lf 15101305037)) (lf 3547567)) (node (node (lf 50031738740763) (lf 1116991671687921716) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691389089) (lf 8486511200076538052698) (lf 106115691389089) (lf 106115691389089)) (node (lf 1108012517094375590) (lf 8781316788803793485836) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3441023))) (node (node (node (lf 1204359) (lf 1008911878707740736) (lf 1204359) (lf 1204359)) (node (lf 3422871587) (lf 8265105215404137693238) (lf 3422871587) (lf 3422871587)) (node (lf 1663051) (lf 1103489670912180246) (lf 1663051) (lf 1663051)) (node (lf 2056411) (lf 747685506053357600) (lf 2056411) (lf 2056411))) (node (node (lf 7526974222789667537028) (lf 1035947767908483083) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12617859236) (lf 8043681241621995257920) (lf 12617859236) (lf 12617859236)) (node (lf 186922681647124) (lf 138001997414448) (lf 186922681647124) (lf 186922681647124)) (lf 3391773)) (node (node (lf 14295408787) (lf 9150449837458353291292) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651826838) (lf 8265096220299510841420) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12913153246644708950046) (lf 5903651732698609958920) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3391829)) (node (node (lf 15944730714125) (lf 7822338320538517733428) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 1130480481410842632) (lf 15235326147) (lf 15235326147)) (node (lf 876621) (lf 7453232280287582666764) (lf 876621) (lf 876621)) (lf 981870489734168604))) (node (node (node (lf 4630618117) (lf 981894679258415176) (lf 4630618117) (lf 4630618117)) (node (lf 12148056227) (lf 954868679756480570) (lf 12148056227) (lf 12148056227)) (node (lf 5167996941) (lf 1130512368456482842) (lf 5167996941) (lf 5167996941)) (node (lf 2105537) (lf 101166210678822) (lf 2105537) (lf 2105537))) (node (node (lf 1302667) (lf 1035953267949748324) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 8486457142587358347328) (lf 11745452199) (lf 11745452199)) (node (lf 1108003719927611542) (lf 1103489673596534846) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3309863)) (node (node (lf 10256777044238822162438) (lf 8043744272225569259548) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1414164371814629418) (lf 9150621000632472748108) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504007331) (lf 7305658325498614562824) (lf 15504007331) (lf 15504007331)) (lf 3514795)) (node (node (lf 6936696433977169445004) (lf 8412697181293080428596) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125907840311491) (lf 1130507969201946632) (lf 125907840311491) (lf 125907840311491)) (node (lf 974931) (lf 7453178241490100633620) (lf 974931) (lf 974931)) (lf 954862086109429812))) (node (node (node (lf 581639) (lf 1035940071326973963) (lf 581639) (lf 581639)) (node (lf 30239724199971) (lf 963882476215304250) (lf 30239724199971) (lf 30239724199971)) (node (lf 1695943) (lf 137999447556128) (lf 1695943) (lf 1695943)) (node (lf 3383707) (lf 909835983359918150) (lf 3383707) (lf 3383707))) (node (node (lf 3288604689) (lf 8486313007608072929308) (lf 3288604689) (lf 3288604689)) (node (lf 3959840803) (lf 9150593972437638709312) (lf 3959840803) (lf 3959840803)) (node (lf 2040009) (lf 1130514570432561222) (lf 2040009) (lf 2040009)) (lf 3522869)) (node (node (lf 12416376969) (lf 1116978477548781596) (lf 12416376969) (lf 12416376969)) (node (lf 4228341815) (lf 9150621005030519259220) (lf 4228341815) (lf 4228341815)) (node (lf 57731273482311) (lf 7453376393276635529224) (lf 57731273482311) (lf 57731273482311)) (lf 3506547)) (node (node (lf 516127) (lf 954863182198292534) (lf 516127) (lf 516127)) (node (lf 47834058006599) (lf 1103489670241091596) (lf 47834058006599) (lf 47834058006599)) (node (lf 2056371) (lf 828747003898052630) (lf 2056371) (lf 2056371)) (lf 1116991671687872523)))) (node (node (node (node (lf 286731) (lf 125351036928011) (lf 286731) (lf 286731)) (node (lf 15100813471) (lf 8412616117599299239990) (lf 15100813471) (lf 15100813471)) (node (lf 1477220814650114056) (lf 1103469879702585366) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16712130743) (lf 828753601236353050) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269899) (lf 1026938369496236039) (lf 1269899) (lf 1269899)) (node (lf 12349390984) (lf 1026943867054456890) (lf 12349390984) (lf 12349390984)) (node (lf 14430150867) (lf 134702523826218) (lf 14430150867) (lf 14430150867)) (lf 3162391)) (node (node (lf 7748434236364146507923) (lf 1026906483658801180) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 9150548940839411433544) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832738461) (lf 7305577260705321746440) (lf 14832738461) (lf 14832738461)) (lf 3227975)) (node (node (lf 87421711769747) (lf 7896071253637961613364) (lf 87421711769747) (lf 87421711769747)) (node (lf 1153027620231151800) (lf 9150612001129799385178) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 57731273498697) (lf 828747003226963980) (lf 57731273498697) (lf 57731273498697)) (lf 117656804573195))) (node (node (node (lf 1597579) (lf 1035933474257109003) (lf 1597579) (lf 1597579)) (node (lf 11476983971) (lf 8412697182392592056374) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 134700241584150) (lf 58829979607107) (lf 58829979607107)) (node (lf 2105589) (lf 855785095008075808) (lf 2105589) (lf 2105589))) (node (node (lf 253963) (lf 1117012563415990362) (lf 253963) (lf 253963)) (node (lf 12617810060) (lf 900825485704495168) (lf 12617810060) (lf 12617810060)) (node (lf 14295916693) (lf 138004682096688) (lf 14295916693) (lf 14295916693)) (lf 3522845)) (node (node (lf 12147990677) (lf 8265042150715703230492) (lf 12147990677) (lf 12147990677)) (node (lf 136901614297269) (lf 8265105227498765598796) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101304993) (lf 720650710391455752) (lf 15101304993) (lf 15101304993)) (lf 3539285)) (node (node (lf 1279038238836817932) (lf 8412634130898297126964) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235375299) (lf 1130485978969063432) (lf 15235375299) (lf 15235375299)) (node (lf 7449960551) (lf 891813890684928012) (lf 7449960551) (lf 7449960551)) (lf 1026906483658555403))) (node (node (node (lf 11074084997) (lf 1026930672914726923) (lf 11074084997) (lf 11074084997)) (node (lf 125906229436579) (lf 1026926274868150330) (lf 125906229436579) (lf 125906229436579)) (node (lf 14832738501) (lf 1130493677161185312) (lf 14832738501) (lf 14832738501)) (node (lf 3195139) (lf 909820590197129258) (lf 3195139) (lf 3195139))) (node (node (lf 1433735) (lf 1117019159478976523) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 8265105220901695832128) (lf 16040452263) (lf 16040452263)) (node (lf 15101255881) (lf 1130514569895690302) (lf 15101255881) (lf 15101255881)) (lf 3244331)) (node (node (lf 12282159251) (lf 8265123215508996046876) (lf 12282159251) (lf 12282159251)) (node (lf 12953559221) (lf 8412679184486756958292) (lf 12953559221) (lf 12953559221)) (node (lf 6778806341) (lf 882780298319101960) (lf 6778806341) (lf 6778806341)) (lf 3309929)) (node (node (lf 8117414155484147122316) (lf 8412724202890844700724) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125907571875973) (lf 1103492968507588616) (lf 125907571875973) (lf 125907571875973)) (node (lf 679987) (lf 828753600833699860) (lf 679987) (lf 679987)) (lf 981883680853491723))) (node (node (node (lf 1630343) (lf 963886877550231636) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 112157300195386) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040714439) (lf 1130507971080994852) (lf 16040714439) (lf 16040714439)) (lf 3260681)) (node (node (lf 1187977) (lf 7084369465202851627036) (lf 1187977) (lf 1187977)) (node (lf 12148170899) (lf 1035933474525855808) (lf 12148170899) (lf 12148170899)) (node (lf 1558295504352788506) (lf 138002266128458) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3359035)) (node (node (lf 1319061) (lf 7896026217641687826484) (lf 1319061) (lf 1319061)) (node (lf 105565935550638) (lf 981902373625217110) (lf 105565935550638) (lf 105565935550638)) (node (lf 61029808136231) (lf 5682263784414951669772) (lf 61029808136231) (lf 61029808136231)) (lf 3408249)) (node (node (lf 10671579287) (lf 1026920777309962294) (lf 10671579287) (lf 10671579287)) (node (lf 98531217785703672605851654) (lf 1130485979774369812) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9224480056518695862450) (lf 7231862349700968775702) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 918834388870463542)))) (node (node (node (node (lf 548899) (lf 136348502523962) (lf 548899) (lf 548899)) (node (lf 15100813469) (lf 8412634131997808754742) (lf 15100813469) (lf 15100813469)) (node (lf 13490512069) (lf 1103475377260806166) (lf 13490512069) (lf 13490512069)) (node (lf 1117028512710705334) (lf 855785094605422618) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 9887580933094851559428) (lf 117654858416135) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 10994520702000933650442) (lf 1035953265466703930) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698602707) (lf 1130514568553513002) (lf 14698602707) (lf 14698602707)) (lf 3293463)) (node (node (lf 46731190509573) (lf 7527136358968959959068) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015777091751) (lf 8412724213885960978504) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510305311) (lf 5903633718300100444168) (lf 6510305311) (lf 6510305311)) (lf 3457353)) (node (node (lf 711654513434574986) (lf 8486367063997741006900) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1597507) (lf 1026943867457142880) (lf 1597507) (lf 1597507)) (node (lf 7449960547) (lf 8781343810401557757964) (lf 7449960547) (lf 7449960547)) (lf 85765799510027))) (node (node (node (lf 7158066364012550996100) (lf 1116998269764829248) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 1008906379203444790) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 1130494776270176282) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007229) (lf 828753601907441700) (lf 2007229) (lf 2007229))) (node (node (lf 647199) (lf 1026943867054456843) (lf 647199) (lf 647199)) (node (lf 4228259887) (lf 8265060184905422045248) (lf 4228259887) (lf 4228259887)) (node (lf 1761367) (lf 138001864130628) (lf 1761367) (lf 1761367)) (lf 3277089)) (node (node (lf 14295670933) (lf 918820093004709916) (lf 14295670933) (lf 14295670933)) (node (lf 16711622839) (lf 8265123241897275113548) (lf 16711622839) (lf 16711622839)) (node (lf 1859683) (lf 7305631303900850290696) (lf 1859683) (lf 1859683)) (lf 3440987)) (node (node (lf 103914654638235) (lf 8412670159695316156468) (lf 103914654638235) (lf 103914654638235)) (node (lf 55530505183301) (lf 1130493675550572552) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449927759) (lf 891789699013197836) (lf 7449927759) (lf 7449927759)) (lf 85769020735495))) (node (node (node (lf 13221601413) (lf 109960223342664) (lf 13221601413) (lf 13221601413)) (node (lf 12148056197) (lf 954873077803057210) (lf 12148056197) (lf 12148056197)) (node (lf 1695823) (lf 134702523744288) (lf 1695823) (lf 1695823)) (node (lf 3260675) (lf 909831590682116158) (lf 3260675) (lf 3260675))) (node (node (lf 1695919) (lf 810733698726395932) (lf 1695919) (lf 1695919)) (node (lf 1369129474381430800) (lf 9150548936441364922432) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 2040023) (lf 1103490773510832196) (lf 2040023) (lf 2040023)) (lf 3211569)) (node (node (lf 118209782145171) (lf 9150566931048665137180) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058205) (lf 981901274113589332) (lf 12685058205) (lf 12685058205)) (node (lf 6778560549) (lf 855785093397463048) (lf 6778560549) (lf 6778560549)) (lf 3244399)) (node (node (lf 2214846487) (lf 8486529193584326639668) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182341) (lf 1103463281961631756) (lf 125908377182341) (lf 125908377182341)) (node (lf 2007251) (lf 81370840170516) (lf 2007251) (lf 2007251)) (lf 1026919677798285319))) (node (node (node (lf 9740205138888510980100) (lf 1026937269984591879) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15503581351) (lf 1035944469373550650) (lf 15503581351) (lf 15503581351)) (node (lf 1679561) (lf 1130534359360454692) (lf 1679561) (lf 1679561)) (lf 3195149)) (node (node (lf 1812111379) (lf 8043600157037493141532) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 918844282260521032) (lf 1482805) (lf 1482805)) (node (lf 1126020867820175514) (lf 5682227753418909384712) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3506491)) (node (node (lf 12416458889) (lf 9150404814656219037748) (lf 12416458889) (lf 12416458889)) (node (lf 105015575691422) (lf 9150593984532266614870) (lf 105015575691422) (lf 105015575691422)) (node (lf 131407143526567) (lf 6272559594774731063308) (lf 131407143526567) (lf 131407143526567)) (lf 3506553)) (node (node (lf 1318945) (lf 7527136373262611120182) (lf 1318945) (lf 1318945)) (node (lf 118211393151171) (lf 134700106907668) (lf 118211393151171) (lf 118211393151171)) (node (lf 2007221) (lf 101165136478230) (lf 2007221) (lf 2007221)) (lf 1026920777309929483)))) (node (node (node (node (lf 1204357) (lf 918839886428602432) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 8412670160794827784246) (lf 1335331) (lf 1335331)) (node (lf 1646789) (lf 134702523662358) (lf 1646789) (lf 1646789)) (node (lf 25233924214) (lf 7453376403172240179226) (lf 25233924214) (lf 25233924214))) (node (node (lf 13758505101) (lf 1008926169741606923) (lf 13758505101) (lf 13758505101)) (node (lf 12684976293) (lf 136347495776314) (lf 12684976293) (lf 12684976293)) (node (lf 14698569875) (lf 16845832240) (lf 14698569875) (lf 14698569875)) (lf 3244315)) (node (node (lf 10182981046450943836164) (lf 8265006121918684200988) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7010591510958326464662) (lf 1026930673317609544) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6107619407) (lf 7231799291609604079624) (lf 6107619407) (lf 6107619407)) (lf 3244363)) (node (node (lf 981871590588432522) (lf 8043681235024925491252) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5570617411) (lf 1035953265735155812) (lf 5570617411) (lf 5570617411)) (node (lf 7181262891) (lf 7305631306099873546252) (lf 7181262891) (lf 7181262891)) (lf 954848891969896476))) (node (node (node (lf 2483101701) (lf 963880277192015879) (lf 2483101701) (lf 2483101701)) (node (lf 1315079680977813508) (lf 9150611981338590085174) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 981897982156300426) (lf 1130507970409906202) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 210014640652350) (lf 855785095410728998) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1187975) (lf 123152416636939) (lf 1187975) (lf 1187975)) (node (lf 7449468971) (lf 7896161332227578953792) (lf 7449468971) (lf 7449468971)) (node (lf 7986667591) (lf 138002266783818) (lf 7986667591) (lf 7986667591)) (lf 3162407)) (node (node (lf 7822230220957683957892) (lf 8412670146501176623132) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1581241) (lf 1008918473831350348) (lf 1581241) (lf 1581241)) (node (lf 6913024035) (lf 747672308155727880) (lf 6913024035) (lf 6913024035)) (lf 3342687)) (node (node (lf 103914654638221) (lf 8412679166894570913844) (lf 103914654638221) (lf 103914654638221)) (node (lf 97926090784102505085681668) (lf 134699301601288) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407076245678) (lf 675621314945531924) (lf 131407076245678) (lf 131407076245678)) (lf 1116978477548142603))) (node (node (node (lf 1105927) (lf 981896874993221643) (lf 1105927) (lf 1105927)) (node (lf 15369412773) (lf 1026930672914726970) (lf 15369412773) (lf 15369412773)) (node (lf 647239) (lf 1103490771094913056) (lf 647239) (lf 647239)) (node (lf 3350935) (lf 108864000032838) (lf 3350935) (lf 3350935))) (node (node (lf 2214731789) (lf 7822230220953321111580) (lf 2214731789) (lf 2214731789)) (node (lf 3557187619) (lf 9150566950839874437184) (lf 3557187619) (lf 3557187619)) (node (lf 1745097) (lf 134703328591940) (lf 1745097) (lf 1745097)) (lf 3375413)) (node (node (lf 1237141) (lf 8486529180390187106332) (lf 1237141) (lf 1237141)) (node (lf 4362592315) (lf 9150593983432754987092) (lf 4362592315) (lf 4362592315)) (node (lf 1099004218327990436) (lf 7231979435594699227144) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3482023)) (node (node (lf 4228112411) (lf 1116991671688314932) (lf 4228112411) (lf 4228112411)) (node (lf 8412670170696942895236) (lf 1130496974353940492) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2023635) (lf 882786897804951572) (lf 2023635) (lf 2023635)) (lf 98963160465415))) (node (node (node (lf 1187977) (lf 1035944469373550603) (lf 1187977) (lf 1187977)) (node (lf 12416508069) (lf 1008923970718318650) (lf 12416508069) (lf 12416508069)) (node (lf 1646737) (lf 138001058676774) (lf 1646737) (lf 1646737)) (lf 3162383)) (node (node (lf 5570224147) (lf 819740901202378780) (lf 5570224147) (lf 5570224147)) (node (lf 169328347742228) (lf 8486457146985404858440) (lf 169328347742228) (lf 169328347742228)) (node (lf 14832853205) (lf 7231754255613330292744) (lf 14832853205) (lf 14832853205)) (lf 3408193)) (node (node (lf 828750302433935496) (lf 981883680853540916) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 175926223028256) (lf 1035945569153761366) (lf 175926223028256) (lf 175926223028256)) (node (lf 135805189808295) (lf 7231790286609372577804) (lf 135805189808295) (lf 135805189808295)) (lf 3416479)) (node (node (lf 53330676293661) (lf 8265006136212335362102) (lf 53330676293661) (lf 53330676293661)) (node (lf 8486466157489772093574) (lf 1130507970007253012) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8121147479) (lf 882787997316579350) (lf 8121147479) (lf 8121147479)) (lf 112155286781963))))) (node (node (node (node (node (lf 286725) (lf 119855827861562) (lf 286725) (lf 286725)) (node (lf 10625756967207516225552) (lf 7527172402059630149686) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 57729259986953) (lf 137998642249748) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798647) (lf 7453205266386399789082) (lf 7986798647) (lf 7986798647))) (node (node (lf 352267) (lf 981902372551442443) (lf 352267) (lf 352267)) (node (lf 12349391012) (lf 1026940568519524410) (lf 12349391012) (lf 12349391012)) (node (lf 6107603027) (lf 134701315325990) (lf 6107603027) (lf 6107603027)) (lf 3326223)) (node (node (lf 10403111059) (lf 954848888547131420) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424645268) (lf 8412679177889687191624) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101304989) (lf 5682263782215928414216) (lf 15101304989) (lf 15101304989)) (lf 3195205)) (node (node (lf 50031738707987) (lf 7379562419573154644020) (lf 50031738707987) (lf 50031738707987)) (node (lf 141300197744825) (lf 9150593986731289870426) (lf 141300197744825) (lf 141300197744825)) (node (lf 1108016365720617126) (lf 7453160222693544607756) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3539327))) (node (node (node (lf 1335431) (lf 1008911876090232843) (lf 1335431) (lf 1335431)) (node (lf 6644097059) (lf 8412679167994082541622) (lf 6644097059) (lf 6644097059)) (node (lf 58829979623499) (lf 1103490770423824406) (lf 58829979623499) (lf 58829979623499)) (node (lf 2105595) (lf 828755800662294560) (lf 2105595) (lf 2105595))) (node (node (lf 253969) (lf 1035947770391609434) (lf 253969) (lf 253969)) (node (lf 11409850508) (lf 8265042170506912530496) (lf 11409850508) (lf 11409850508)) (node (lf 1531270608053633044) (lf 138002265882672) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3440925)) (node (node (lf 99516339626131) (lf 7822320292945868685340) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 8412670172889455689804) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 828747002958528520) (lf 1843297) (lf 1843297)) (lf 3424597)) (node (node (lf 18143888187405) (lf 7896125296833490157620) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 1103463281693196296) (lf 13624729795) (lf 13624729795)) (node (lf 827469) (lf 7305676342096147333132) (lf 827469) (lf 827469)) (lf 981870486713761803))) (node (node (node (lf 2483200005) (lf 1008916276754251848) (lf 2483200005) (lf 2483200005)) (node (lf 15369281699) (lf 963875879145439290) (lf 15369281699) (lf 15369281699)) (node (lf 1495237412451287052) (lf 1130514567479771162) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 17248821441) (lf 1071957877524906022) (lf 17248821441) (lf 17248821441))) (node (node (lf 1433739) (lf 1117018059967332363) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 954868681233039424) (lf 12819226795) (lf 12819226795)) (node (lf 15101255893) (lf 1130511271360757822) (lf 15101255893) (lf 15101255893)) (lf 3326247)) (node (node (lf 10256777044239291965446) (lf 8265105201110486532124) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1414164371814629402) (lf 1117004865827848268) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1035953273856082082) (lf 7453232278088559411208) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391845)) (node (node (lf 8117288054694580748428) (lf 8486484157588052852788) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125908377182403) (lf 1103489669972656136) (lf 125908377182403) (lf 125908377182403)) (node (lf 974899) (lf 6272613642368306118676) (lf 974899) (lf 974899)) (lf 954862082686615563))) (node (node (node (lf 1122439) (lf 112157300195335) (lf 1122439) (lf 1122439)) (node (lf 10846928735012479320070) (lf 981896874993221690) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1958095) (lf 1130534359092019232) (lf 1958095) (lf 1958095)) (node (lf 3178761) (lf 1071965570348154950) (lf 3178761) (lf 3178761))) (node (node (lf 9731940489) (lf 810733701947621404) (lf 9731940489) (lf 9731940489)) (node (lf 3959840787) (lf 8486529200181396406336) (lf 3959840787) (lf 3959840787)) (node (lf 1117015867253227720) (lf 134703462809670) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 3359031)) (node (node (lf 1237129) (lf 819754092120686644) (lf 1237129) (lf 1237129)) (node (lf 106115691372719) (lf 1117009263874359380) (lf 106115691372719) (lf 106115691372719)) (node (lf 61029942616135) (lf 891787499989942280) (lf 61029942616135) (lf 61029942616135)) (lf 3539315)) (node (node (lf 10805829787) (lf 963870381587251254) (lf 10805829787) (lf 10805829787)) (node (lf 56630151028807) (lf 1103490769752735756) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859795) (lf 7305604289999667413014) (lf 1859795) (lf 1859795)) (lf 100059450884107)))) (node (node (node (node (lf 548875) (lf 125353654517818) (lf 548875) (lf 548875)) (node (lf 123708011454623) (lf 900819988146356278) (lf 123708011454623) (lf 123708011454623)) (node (lf 1477237857281687560) (lf 1130491477466808342) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16577781975) (lf 7305658335394219212826) (lf 16577781975) (lf 16577781975))) (node (node (lf 1400971) (lf 1026938369496236043) (lf 1400971) (lf 1400971)) (node (lf 12349374600) (lf 1035951066443415610) (lf 12349374600) (lf 12349374600)) (node (lf 14698586323) (lf 138001058709546) (lf 14698586323) (lf 14698586323)) (lf 3211543)) (node (node (lf 1220629) (lf 85769020981276) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578662) (lf 8265123239698251857992) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510305367) (lf 7453151213295266594824) (lf 6510305367) (lf 6510305367)) (lf 3260743)) (node (node (lf 120407194837147) (lf 8043645206227906461748) (lf 120407194837147) (lf 120407194837147)) (node (lf 1153027620231151776) (lf 9150621008329054142554) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 66527500755017) (lf 7010456379322219577356) (lf 66527500755017) (lf 66527500755017)) (lf 123154362793995))) (node (node (node (lf 1335443) (lf 105560230330375) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 981884781439172662) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 137998776467478) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2105565) (lf 891813892027105312) (lf 2105565) (lf 2105565))) (node (node (lf 385035) (lf 1117012562409111563) (lf 385035) (lf 385035)) (node (lf 1433647) (lf 7822338327135587500096) (lf 1433647) (lf 1433647)) (node (lf 14295802005) (lf 134702926594110) (lf 14295802005) (lf 14295802005)) (lf 3178785)) (node (node (lf 14295474325) (lf 8412616103305648078876) (lf 14295474325) (lf 14295474325)) (node (lf 12953526455) (lf 8412679180088710447180) (lf 12953526455) (lf 12953526455)) (node (lf 2105569) (lf 828750301493461000) (lf 2105569) (lf 2105569)) (lf 3359063)) (node (node (lf 1279039888305586188) (lf 918833287144243252) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1613893) (lf 1130488177992351752) (lf 1613893) (lf 1613893)) (node (lf 61030076833839) (lf 7453340366678639755276) (lf 61030076833839) (lf 61030076833839)) (lf 1026906486276390940))) (node (node (node (lf 13221568645) (lf 1035937872303685639) (lf 13221568645) (lf 13221568645)) (node (lf 1482917) (lf 105560230330426) (lf 1482917) (lf 1482917)) (node (lf 13758931085) (lf 1130494776672829472) (lf 13758931085) (lf 13758931085)) (node (lf 3219847) (lf 108863999754288) (lf 3219847) (lf 3219847))) (node (node (lf 1695879) (lf 136347495776267) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 8412679173491640680512) (lf 16040583343) (lf 16040583343)) (node (lf 1843415) (lf 134702925938750) (lf 1843415) (lf 1843415)) (lf 3309867)) (node (node (lf 12282224791) (lf 8412697168098940895260) (lf 12282224791) (lf 12282224791)) (node (lf 1581245) (lf 963886875604074580) (lf 1581245) (lf 1581245)) (node (lf 6778806309) (lf 891787497708060680) (lf 6778806309) (lf 6778806309)) (lf 3441003)) (node (node (lf 8117414157133615890572) (lf 8486511179185817124916) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125908377247941) (lf 1130514566271811592) (lf 125908377247941) (lf 125908377247941)) (node (lf 1666396739890462770) (lf 7305658332095684329492) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1008905279020367879))) (node (node (node (lf 1122313) (lf 963886874261880843) (lf 1122313) (lf 1122313)) (node (lf 12282290339) (lf 981901273039798330) (lf 12282290339) (lf 12282290339)) (node (lf 1695949) (lf 1130511269615927332) (lf 1695949) (lf 1695949)) (lf 3293449)) (node (node (lf 1319057) (lf 7379517370382741323804) (lf 1319057) (lf 1319057)) (node (lf 12282388643) (lf 9150620994035402981440) (lf 12282388643) (lf 12282388643)) (node (lf 121510733373595) (lf 1130534361910591562) (lf 121510733373595) (lf 121510733373595)) (lf 3391803)) (node (node (lf 12416360585) (lf 8043600170231632674868) (lf 12416360585) (lf 12416360585)) (node (lf 105565935550622) (lf 9150566962934502342742) (lf 105565935550622) (lf 105565935550622)) (node (lf 108203214782563847118798918) (lf 5903624713299868942348) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424633)) (node (node (lf 12819095707) (lf 100062672142390) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821735768226848774) (lf 1130491477332590612) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2040053) (lf 828753600967917590) (lf 2040053) (lf 2040053)) (lf 954863185621057590)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347495383051) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 8486421108292781178934) (lf 12953329809) (lf 12953329809)) (node (lf 1646791) (lf 1130496975025029142) (lf 1646791) (lf 1646791)) (node (lf 2039929) (lf 891813891624452122) (lf 2039929) (lf 2039929))) (node (node (lf 81000833945388945089052676) (lf 1117010364392734806) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10994736874783047434250) (lf 125351439925306) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14430134467) (lf 138000118644778) (lf 14430134467) (lf 14430134467)) (lf 3326231)) (node (node (lf 46732801187861) (lf 7822284264148849655836) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091735) (lf 8486511190180933402696) (lf 105015777091735) (lf 105015777091735)) (node (lf 794711) (lf 6124994647185017716744) (lf 794711) (lf 794711)) (lf 3490121)) (node (node (lf 8043492070650799079562) (lf 864790091615698996) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4765294659) (lf 9150612004428334268512) (lf 4765294659) (lf 4765294659)) (node (lf 7449960491) (lf 6272613637970259607564) (lf 7449960491) (lf 7449960491)) (lf 864776894657298443))) (node (node (node (lf 1089541) (lf 1116998268757737483) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 9150593966940080570422) (lf 1351717) (lf 1351717)) (node (lf 120410282221763) (lf 1130496975293464602) (lf 120410282221763) (lf 120410282221763)) (node (lf 1810621) (lf 7305793448880598712356) (lf 1810621) (lf 1810621))) (node (node (lf 647215) (lf 1035951068658057312) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 8412634137495366893632) (lf 7449485359) (lf 7449485359)) (node (lf 5839151175) (lf 134703463465030) (lf 5839151175) (lf 5839151175)) (lf 3178789)) (node (node (lf 117108525670533) (lf 7896161312436369653788) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526453) (lf 8412697194487219961932) (lf 12953526453) (lf 12953526453)) (node (lf 6913040483) (lf 7453205256490795139080) (lf 6913040483) (lf 6913040483)) (lf 3490139)) (node (node (lf 86322065875085) (lf 954862084163272756) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042054213) (lf 1103473177297993736) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449927727) (lf 8781541968785162420236) (lf 7449927727) (lf 7449927727)) (lf 85769020735499))) (node (node (node (lf 13221666949) (lf 109960491778120) (lf 13221666949) (lf 13221666949)) (node (lf 15369412773) (lf 963880277192015930) (lf 15369412773) (lf 15369412773)) (node (lf 5302214727) (lf 138001058627616) (lf 5302214727) (lf 5302214727)) (node (lf 3285391) (lf 104465953521726) (lf 3285391) (lf 3285391))) (node (node (lf 7600842271574581133446) (lf 7084360458003596869660) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466419) (lf 8265123235300205346880) (lf 1466419) (lf 1466419)) (node (lf 16711950549) (lf 1130512371275055172) (lf 16711950549) (lf 16711950549)) (lf 3244337)) (node (node (lf 118209782210711) (lf 8412724189696705167388) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548445) (lf 9150566961834990714964) (lf 1548445) (lf 1548445)) (node (lf 13134550210374361710628) (lf 882806691161735176) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3285391)) (node (node (lf 4228128799) (lf 1026919678201331764) (lf 4228128799) (lf 4228128799)) (node (lf 8412670172896167502018) (lf 1130484879725854732) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2007219) (lf 855785094202769428) (lf 2007219) (lf 2007219)) (lf 1026919677798285323))) (node (node (node (lf 1188989884648439812) (lf 1026937272333533268) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 15503646887) (lf 116555346772026) (lf 15503646887) (lf 15503646887)) (node (lf 1843405) (lf 1130496976098770982) (lf 1843405) (lf 1843405)) (lf 3244301)) (node (node (lf 5570207763) (lf 8264961085922410414108) (lf 5570207763) (lf 5570207763)) (node (lf 169328347856932) (lf 9150503904843137646664) (lf 169328347856932) (lf 169328347856932)) (node (lf 9224362949183415074970) (lf 5903588682303826657288) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3522875)) (node (node (lf 1319049) (lf 864790088797077556) (lf 1319049) (lf 1319049)) (node (lf 1581121) (lf 8486529212276024311894) (lf 1581121) (lf 1581121)) (node (lf 127008828350631) (lf 666609713886167052) (lf 127008828350631) (lf 127008828350631)) (lf 3539321)) (node (node (lf 53330676293663) (lf 7822284278442500816950) (lf 53330676293663) (lf 53330676293663)) (node (lf 7896134315035445444742) (lf 137998641790996) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2023543) (lf 855785094336987158) (lf 2023543) (lf 2023543)) (lf 1116992772206690358)))) (node (node (node (node (lf 1335429) (lf 954868679756480523) (lf 1335429) (lf 1335429)) (node (lf 2617548835) (lf 8486457137089800208438) (lf 2617548835) (lf 2617548835)) (node (lf 13490495625) (lf 138001058545686) (lf 13490495625) (lf 13490495625)) (node (lf 25233924200) (lf 828752502127362080) (lf 25233924200) (lf 25233924200))) (node (node (lf 10537246853) (lf 1008926172627337306) (lf 10537246853) (lf 10537246853)) (node (lf 11476967565) (lf 7527172407557188288576) (lf 11476967565) (lf 11476967565)) (node (lf 1744981) (lf 138001460478000) (lf 1744981) (lf 1744981)) (lf 3277083)) (node (node (lf 10182981059645083369476) (lf 8412580074508629049372) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651925158) (lf 9150611991234194735176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 745559) (lf 7305586267904576503816) (lf 745559) (lf 745559)) (lf 3260747)) (node (node (lf 1286173) (lf 8265042163909842763828) (lf 1286173) (lf 1286173)) (node (lf 6644359235) (lf 9150621013826612281444) (lf 6644359235) (lf 6644359235)) (node (lf 61030076604459) (lf 7453205258689818394636) (lf 61030076604459) (lf 61030076604459)) (lf 954848888546885643))) (node (node (node (lf 4630585349) (lf 963880280480464968) (lf 4630585349) (lf 4630585349)) (node (lf 1315106069256880132) (lf 1116992771199942710) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 981897982089117834) (lf 1103489671180615706) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2105593) (lf 882806693175001126) (lf 2105593) (lf 2105593))) (node (node (lf 1302673) (lf 1117015861950873696) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 8043735284817523802176) (lf 4228243495) (lf 4228243495)) (node (lf 5839052823) (lf 16443179112) (lf 5839052823) (lf 5839052823)) (lf 3211559)) (node (node (lf 1237015) (lf 8486457122796149047324) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 8486529206778466173004) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 828753600028393480) (lf 15504023779) (lf 15504023779)) (lf 3408225)) (node (node (lf 121506840682637) (lf 8486466143189543338036) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681079912863791333380) (lf 137997836484616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2105583) (lf 6272586620770541846548) (lf 2105583) (lf 2105583)) (lf 98959939239947))) (node (node (node (lf 73735) (lf 981896878281670732) (lf 73735) (lf 73735)) (node (lf 15369281669) (lf 1035937872303685690) (lf 15369281669) (lf 15369281669)) (node (lf 7449731143) (lf 1130512368859136032) (lf 7449731143) (lf 7449731143)) (node (lf 3449251) (lf 7305793463174249873470) (lf 3449251) (lf 3449251))) (node (node (lf 3288473613) (lf 8043591149838238384156) (lf 3288473613) (lf 3288473613)) (node (lf 3557187603) (lf 8412724209487914467392) (lf 3557187603) (lf 3557187603)) (node (lf 2040021) (lf 138001863475268) (lf 2040021) (lf 2040021)) (lf 3391797)) (node (node (lf 10805764233) (lf 1026906484061798428) (lf 10805764233) (lf 10805764233)) (node (lf 35738356211759) (lf 8486529211176512684116) (lf 35738356211759) (lf 35738356211759)) (node (lf 134155788124324) (lf 855758702970912776) (lf 134155788124324) (lf 134155788124324)) (lf 3359091)) (node (node (lf 253979) (lf 864791188308705334) (lf 253979) (lf 253979)) (node (lf 8412670172896167501956) (lf 137998104920076) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2023603) (lf 7453376399873705295892) (lf 2023603) (lf 2023603)) (lf 98965107064884))) (node (node (node (lf 1646729) (lf 116555346771979) (lf 1646729) (lf 1646729)) (node (lf 11208532105) (lf 1026938369496236090) (lf 11208532105) (lf 11208532105)) (node (lf 1843345) (lf 1130507971215212582) (lf 1843345) (lf 1843345)) (lf 3211535)) (node (node (lf 10134659219) (lf 9150404801462079504412) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 954873079279550536) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832853197) (lf 7305541231908302716936) (lf 14832853197) (lf 14832853197)) (lf 3440961)) (node (node (lf 1269787) (lf 1008905279020417076) (lf 1269787) (lf 1269787)) (node (lf 175926222913568) (lf 9150621006130030886998) (lf 175926222913568) (lf 175926222913568)) (node (lf 1108016365720846534) (lf 7305577262904345001996) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3359103)) (node (node (lf 53330676293649) (lf 8412580088802280210486) (lf 53330676293649) (lf 53330676293649)) (node (lf 8486466157489704943750) (lf 1103489670777962516) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121147447) (lf 1071939182069088278) (lf 8121147447) (lf 8121147447)) (lf 116557292929082))))) (node (node (node (node (node (lf 548869) (lf 119852807700491) (lf 548869) (lf 548869)) (node (lf 10805829789) (lf 7896107283534492270646) (lf 10805829789) (lf 10805829789)) (node (lf 57729259970569) (lf 1130534358286712852) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712130791) (lf 828752501724708890) (lf 16712130791) (lf 16712130791))) (node (node (lf 614411) (lf 1008923973335646294) (lf 614411) (lf 614411)) (node (lf 11141415048) (lf 119853881704506) (lf 11141415048) (lf 11141415048)) (node (lf 6107619411) (lf 1130534359494672422) (lf 6107619411) (lf 6107619411)) (lf 3195157)) (node (node (lf 12013756563) (lf 981870486714007580) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 8486466154184659615816) (lf 1499191) (lf 1499191)) (node (lf 14832804045) (lf 6124985639985762959368) (lf 14832804045) (lf 14832804045)) (lf 3162439)) (node (node (lf 85232590831888008332066826) (lf 7527136372163099492404) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 141300197744801) (lf 8486529214475047567450) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076870067985174806694) (lf 675616916899020812) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 112159246352395))) (node (node (node (lf 1597575) (lf 1026926274868150283) (lf 1597575) (lf 1597575)) (node (lf 11208532131) (lf 963870382929657910) (lf 11208532131) (lf 11208532131)) (node (lf 58829174300739) (lf 1130512368188047382) (lf 58829174300739) (lf 58829174300739)) (node (lf 2056413) (lf 891800691847594016) (lf 2056413) (lf 2056413))) (node (node (lf 385041) (lf 119853881704459) (lf 385041) (lf 385041)) (node (lf 12617859212) (lf 8412616123096857378880) (lf 12617859212) (lf 12617859212)) (node (lf 186922681532436) (lf 16442523696) (lf 186922681532436) (lf 186922681532436)) (lf 3473693)) (node (node (lf 117108525670547) (lf 7896107269240841109532) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416639157) (lf 954875278302806092) (lf 12416639157) (lf 12416639157)) (node (lf 23623114784) (lf 7453178234893030866952) (lf 23623114784) (lf 23623114784)) (lf 3473749)) (node (node (lf 1279039888305635348) (lf 8043699249423435006004) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14161600707) (lf 1130484879457419272) (lf 14161600707) (lf 14161600707)) (node (lf 200118230614092) (lf 7453250294686092181516) (lf 200118230614092) (lf 200118230614092)) (lf 981870490002604060))) (node (node (node (lf 4630683653) (lf 1026930672914726919) (lf 4630683653) (lf 4630683653)) (node (lf 12148056227) (lf 981890277923356730) (lf 12148056227) (lf 12148056227)) (node (lf 13758980293) (lf 137999044902938) (lf 13758980293) (lf 13758980293)) (node (lf 3162371) (lf 7305793449980110340134) (lf 3162371) (lf 3162371))) (node (node (lf 1695883) (lf 1117018061242564708) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 9150539929242110165056) (lf 16040452267) (lf 16040452267)) (node (lf 16711868629) (lf 1103490773108179006) (lf 16711868629) (lf 16711868629)) (lf 3162411)) (node (node (lf 84023517546408279781031942) (lf 8412679153700431380508) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414164371814563866) (lf 8043744303011894837332) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1876069) (lf 747672311913824264) (lf 1876069) (lf 1876069)) (lf 3424615)) (node (node (lf 8117414157133615939732) (lf 981883681927544884) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125907840344261) (lf 1103490769484300296) (lf 125907840344261) (lf 125907840344261)) (node (lf 811091) (lf 828750302298767380) (lf 811091) (lf 811091)) (lf 963869285364187188))) (node (node (node (lf 1237127) (lf 112159515033676) (lf 1237127) (lf 1237127)) (node (lf 10847144907794593103878) (lf 1008918473160097850) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893198023) (lf 1130496975964553252) (lf 13893198023) (lf 13893198023)) (lf 3211529)) (node (node (lf 10805715085) (lf 9150395794262824747036) (lf 10805715085) (lf 10805715085)) (node (lf 12282405043) (lf 1026926275271098432) (lf 12282405043) (lf 12282405043)) (node (lf 1794139) (lf 138001997692998) (lf 1794139) (lf 1794139)) (lf 3424567)) (node (node (lf 1515671) (lf 7084369478396991160372) (lf 1515671) (lf 1515671)) (node (lf 106115691372703) (lf 8412697199984778100822) (lf 106115691372703) (lf 106115691372703)) (node (lf 61029942616103) (lf 909801898499457032) (lf 61029942616103) (lf 61029942616103)) (lf 3252619)) (node (node (lf 10805829783) (lf 981884780365168694) (lf 10805829783) (lf 10805829783)) (node (lf 56630687899719) (lf 1130512367516958732) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859763) (lf 828750302432985110) (lf 1859763) (lf 1859763)) (lf 864791188308672523)))) (node (node (node (node (lf 286739) (lf 126450682773515) (lf 286739) (lf 286739)) (node (lf 10805813393) (lf 7822338321638029361206) (lf 10805813393) (lf 10805813393)) (node (lf 1477237857281671176) (lf 1103473178237517846) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16577781943) (lf 828755800259641370) (lf 16577781943) (lf 16577781943))) (node (node (lf 1663115) (lf 1026938372113596502) (lf 1663115) (lf 1663115)) (node (lf 1400875) (lf 123152416636986) (lf 1400875) (lf 1400875)) (node (lf 14295916739) (lf 1130507971483648042) (lf 14295916739) (lf 14295916739)) (lf 3227927)) (node (node (lf 29139004465171) (lf 1116978477548388380) (lf 29139004465171) (lf 29139004465171)) (node (lf 11437512784544503578646) (lf 8412697192288196706376) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510305359) (lf 666607518621007880) (lf 6510305359) (lf 6510305359)) (lf 3293511)) (node (node (lf 120407060603027) (lf 8265006135112823734324) (lf 120407060603027) (lf 120407060603027)) (node (lf 1153027620231119008) (lf 1117012562409242714) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 66527500738633) (lf 7305604284502109274124) (lf 66527500738633) (lf 66527500738633)) (lf 810733698323546123))) (node (node (node (lf 1597587) (lf 105560230330379) (lf 1597587) (lf 1597587)) (node (lf 15235080355) (lf 8412724203990356328502) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 1130534358420930582) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2105533) (lf 101165808025632) (lf 2105533) (lf 2105533))) (node (node (lf 647179) (lf 1026943867054456839) (lf 647179) (lf 647179)) (node (lf 3288719403) (lf 7896125303430559924288) (lf 3288719403) (lf 3288719403)) (node (lf 121510330671253) (lf 138001461477438) (lf 121510330671253) (lf 121510330671253)) (lf 3211553)) (node (node (lf 12147925125) (lf 900805694495195164) (lf 12147925125) (lf 12147925125)) (node (lf 12953526455) (lf 8486466156383682871372) (lf 12953526455) (lf 12953526455)) (node (lf 1843361) (lf 7010483398720960593928) (lf 1843361) (lf 1843361)) (lf 3359067)) (node (node (lf 88521223397525) (lf 8043735278220454035508) (lf 88521223397525) (lf 88521223397525)) (node (lf 55530236715075) (lf 1103469878763061256) (lf 55530236715075) (lf 55530236715075)) (node (lf 7449960527) (lf 7305793435686459179020) (lf 7449960527) (lf 7449960527)) (lf 1035913685262712860))) (node (node (node (lf 10000375941) (lf 1035937874518523976) (lf 10000375941) (lf 10000375941)) (node (lf 1351813) (lf 1116998268757737530) (lf 1351813) (lf 1351813)) (node (lf 14832738445) (lf 1130496975696117792) (lf 14832738445) (lf 14832738445)) (node (lf 3227907) (lf 108858631045168) (lf 3227907) (lf 3227907))) (node (node (lf 1433759) (lf 136348770959466) (lf 1433759) (lf 1433759)) (node (lf 1369129474381430800) (lf 8486466149786613104704) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 16711868617) (lf 138001460822078) (lf 16711868617) (lf 16711868617)) (lf 3326251)) (node (node (lf 14429708439) (lf 8486484144393913319452) (lf 14429708439) (lf 14429708439)) (node (lf 12953559197) (lf 8265123246295321624660) (lf 12953559197) (lf 12953559197)) (node (lf 7047258181) (lf 909801896485978120) (lf 7047258181) (lf 7047258181)) (lf 3457387)) (node (node (lf 1302559) (lf 1008905279691817012) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 134699302060040) (lf 117111747289221) (lf 117111747289221)) (node (lf 2023669) (lf 747678908983590932) (lf 2023669) (lf 2023669)) (lf 1008905281637974068))) (node (node (node (lf 1188959098322862084) (lf 981901273039798283) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15503515811) (lf 1008922871206674490) (lf 15503515811) (lf 15503515811)) (node (lf 1695945) (lf 1130512369127571492) (lf 1695945) (lf 1695945)) (lf 3326217)) (node (node (lf 1204243) (lf 7527091322972686172188) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 1116998268758081600) (lf 12282388627) (lf 12282388627)) (node (lf 1126020867820241098) (lf 5460866824533992112136) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3440955)) (node (node (lf 1220745) (lf 8264961099116549947444) (lf 1220745) (lf 1220745)) (node (lf 105565935485086) (lf 8412724221582542372950) (lf 105565935485086) (lf 105565935485086)) (node (lf 108203214782563847118798886) (lf 6051198665889813790732) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3449251)) (node (node (lf 12819095703) (lf 1116992771199549494) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768159698950) (lf 1130494775867523092) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007269) (lf 7305658333195195957270) (lf 2007269) (lf 2007269)) (lf 963870384875814966)))) (node (node (node (node (lf 1106053) (lf 900825487650652224) (lf 1106053) (lf 1106053)) (node (lf 15101075617) (lf 918834386655871030) (lf 15101075617) (lf 15101075617)) (node (lf 13490512009) (lf 134700241125398) (lf 13490512009) (lf 13490512009)) (node (lf 206716307161192) (lf 101165405372442) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 9887797105876965343236) (lf 1117010363385823243) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 10994736881380318601226) (lf 1117018059967332410) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 14430134419) (lf 1130534359763107882) (lf 14430134419) (lf 14430134419)) (lf 3162395)) (node (node (lf 46732801122309) (lf 7896071240443822080028) (lf 46732801122309) (lf 46732801122309)) (node (lf 101717107859607) (lf 1008916274808094792) (lf 101717107859607) (lf 101717107859607)) (node (lf 794703) (lf 6272568599774962565128) (lf 794703) (lf 794703)) (lf 3162443)) (node (node (lf 981871590655615114) (lf 9150449850652492824628) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 5033730115) (lf 9150621011627589025888) (lf 5033730115) (lf 5033730115)) (node (lf 7181459531) (lf 720652909414711308) (lf 7181459531) (lf 7181459531)) (lf 900805696441352220))) (node (node (node (lf 872488965) (lf 918844284206678088) (lf 872488965) (lf 872488965)) (node (lf 55528894275619) (lf 8486529194683838267446) (lf 55528894275619) (lf 55528894275619)) (node (lf 8043708269824413548682) (lf 137999044444186) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1153058959936684220) (lf 828755801064947750) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 81605370723245044590002182) (lf 1035951066443415563) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 8486421113790339317824) (lf 3154468903) (lf 3154468903)) (node (lf 5839151127) (lf 138001998348358) (lf 5839151127) (lf 5839151127)) (lf 3195173)) (node (node (lf 117110136348821) (lf 8043735265026314502172) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515701) (lf 981896876067078220) (lf 1515701) (lf 1515701)) (node (lf 7181492323) (lf 720650714149552136) (lf 7181492323) (lf 7181492323)) (lf 3539291)) (node (node (lf 103914386186381) (lf 8043744285419708792884) (lf 103914386186381) (lf 103914386186381)) (node (lf 55530236715013) (lf 1130494775062216712) (lf 55530236715013) (lf 55530236715013)) (node (lf 13503516619794991923246) (lf 8781559983183671934988) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 85771235967004))) (node (node (node (lf 13221798021) (lf 1117002667811340360) (lf 13221798021) (lf 13221798021)) (node (lf 15369281669) (lf 981894675969933370) (lf 15369281669) (lf 15369281669)) (node (lf 647243) (lf 1130507970812559392) (lf 647243) (lf 647243)) (node (lf 3293443) (lf 891820490707484740) (lf 3293443) (lf 3293443))) (node (node (lf 1187857) (lf 7379508363183486566428) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 8412697187890150195264) (lf 3691421747) (lf 3691421747)) (node (lf 1843413) (lf 1103492972534120516) (lf 1843413) (lf 1843413)) (lf 3260721)) (node (node (lf 7896026205551422750854) (lf 8486511165991677591580) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564735) (lf 8412724220483030745172) (lf 1564735) (lf 1564735)) (node (lf 134155788370116) (lf 891813890416492552) (lf 134155788370116) (lf 134155788370116)) (lf 3309935)) (node (node (lf 270367) (lf 9150611980239078457396) (lf 270367) (lf 270367)) (node (lf 7822338331541218279556) (lf 1130491476795719692) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2056439) (lf 101165002719252) (lf 2056439) (lf 2056439)) (lf 1026919680415924276))) (node (node (node (lf 1188989885118226438) (lf 1026937269984591883) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 127005875364007) (lf 1117009263874179130) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679505) (lf 137999849750566) (lf 1679505) (lf 1679505)) (lf 3260685)) (node (node (lf 1812127763) (lf 8412535038512355262492) (lf 1812127763) (lf 1812127763)) (node (lf 169328347856916) (lf 8265096218100487585864) (lf 169328347856916) (lf 169328347856916)) (node (lf 1126020317460381850) (lf 6124949611188743929864) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3350935)) (node (node (lf 1515681) (lf 900818886352912436) (lf 1515681) (lf 1515681)) (node (lf 35738356162593) (lf 1026938369899003990) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805726941351) (lf 828743704692031500) (lf 135805726941351) (lf 135805726941351)) (lf 3187075)) (node (node (lf 35736342732817) (lf 7896071254737473241142) (lf 35736342732817) (lf 35736342732817)) (node (lf 8486430125394151096454) (lf 134702523645972) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 991351) (lf 101165136936982) (lf 991351) (lf 991351)) (lf 105557411708939)))) (node (node (node (node (lf 1597573) (lf 963875882433953856) (lf 1597573) (lf 1597573)) (node (lf 2885984291) (lf 954863183674900534) (lf 2885984291) (lf 2885984291)) (node (lf 13490495625) (lf 1103486372377247766) (lf 13490495625) (lf 13490495625)) (node (lf 17249018041) (lf 828753601639006240) (lf 17249018041) (lf 17249018041))) (node (node (lf 13758472325) (lf 1026940570868416602) (lf 13758472325) (lf 13758472325)) (node (lf 12684976269) (lf 7822320312737077985344) (lf 12684976269) (lf 12684976269)) (node (lf 46734814781461) (lf 134703328297008) (lf 46734814781461) (lf 46734814781461)) (lf 3293467)) (node (node (lf 10537312403) (lf 8486367050803601473564) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 1035937872572366920) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 712783) (lf 7453160220494521352200) (lf 712783) (lf 712783)) (lf 3391821)) (node (node (lf 18143888236565) (lf 8412616116499787612212) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 1117018059967381604) (lf 13356277955) (lf 13356277955)) (node (lf 13355938164155175485482) (lf 828753600296828940) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 963856091224653852))) (node (node (node (lf 1409392645) (lf 963880277192015883) (lf 1409392645) (lf 1409392645)) (node (lf 1315106070263537668) (lf 900825483422728250) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1679437) (lf 1130511268944838682) (lf 1679437) (lf 1679437)) (node (lf 17249018049) (lf 891813892429758502) (lf 17249018049) (lf 17249018049))) (node (node (lf 1433745) (lf 1117015860944044043) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 8265096213702441074752) (lf 7449468967) (lf 7449468967)) (node (lf 12618104419007622332438) (lf 16845832296) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3227943)) (node (node (lf 10256632915856606773254) (lf 954848890023739420) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2039993) (lf 9150611993433217990732) (lf 2039993) (lf 2039993)) (node (lf 15369789635) (lf 7010510420318724866056) (lf 15369789635) (lf 15369789635)) (lf 3440993)) (node (node (lf 103914386137229) (lf 963869283418030132) (lf 103914386137229) (lf 103914386137229)) (node (lf 125907571876035) (lf 134702523547656) (lf 125907571876035) (lf 125907571876035)) (node (lf 2097390) (lf 828747003763834900) (lf 2097390) (lf 2097390)) (lf 864790088797028363))) (node (node (node (lf 188423) (lf 1026932874287022156) (lf 188423) (lf 188423)) (node (lf 125906229436549) (lf 109958276907066) (lf 125906229436549) (lf 125906229436549)) (node (lf 909391) (lf 1130514567882424352) (lf 909391) (lf 909391)) (node (lf 3514795) (lf 7453376426261984362564) (lf 3514795) (lf 3514795))) (node (node (lf 2214731785) (lf 8264952078723155656732) (lf 2214731785) (lf 2214731785)) (node (lf 3959873587) (lf 8486511185782886891584) (lf 3959873587) (lf 3959873587)) (node (lf 1843401) (lf 1103512763743715396) (lf 1843401) (lf 1843401)) (lf 3424565)) (node (node (lf 12416458903) (lf 9150611967044938924060) (lf 12416458903) (lf 12416458903)) (node (lf 4362592311) (lf 1026937270387376212) (lf 4362592311) (lf 4362592311)) (node (lf 1892455) (lf 7305793433487435923464) (lf 1892455) (lf 1892455)) (lf 3391859)) (node (node (lf 4228112407) (lf 900819985864540214) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 134702523580428) (lf 1630279) (lf 1630279)) (node (lf 2056419) (lf 891794097059708948) (lf 2056419) (lf 2056419)) (lf 98965375500340))) (node (node (node (lf 1138699) (lf 1117009264881107028) (lf 1138699) (lf 1138699)) (node (lf 12416508041) (lf 1035945568885194810) (lf 12416508041) (lf 12416508041)) (node (lf 1008919579920498832) (lf 1103490771497566246) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 3244303)) (node (node (lf 10403094675) (lf 864776894657544220) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759956) (lf 9150539933640156676168) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832853149) (lf 7453115184498247565320) (lf 14832853149) (lf 14832853149)) (lf 3506497)) (node (node (lf 32437539397651) (lf 1026919677798334516) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115691421881) (lf 1117010363385987158) (lf 106115691421881) (lf 106115691421881)) (node (lf 1108016365720846502) (lf 7453151215494289850380) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3383707)) (node (node (lf 10625612834976808796176) (lf 8486367065097252634678) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1646665) (lf 1103490770289606676) (lf 1646665) (lf 1646665)) (node (lf 974951) (lf 6272613645666841002010) (lf 974951) (lf 974951)) (lf 116553870163979))))))
set_option maxRecDepth 524288 in
private def p26560 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15ac74d8c429e97021c7a5806103ba02dc773867f06ea19441b586bf060e09a27a5c0e301c2313c0ae8bb89e93021403082211e6e0a5435e87790d913bde77b86be9e8f018479b4f4583a2068405b80951e8719ec3bb86709deb118477a465b8e2202dc32d86848cb31aec36186490cb2199438780069e633cc41344f418cfe02da79fc0b70cf619fc32486510cca1c2c003c00700e53cf63b3870a9e771b641684f3984360a6279bc22104cd3bd604486231de93b8e07b8ee30d813cd631486250bc6175c190839106d53cce1cc84bd07dd3cc635f86510cfe077405b4f2f805a0a62796c1b118a13cae311845908ba3ca66528e9b19453ba60458ee89e4f02dc33d86490da20b42792c68f027d3c8e07780f70dae30d2790cc431d36311278fc06f000604fa78ec7790da53c6e047846101a93c5e78880b69dcb3b9405b4f138ece1a3a788c68f1def1d9c33f4ee58d023b8e748813e8db3196436c4edf83ba07846044007800e0faa74bc083010a30d2670c7770d15193602f864c98db017c01d80df180f01bc05b8bd19dca19925d9c4bd028d1a763aa869c8cab18942df415998da2ecc2018c6e816318a4789808902b202c416482a306db08ac14c43158abe0fba058c15918e6321c10e80610c520c5405280b1039e32ac15182c506e60dbc18383751d2d0c56655815918e6321c10e8f13011218a415182c5053200b436b8c49010633a418a80e318ca0e0c66043158562018405b8ee70cfe0dd4328836b0d7e0c1c13241599e260a7464b8cab010a0abc0ac81cf03de07a46178c6519d2017c07180b70cfe194435f8315190e3b9c7758375060e0daa18ac159039e3c4c14e8c97010a32ac1578ce903de30bc02f81e918ca038c05b867b0c921b44167837506da0daa0accf1319560a7464b82af010a05640ce8f0318920c54164837306de0c641ba8c2f04fa017c0ec8bd101c23b8a18accc1062a05dc63243159e2632ac78d8bd101c20a7464b8c87044201840ac819d1e0631240288f110112028c1578085062a0dac1ba82cf0da2192422684490c8e1b1c6708ced052600f41cb817f00290566789865518ca06c46248ef7060e3c6c5e8805d19560a7464b82af02b2192434586bb1dd6321c18c8c2f1dbe05a60ec813e82b33bdc7898cab1e362f44070805d0caa319414e8c97055e178c2eb86650da201bc0ac82cf00720dd4603836f02d20b2419041b183623c0a77bc65518ca3bdc1b5415980ba056477fc06f0072301a32ac6551e362f4232acf13053a325c78b82c9190e32ac15783150caa0daa18acf1319560a7464b8221055e0c1c77f83149e370a046604e97859e3a5c1324f198eee1aea78bc1f30c5218941b9836f065a0e4278ac7790d313c4e31482a7055602341628f0e9e2318a405c80bf01d20a9c1558f0f84520a62786c7770e0d3c2e3bc867c9e131a743aa871c9e0f1ab41004f0583fe02dc77286ac9e07188c780c08b032d3b862f185d700ce01a41908ee09ddf1924332806e870707a41c1836e8c9b03dc05b867b0cfa19fc324864d0ca21ab434c868f0402061c28681408cab0dd432a46d783da3b7232ac0e31dde07fc35986550dae0b4a77fc06104ca1aec324866501c23bbc77f800300dd3bfe030813f1dfb0994348c6910eaa1b0277dc13f00de3be634587770cc91a1e3bc86869def0e0c6604ef5889210ea76fc0ef01ee3b7a779c6590d853bc636180b70cb21a0a774c6231dd13bbe0e7862303a2074c6248c2f1ddb022c7744eeb8442099218ac315185d3ba6082819a9dcf0b3c05b86d11dcb1ddc33d4ee3859e1b44324867b016e33a6311845b08ae33a474d8cec9dc3032406583729dbf312476ec6231cef022c0cd477d8bee39da331c5f70c761df433187691d7d0db61898cc0862b0c54660436b86da033c1b54edb859a16ec068836e8dd318941b285bf08ca16ea330c6610dd13ace17b822f9d661baa116c22d045e17aa76cc4a31daf1ca430d865f8cbe1dca76ac15106413b4e2fc858d0c2d3b460c081a69d9f1ca416c865f0dc20bda755ceab0dd53b3617b8ecb8ed61b763bd86dc9d931dac30d465d8eda197437e83789d8f120c2514ec5821a0bda761c5ed0c7a1882760c5cb05ed3afe2fb861a9d7b1c942514ebb86f60c3c37cc6f90dcb1dfc3724eb98e461dec39e4eb783f60dea36fc6df06f6197437e4eb58efa3ace3bf86da9d630b5c17b4eaf89fa18da392c76f0e491cbe397877f0d411cd639a87430de53ab63bf872e9d571dfc3b4472d8efe1cb2753cea70bd53aa63b786de9d4f00b401785449d4b0d3c31b4ea38eda1dbc39f45578bde155a750c60306be0c3274fc48309413a7600d802f07ad10de1d284369d37023c23383a508793a661688e978d761ddc3684e9580d60fdc30683f49d271c34748c7550d213a3e06380cd00653a36035846707e93a2e05d80c9043114c60678218848f04841238032886f023c23384368a5714c429586369d1313a45e64e878be609542ae4e81811e0e847404e8588c601ac208839f07ed3a0e0328463082e0fda740c44708c210da73fc463082e0fd273ec25f049600ca73dc50b06aa18da3a2c77b0e8939e62bc8e689cef186431d8e758ed239ce3bf877c9ce317ec30d4e6f8bfa186a736c48f092200ca735c2df06b20d0a734c22b058609e2733c3e70811) (q (ReplayFast.packedGroup 6 0x30c02e8623057231b462f8e9b087a318c62e8393097a3dc620283e899833ec4345817d032e07940f681cf010e33042ce8c8f189e0b04646827b18da319a660c3070d1601747b88fc70abe3ccc639857918de09ec65b4c7398e609ec6604fc781a2033c06482790b76089c6394f71810e3ec434581e503da073c06880cf1f8e16ec0438fb100ba157c7998579199231747b88c909f8f33446328c971ee30ae4636468b9dd23f140f68c2104c230447d88c150572079460680df039e017404280b70cfe1d9c385867b0eee19940038639185d001e06880cf00ba16ec2bc855f184e30b4202800684c33ba40f6868b18420af40f28c0d01be3dc42f185d704c20c9402e86290c4a0e3460c83770fce3f1a345c1e500da1a2c7e7c0df1eba3142345cf71039e1a2c15e8efa9e73033c0618eeb04ca3c7e79c8c4e9df7017478f87390d86099400780051df53c7e02e866d0d263c7a7e4c45f19d13bde77b82688d173dc40f681e5039e030c02e86231f06315c06f806f0cca19a43bb87670d161ac409f814501de14547e44fcd8c460d6c4f34fcb98be3a6c62e4fc9833206741004f719ee207940f68ee900ba18a43128c0d1842037c15e838d1f7e0ddc7e383630fed3f1e77481e5181a07b461083771f8a073c7734eef9dde19ea7e2c62308ae116c6148e9b184d3dc60f281ed00ba0c2c7c18c5701be01bc33286670eee1de433d868b0ce63dc47e1c2b119393dc60f681e518ae037c0e7805d0c463dc45fd80f1028212f46648e9b1996021c7e0c457016d3dc60f681e518ae037c0e780d1018601743118f8101fe2f840cc8081033a02dc22b845b1ee2332a7dfcc9d061630627decf130d351b3639c86cc9e1f02347874fbb887a32927dcc68507da1c4637b87109e873d0c05b4fb78cfa02da7c3c0df01b231347c38bd89f6b03cc0788c331dd230427d9cc89068232727d8c08d04550df67cb837c9f5f3dac0ff4fad80ba036404980711f573da433a4fa981ee04fa7d3c35b06f13e963c086ed8ef61bb27cdc05d01be074c0ff813f1e261ac27cbc76d0df908ae11582c305313e2639c865697a302dc5e880708cbf197c3944f598bee1862398c77b0e613d2678986ca8edb1dbc3b647238d0602da374cc3b1dd23082369c77b0e450db616c82f6832f188c3748fa51f123ba47cb8c9d1842017c3698c5701c6074c0cb80cf01a23d24647829906da00c463e843d0562332c04384571e4d3d260718085055e3d6466885bb0abe3c9c7a4845b18fa15e46644f5988be3ea20cbcee91f2e30843698c5703a6017c64e8fa50c52189c311819b032e00b4011802f01fe07347d38c8f1eb23e6c6688fa908a6116421e8cca9f530abc0428f529f37119407480d49eb3327464782af010a038c7d2862301a610f46658f9b059631f41108f589f37327464782af010a038c7cd8cd09f4f3ba461081d301c6017c31182990142034c15682c70876334466580871f37116479346d39f4a3e5c64e862303ca066c0cb81b1005a03fc0ce8be117f6020406e803f012619cc33887790eee1b4c3638f9b05320ab41684f9b97c2020464e8c8f055e0a54110821f18fa31ac13d8cae9f330a646474f979dd23e9431486230c4a3e5c7cc8fa7071a07940cd81b1005a0a9c14c82c70b7d3e667d286290bc6175c7cc4f979f4a18a42f185d71f2e3e66192831f04e20db47cd4f898dd230ec7c48fa91f2f0dd47cc8f969f53189431486e918763e247c78fa69f133e2437485e30bae09c47cf4f899f523e246194fa99f4a0db431482a304f630e27d3cf9914993e2637486290c4a09847c78f889f4b18a47d1c08d1f4302241534f898dd230ec7d08a4d06be3e244f64fa18dd230ec2f185d71f323e7e198831c9f3b018477582651e7230d27cdc27b05453e661b1835b14013e5e1af89ec9f233b2c17a46e98dd23e427cac2d905e93e4e0f683729f233d5461c4f8f86760e2a7c6ceeb0c93192435d4f8b880e00f40394f89866230e27c3c1e503613e1637187030eea186a774c1eb1dd13e0604586231f013e0e0458623006e00e45f08bfb1f0303fc0da81988dd307b477485e30bae1954166875306e60dbc37483209eff0b7c1b183449db730d42ce8c449d133a245d6415d9eaa18a43128655059a05741b5837303d20e420aecf551db6195416686290bc6175c312832103de0dbc1c8815d05153df62ef85d71ef7160c2dd4f7988ca0352791c2af056231d276dc655059a18a43128edb072207a41b986e984ea1ba25d9c05f19223c8c0f08bb29db70dac13a8eda9eeb017c7bc82af1eea3c9a7bcc05f17723254648840500ed3dd622d845717923dd46714f6588b6115c7b24f5f85b23d7a7bbc0610d021b0405b85b304d53c2e14a80b71e161b227bacbe7006e01ba7b9c62319263a6c6484f718c4610ec5f3843f006e02527b7c7670d7d3db607080dd17453dae3588f698ece19a27b3c0611ead3d966418e9b19013d8e02f80b71e22051a7b0c67b0c93192436882d29ebf0bd411783448dd71dfc375475386de0cb41b946518d7e19443a985b697cf188c0478e9b087611245f34f5d81c603845d84f5586763d527adcecb0c313d6614a8f1d8d923c741684f57807201ba7aac33106d53b3676686189ea7038c7934f518bc6175c0f4838306420dca7a7c7790ce53d363118c33188a) (ReplayFast.packedGroup 6 0x313463e81590106037c05b867b0eee1b446378c76827b325c06880cf18ca16ec2af820b03ce02bc0e780c300ba188c09e8c3101be30b477182990062086c21e8cb7010e3112771ce97186a088465b4c2d8c46115c22d8f20827b325c06880cf18ca16ec2af820b03ce073c02e8623010604f46768c2d196e115c22d8fca99db033c061821b04423f4209ec083027a325c06880cf18ca16ec2af81cf0186017431185df0bae037c2c183df1d3633b410d800504420a647b98457180d33b665b826708ae1aec3bb86d118de32925f7c0b706ee3d8209ecc9701a2033c63285bb0abe082c0f381ef027a073c02e86e918ae2fbc04180df196e33a6311845708b6332c74d8cc8992f082c0f78c97057a3f0a64bc20b03de31f41598c7698cb082c0f78c65190f321c15f82c118f9321e64382bd19a13196632820b03ce07bc05781cf01a2033c061805d0c52188c3128ee3190e31246688ce9010602dc33f87670d7e3e1c64b82990062086c21e8ced09d209941838f35071a3c927c3c0af1892020c0e7805d19d202dc33e87790d920d0411082929dc731941058ee308be073c02e8083016e19ec3bb86d103de18e41688c9c9de313a46524ee3841607bc05786391875319610581e71ee930b60708c50841704f405781cf00ba3024608808304163f147718c2f057e31942b38c2c9dc704f40578c0901a2033c6088fc50416020c0e7805d0b76157c5ec8cb70562306265bcef104cd319613386c30e721a0c05b8bd981c23062105c0cf0186086c1108299182904f62f185d7027a32dc7718bd906ae0c2c1928c6506ae04f405781f101ee0c2c15e80d1019e030c02e820b0682083413482650abe086c2dd829918db18e464b420d839e188c36187390d26051c28a851d1e4a083451446498c9209a2632c2bd015e033c0618f9d0d761ddc3688c3701c20b4a105c6230416279a5ecc0af18ca30ec5ec8c57196e2fbc09e85e30bae0c94771805d1f6a31b46688fbf01c23c7a636c0af1876020c09e81cf08be3efc15f8c6c9e3f0ac406880cf0b76157c324826698cb033c09e8bd91dc632dc7a88f9901a2033c061805d18a203847c38c650b76157c16986d50ece1afc1338f371e3d3f4614c8c4e9f0f16a432a4ee397b204f405780cf1f0e3b8c61d8f5118613b8e5ec8f8706ea3b8c62b8fcd82ee32ba3afc77b0ebe17327dacbef01ee073c02e86231f86099436187390d26051c25e8cc91d36332c27485150a5e28a2771ccb717b204f40678f5106d60c1c7718f9985623142771c05d039e3b8c79c4f87996e04f42f185d706ae0c941858357027a02bc0f88fcd06b6082e288820b13d132de5ec813d015e034406780c30c46178c2eb85e1186631347a8832518fa32dc79a84e919063a6c21e8c81098600c425e829918ea0d044f2c35f13c93cd61af8fcc996f2f646268159019e04f47a88c7d015e30cc04181cf00ba31dc0708cb69e4b188c4fc8363148d31b602e80e11dcd2f665ec81f3027a3d5479a468b80ba1a2a5f7c0cf0186086c1108f9897b307cc09e80af03e101de02e80768d1700ec03742618b7632aa057c1cf01a2033c061862303da0794130868b015e3c9463e8c4d18da31d414c802d0062066421e819d1906021c5ec837718ed2f666338f8703fe3e6c3598fb50eaa2fbc33b8f8101262f62792c0d1019e18a47d88fad1e4a3f3e22b845f08b633a42dd8579062b0c546714fad810a02040438bdb1ee33bd46494f259f6202bc34581e503da073c02e8f71191e313c06f8fcf016e19fc7d6876700063c927e7cfb11f8f0acc6444fad83ca3ec462780df19813dc67d680af0d1607b40e7805d1ee2000c7c1813f05723c5a7d6c1e51eeb01b47e74f7183ca01b47e781ed1dde073c7b2c05d180d3bbe15c82af1939330602e8eee97af2f5c7c08bec997f15e42dd40af84c207940f681cf01a2033c061805d0c4602bc7c38c7d189a05646368c75053200c421e8c83010e31dc1bb8cb785663b9a636c26118ce05640f68c7d1f0e073c02e80850572301a633c03700722f647c08bee8e0f01747c541598c463d92057c0d1019e030c3118159015e115c22f845b19d216ec2bc8ce319ce10ec21e8be7088e00bc01b8cd50332101c0ce8fac82b307940f6805d02b21c1c3bb866518ce00ec6368cb718ad31b6633803b02b21c1c3bb86651f62079402e8c6d189e32de06f806e98e70b0464b4c6d82b21c2c3b3867f03ca073c02e806d010a0ae47e780b698cf056438587670cfe07940f681cf00ba31b413d8c6718d6312c04282b9196d31b60ac870b0ece19fc7d881e503da073c6468c6d010a32fc6354c6d83da1a2c7d88c8d02b21c2c3b3867f0e0e1ddc332830702fa065c0f281cf01a2033c064806d044e09e46368cbb010e16746398579197e315c64e80df1ee932fe02e82b918aa32de06f80b698df0ddc1694c6d8c520c5677a82a682b30c1c34580d1019e0324061805d0c46330418a8159044e09ec13c8cbb0abe3a6c21e8cbf196e0e4c20283ea82b30344061805d00da188c6388e9b087a31bc1c983a1097a05641f44c679f62323413d8c66862b1a2c02e81ed060e330418a8fb101a2030c3118c6d19263dcc21e84bd192a0e4c7b8431581a2033c06480c30c46332c74d843d199200c41c984bd062a09e2636c08519821a2c0f281cf01a2))) (q (ReplayFast.packedGroup 6 0xb4c79a8cce815f0f7c09e8465015e337464781db1dee101464a413d827a19520c1c2c5030504f609e8083000e017423282cd03060dcc2dd8c89060e157c6548ca318ee0adc7984ca9800e0b3423285bb06e6177c2eb83df0b060c4c64d413d8caa32740ed84651dc23ec41658ca3191204f42028ca89dc3119464e81db0042020c003805d0c4630e405b867d0ef21a6477a8f1117ce32247d98ee09deb32740ed802101060f7c0578fb3031203cc07b8ef49e430d0418589e69e23188c7944efb800e2f9a09ec08300ba3bbc05b867d0ef21a6433d87770cca0a3c0108fb302793bde041805d016e19fc3b386bf0cfa1de434c867b0eee1b44332802118ea323c0398003000a0624132835905a52ece1ef8c93182a0e645d984bd0d2a1c441f44cab993a18e46554ef59832056c5fa4b6b8a2a2daa778c4bd02813b8e77b80b69dc3166c54347198ef21c6221dc08f087504f609e81889db7017405b867b0eee19940398005196d33ae0af831c99cf02dc788814099c70f7c7be4cdd8bbe175c1568f7a99b3188c21ec08f0879335677080d499a30b2c0c24c8d859632fa541c05d150531b61858efa98730acc15e8c7697cf0b1c0c1402180421952058c0b119a12f86230843c8d8f00dc04b4185811e11a431181848523038422a865a8043098406980c509d2077401080830c461b1c74d843b088e11d4239829117c233542038ce697c310142018cdc97b3038406c8bdc8d8f0b1c16582ad00ba324c6528c8301c208842dc8ceb0c92338c7428cd9007a101c03986650eee1b1c149464981c2116c2b4865a8523144452c4185887a009c0c24261800e11940c1826105220354034806b1ef90a463148fa08307023414c80250305098631480e9054d0616311808f17c210ea0c1c629011a0a6406a822917b104f60018070804306040c1808300ba008409e82ad059a30e467480d9006e3d0c049413d88ca001c311813d011e10ec21e8477004e035209ec4650b76157c01084e9052206140c081830106001c7908ccb194a33ac1b9836f01c20c1c1ba8f9b18be3d447d88cbf1926338c157845b0cb500862748623068204f40128021004e032c066829904c10a46033800700ba188c274813d05223b8c166837306de0c1c18c837508ca31b42dd8e9b0abe320c65280e105621922148c067027a13a40c281810306020c003805d0c460f7c22d8be708ca31b461c8ccb01b200dc047843b087a10fc1c980950cea19cc3b387790c9e19f400a8291016d31b623285df0bae0b341b985bb0632160a5f3c067000e188c23280af1926323c047843b059a2f8623b80d4827b13a40038629068204f4646808d058e0a641148b1119c6118c06a8bd981d20aaa588c08d058e0a64018862308d210f2541c55f196d04f61a084e90302060c041800700ba188c1ef845b027a03b423280af19263bd4047843b01b200dc06a843f012a0ab47a1413d88b60f7c274808300ba188c23280af1926313c77a808f0876037c01b843f1f8e3d12057c4650bbe175c046822b058e3dea003c0af000e038461b8c6d1de2001c06c80d117b22f9c79f81e90c462c44543813d0c723b6a09ecef10c462c4479f813d14f214542978a82827b073c057813d1f623a5c7788f3f03ce07a463680cf01a2001c0708bd919463cac34d87670d1e30bc07b805d09660502588cf3f03d2033c068813d000e03845ec8ca318da0d0466880d917ce332c2ce8be119923bc405e8623082a14bc588847f089a33142038cce98db033c068813d000e03845ec8ca31e7e07a47d88c6c994732fc6514c3997c213a461c4ef597b613a47b84bd98bc23cfc2eb81e707be130c0f4800701c204f47d8862317b23bc47d984bd14f13bc600380e101b22f7477a8ef09e7f3dd40034f2b985e334407b8341031131b66368c8e8d0b1a1405b4f2189d230a2771c62319923a6c2748cca9db716746654c9780ba0502639c4bd07d1318e0cb8edb189131762ce8432862b0ae46394297987e00f4201807084c310f46494007827a02bc0e780d1019e01740038c3704c232740f78655183216ec65f80f70abe32a4651840508b612f40a08e9307d9098609e800701a2033c1308f2b195632fc22d8ca284c304f47d8800719120ae40578c3706823a5c0e780d1019e017431180b70cfa1de4364826119463a6c6528cbf1956167414b4261815e04f47d88e97000e322415c81cf00ba02dc33f87670e16034406186231952101413083eb07260e647dd426181a2033c2af856504c1001e09e80d1019e19542dd8579000e0c5462e465b880a196a62ec0af027a3ec474b82b3039e308602e8f26862b04f47d8862908b6115c18a465b80ba3cfa003c655027a034406785bb0af2157c00380af1f623a5c0e7805d0cb6313c62b8c6318ba0abc0f7840508b6303405b84bd1f71196e32a813d01a2033c2dd85790abe02bc7d88e97039e01740f381e91842082c6678cc9080a12f422d865b07d932362748f7298cb19ec05b4c399dea332a003c13d1f62034406786291f9e18942df80af027a3ec474b81cf00ba001c793820b9dde0acc64740079eaa04f40f781f31f6218a4312839106d60c1c00382af1919001e057813d1f623a5c0e7805d016e19ec33f87770ece1994385868f000e3ea461c413d815e073c02e820b03de079c64b813d1866) (q (ReplayFast.packedGroup 6 0xc2c106415f80420b1c0468299043630e40ed808302be320c6528c5f00c20ddc0718ee71e3e060a0afc021011a0b1c14c815f01a216ec3128629071a00c40128c3903b6020c2ef85d703e2058c0c28583029e39fa0c2c4570309058e0188025000e177c2eb8bbd09d2160c34c81551cfd057e314808d058e0a6411482ab004a060c61c81db0106058c0af8185800e2edc5d88f5d00c22fba0b1c007177a057e0728f78804300840af800702ea2f320afcc93068232943148625071a317c1bb8623148e14742888a45099a2922010c163052605d400380211d12057c0c24293800e0a4c5dc42978d0202da0b1c6250c520e3414b85e30bae13a40c2869902c60c9214bc0070c462ee45de8bb11d120d04364429389d205cc0c2c6290bc6175c312831d07161a620aec62313da279c21289e082b3118c06a40979e86025a039c8e906be23fa010c5e30bae0c940038623176e2eac5e18e891e41001e0ae8021000e188c0398c3b0116066c0178bb3004201cc3748c3b17b23e0c0cb808702b231f47d88c8f04161674058818503c23d920c2c45308aa32346644159804201cc37481e100e632740108c3b0c46022c003819b01fe2fec5ec8f670cca1ddc33d82b1010e01747e04073800e05640398fb1041633440f186231d36023c01080070526061462142938c46023c0038293030a008402e8c3718123a5c62480e108ba02dc33f87670e16118466c8393074230fc2018c728527008402e8ee9186e3a5c62480e108ba02dc33d87770cca118466c83a1052d01ce0f18c390c46056474d8423004201cc7888c43190203847748c9480e70564311808f000e01cc0c2c19b005e2f82039cc3900e6108c010805d189230dc6198f4d08ba03842308cd9074230fc2018edb0cb2002c13340738c463a6c010800700ba11a45888cd9005e0e8476e8c3f186e310c6198c35007a100c07080730cca1ddc35d8f370ad2311a0acc021032e05640c28fb1100a3ba41498159030a3ec440286230116001c0cd80ff17b20c5402e8be71802324c01c808519823f2405b4be782b206147d888050c46022c003819b01fe2f6418a805d010e3f0401081971f62017433d87770cca2f9c2ce8f5717e12f9e33d87770cca017477f418583c605646438be717b23ba46448159190e2f9c22b80870c46022c003819b01de2f64774805d016e19fc3b3868f030a021c610418580ba30640c28c7697cf00846248c37188a021c22c81e301c23082541c0e105a11afe1bb81fe84c3098461741598042001c31184650d7e056403482cb191a310c0458f030336035407f8c6282b3078c2328be70116001c7818bd90c46066c01180ff19460b1c61c805d150631d4633808502b2301a541c4650d7e2f9c0458ee9000e3c0c5ec86230336008c07f8ca3058e00bc61c8c15192a32ac5418bea995710541fb4a838442021422b8a829947001c63180d4992b31b46134c638c52189c64a4c1598da30525f3c021188a00840038be7186a166c0cb46bf88ca001c31486270c46318c0458f030336008c07f86bf0596035464ac0ed192303a40e646bf88ca318c77481e317b230e467182c70d7e32266418beb98da30a25ecc00701be03847968bd88d7f0e6422a80871872188c0458007033603bc774805d016e19ec33e867f0eee1de43b386650c961a3c35f8c8917d63bc46084beb8c46022c003819b01fe03bc774805d0442005401c8beb06163baa644c6230116001c0cd80ff17e23d9c63a4c6388ca008461b8c450566021c63182cb0b76157c62381e30521318e0108c37004230cc04382b303c61924623420b9dde082c6444bb397c2332a402c02118c50e0e1858ee48527077c6178c2904c3167460a4185861604fa09ecf0d0cc902be0458f2f0335008600380af01ae037c070802117b231440448655059a11941c18cd4804302bc0708cab015e03840108c9d0c5218945d9800708ca02bc070813d193a0d04010862301ae2f64044880501aa0b2c06f8c510bc6175c65140af8caa09840578453000e0b341b783730b760dd41838c91030a09d405a8c950526056264ac4571949324616680070306061422b8c9284c302bc1308fc88d930ddc52342618d920b2c13046c9815e33a401086290c4a1b245d9cf8f0d311b262f185d71f3d1a6679a8f2486330ddc792418388a62f9a09ecbe7191102be32a80af059a001c09e8183055e0dbc1ba808300ba0774773429380ba3e320c1c007015e0b341b9830700ba11940c28183192a0a4c65f8319192210145d94293827a001c05782cd08ca060c2dd855f030a324c1b98307010605f402e8c751e463b8c7a58ede815f19540ee808300ba04f40578fb1041602dc33e87790d921a641658cc5052611942dd8c8d0abe332432d8cce852700840418292998b0b2c7d884650b7632342af8c910cb63252654c003189f017403740af8caa0774041805d015e313c77780b70cf61ddc3328ca9199231f41108a831d0a33147c58cce9953020c02e80b70cfa1de4364869900420a4a627c465000e313c5f38c8e989f0774232813d0042020c02e85e30bae0acc05b867b0eee1b4477d82d318de3cd46278ca399d60c92057c0af1dde04f4010808300ba02dc33e87790d321b246518c7d05270d040c4800f0525328e33f87670d7e19ec3bb86d100ba3bac79b83070ad2) (ReplayFast.packedGroup 6 0x1d8e10080950ec33d3c357475d8562159c2db475b8d1219d23acc69104d11d5e7b582008eab0b641a1475188c608aa3a7c1411d2200523a5c46308fd1d26332819a87b300c41ec47478562159c74c80e68e8712f40a347418d2e3c1a39dc1411f7a061a39cc30706d11ca6235839f07e91c7e166846b01a91c5e1a781c68e2b0b341b7471399c205a2385c0f703a219d433b8f130b9a04fc0ff830706ea0da2382c6750e073da46274701873e0f6a37bcf3b0cd91bd677c8c4e8dd3313c77c81688dcf0abc10f8f1d05290c8e076847e86370c6c2ee83228c9b077432646e380c232da364c0611dc51b1e15f8f768d87036c7a24291810e0a42324c2b10c9119660318658848f04bc12346bb810e317235cc4571e651ade0e98c968d670204363407580ba01d2038c05d00e109960308264852b021414a41878106061a0c4c08303110fae03183ea81270204049442f810e10ba1f4c06307d10fbe03183ee87db018c1f6426b80c209aa134c06104d1051e02f81468283017c0a0414380be050a0a2c05f028904fe02f813e885b021c2164431810e10c204ac081012910ce04384328d571dbc3a346a98ede1b9a351c77b0e3d1a663bd86a289e31d9c27846898ece1a2234bc77718c912c63bb84b08d1f1ddc38b46838e061c02340c7030de919fe38186e28cfb1c0c355467b8e861d0233cc7430e5119ce3a187148cd31d0c35446578eb61d3a32ac75b0e91194e3ad871289eb1dfc27a44f38dee13ca327c6f70eb1192e37b873a8c8f1ce43ab46278e721d2a310c7390d7117363aa86b289df1de427745a78ef21c122aec7790d6d156e3b285cc8ab31d8c2e644f78ec2173227ac75d0b9913ce3a885a6802b194c00a44f18c9e0052277c64b002912c6323801480df037c02e806e88730b1414c416981ee017c0b4442b80d639fa214c5ef0ab10c062f98300860717cc181442780d239e2212c08f087109e603482788533023414c43fd8c4613c21fdc62309e50fe631184f487ef188c27743f580d60fda0abc06702ad028e04480a2871f17bc2ae43898bde156a192c5f109610bfe2f982fe860b17cc18242fd8be60bf218cc5ed0c41065604581948327022c0c941998116066218ac62309ed099e03583f884c301ac1fd422b80d60fd2106c3a51d19082e0348e68840b001c5e641c5800e2f220e1c007175506c61668f7880df3ebc03741af8cd21d9c36a82d2833703847b34185838a18d40e1417382e606840cf8d7e82e736740d18dc881630acc058416383b601841858fa882bb01ac1fe40b7871e18bc1c440418eee1a5a010c041197600840208cae8043008405b8175035d02de0208caf00420104043817d0bc6175c774831f032e1894314838b0d3210a405b8fb1041605741058c9b18aa077c02f822a82bb021c7748c0d183209841bb8162816f00840be85e30bae3ba4020831f032e1894314838b0d3210a4043820d187202dc0e78c9b0456315205bcee902fa065c0ae808b0c52189c3118f03033603fc04bc0a1039901060108ee9000e025c5e68ccb194a30a413f82811872017c6418c710616087413286c30e7219e405b81e503623c0c5f4819d010203740208092816f008404b8007179a09fc641828118e208746658c391dd230a402f830b04ca1aec3bb86d1194a317c058c0e318dd025e102827f050205cc774820d040a021c0be80970dd231f462b8c9d199e31ac0e982b101c6087405b8edd019e03446748cb70abe159c2dd80b0816f0874158808702fa065c01780ef01fe2fec02280b7196e099c2138672816f157c2b48e831991025e3128629071a3ba410685e30bae0c94043817d032e30e434c84290856109413081df0caa025c6288c4d18960c2c6768f390d861ce43418657016e03745eb80f10629025e0ef8c391dd2083404b8f8104560c6204bc18517de2f746348041012d1956774820d187209840458623033603bc07f8655189a312c5f6830b043a01141328673802a3e2436146558c46022c0cd80ff1e0606740ef8c391dd2083418c80e306ee3c1218cc20d18ee2fd46348fbf043a3bf432a42619dd2303460c81d50457038c5f74205810e05f40cb8ee90116001c31485e30bae18945e18bbd175606bc159805f03be0e347ae8bb1040a0ddc11583251dce10a418c41af810e079478181af033a06c47748007177a2eac7b68ba3174e0acc02f81df007e024c33987790cfa3f020b1cfb100c620b4613816304c108160438ee9000e2ef47ae8bab1762017c0ef83770d022e9c0788457016e19ec33f87770ece1ab43478205027e0504183850d0d311a063148f81054d1956078813e862b011400a4293800e2f020aec699084a30740ae830b18f505760ae89f2841b017c0308c10804300847d88629041a09f4151420d80423ec4003820d04f62f02106c6290545052e0a5810a830b038c06d8bdc82c711ac646402182c6008400381751759058e0108c3b186630e461b8c3101c6311404381d500c230b45f7402180423f340108ccb02c631f20c1c2c70b75058e62b81d10106115c64e80e302bf01841588f2682bb0d6c0ae402180421952073c06104cd00863148021011a0b1c14c802504520aac0af80e71ef2008404682c70532057c10d8c390bc6175c06881e70b760c942af817503ce001c5db8e891756018479a826701ee)))) (q (q (ReplayFast.packedGroup 6 0x1941454f038e5619fc17d4eff83f6149a77ec45b00b6078425e878b19530384158869717e219946544efb867e22f277bc2210dc53bd615b8f469de3140c1eb4eef8176005c63886369dd73dbc07348759eb63ac242cc027002e17c42f783da906f20dc42c83b310e935667c2836c9aab35642008d549dd31dac36e8eb09dcf135c1eb4ee3844a088c27a4ee18c2e13d43b44edf8cbe185a76dc8b10b4222e275ec53d085119ce339877290671ee40fd88329d772f5c3324c6d857a31b22c2c6dd05f516062c285d90b013abe75784070806396a757ce57080a3962752c00d07dd380e381871a8eb706943ad4d9b8326363e6c78e030346366a6c7c1a5033e363a751c65f1d3d3a6601c80f10dea1ada245c48b0a0e31526dec60d1b793a5e3218ea49d2708746ca4e8d873210b2637c1d918dd3a2606480231ced06de0db81929d071b7417a4ca5994a1872691ce8319ea068c6914e83834a067c679475b812a1d6c08d4bf597ea01c25d9c013000a2eca73fc1f302f50d2e27e834a976f0e545db4e7984d61a440a34e698c46033405d8eaf08fd37fe3038ec28c7f032c064806900ce0c6c305863f06dd025e1aa80969b9313fc31b4dc580d2019c17383209b7b01ac0348d9d8a7a160a6cac2b10dc5196632c80e683b707640ed8eba9b130afc0734ced81e6068c0c3473b83b203dc0cf873a99d7304430e4ce98e4a1bf2673c17d0689338e39781a89927170c2e28c9291970ca44654cdd89260fdc43184c299ab14f42ab4cd185d604a418143cb86aa028415343bf877e0f2c0194ccf86be0dea665cd3d1c7a100c71f4cc99c6e39042ce8e44998b0224046825b0551320e044808d190533061268304997f01f41464cbb811e022c27f83fa996f0cec31fc63f0631085e10b83908ab3156433c84a0995719ec2934ca58ed61b741b64ca39f0a0bda64ec2510549326e1b1877c992f1dac36e8f94990f02346438c970342068c6e24c97990e02240468d73033e365264ac48509450fe6047808b09f60fe2649c4a3191f0bdc646c67f0e550fe624683f899070d44641431589260c52644c34d1f45321e044808d011636246ff81a51b792f2622a8bc8990709341544c818bfa0c3c63ec61b0cc21dd21a5c5f3069531de047808b09260fe263ac34d072108c611882330bd531ce04282af0e4531c61aa80a28963018410e84b087db15ac1f64c6f81ee2fc2635c4fd112131a604384570d2d037606e80e319e9319e0f6819298cb17fc31d4c6383d2035262fc46b04c1217e32085be906f317c41b83b510bd317e1dc83b1109131766088e6e98af13a421646cf8c9e1b3a60ec57904f1306634e867701290b1604682c501a9300627f81ca97f703c407b8d6a97eb13bc3334bf180be339a5f6c45d0aca0faa431c46710c5232e173835305fd23260f682c506d1132e26284cb07ad230675486fc812f142c04b48b7849a0bf2451c5010c6d224624983fc888b1114465889109c222da448c4451196134c28a889090f70eb4250482b8bda20aa431c3a507e90f7605082aa87ab0f5400f83dc905718f431b480f8bce0e22222c4451181178636984a0888b111445b8641101e3afc3b58731088a22dc60088c910c617842f7882b0c6d178604180870c46178445183cd17e120ae75f876b0dda2fb23ecc48d06491ec61ad83468d47096c18145e18106021c2f08623064a2fd2222cbfb010e3afc3b587310106203c351844510f62f7445184fd0ee619ec36986ed0d3202145f687d90f62028460e8c268fb3020c0408be7035620ac08a87d904b60cd41824445810e020460c8511114613ec19283ad079a11144314c55879a0c92628c151189b18442614c4b8c220c7a623c6430b7d30fe16b835f061d0d2e1a5863698770f341c44c398dde3aa41b64c378c22054418f4c2f8c8218da407c10d101e30bc43d480f821a020c040880f0f6206ac352876d1d7d203e08685f7026e1f6430d876b0dba203a618cea30c35203e1b6880e9833020c0438481091a3062399c083010e2f742428ebd0e6530be04180851d7e1dac37686d3094630762e58c1c985b190c1c8473f858a0dba39ec73d0e7e1b4c3b684a30b86186a09ac135064930a62a0853f0065309e251810d039a30860f9852697db020c042835117d930761a4880e983313ac4514c158bf6186c608cf9706f5303609b8302981304540d54c018106021c27c850117e92fee43188c98b4623225fac8a317e32f7443d4bef8dd61a82460c8c10b4223225f6c80f0fb22fae16c834897cf020c04081fb03512f86377876d0c352f7624284ea97b30b147c9470f80c21c3c79e8ef31e82002c0734bd7810e116434b456f873e104c11544f78ade195427b4bcd80a6028a5e4c399080a2eca5e1c05f097a1ae47498146978333843384bbd834a024a5dcc03d01c2101c0384bb7807a100c5d9c3eb176304f40384bad8092028a082c1eb020a064a3b0c0930ec208025d5c107032501be1bb81d500dd2e9e0ef830b027d2e8e79d8692837706ec31b4621806e068404a43a98a1218da1d3c3a9074e17aa0b1c30b02c61a44132423b8476188434949f38d2204fa416c46307e9201620a822a8eff1434100477b9f5602523bccce11e0d19463288f468eef036401b8c4e8edf034c23f47678a0e18da3b2c39507d106c60f780670361) (q (ReplayFast.packedGroup 6 0x3d3c2778cfd1dc633da227c7530a5214b426b844f0c6d20de034806500b63504698826319f5113e03285ef178a114441b419b88aa03c40348065033634cc5d78bb517760e160f084bd01c60ac45f8419b88aa0ffc06680bb00ca11fc227819b0f0e074c679838501c63542679c06900ca35441588d468f0f019469b438588aa12f45f8419b8196032403480650802066c6a08d311a9618dc2b481d301c60ac41c287390d911d4e06580c90ea60082102c0cd00ca009c043878719b208123c3ccf3010e01943c384490f1335842008d668f0f334c1ff80cd0176019423f878709ae34cc3c483b1178933ce040806519f610046804cd38106020406480650046334c67983550325334e04180870176019400b81b718e2112469343e38d1a3edc1f1814083372f3c2008bc4800f3c140bb81c507fe001c201840519a6066c2808e308def199467087a28337334c0e284051e0a05dc0348e2319a63c140bb81c50952066c06c80e11b2d066e0bb819b080a38a20cdc19b05621bda280c8590a01334e0e284a9007203c43d180df0de931fe67e86751e261e8a5f2c081010e368a5ebc4e708592e9e24e84e495070cc43f844f181e21d22131c03f010203c40e98cfd01b619d43388f1309e21a5c131813e91333c4c0a04501819a02ec00b844d08fe31c432085010c6d1e8e0f08749897a05020e2c06b11321d247578899095201ac3a481c500720ffc06680c90176008c297847f087e11346d580d9189e199c7a78095033a068c0c98e148eb7078409f474982ee0712381c40719a5071603581c50e06389a385c1df18d91c0e2548899038a01ac0348e21033619b436c82b11505187e06580c906d10a6e0e980df0ead06de0648023036d07160eb88990952037c01c83ff019a032405d806b0046342c23f843f0536187c3a4875b038a142c27e844b032a363c38584070e0619d467e8db28e07037c01c87028e17032c064806b00ce36bc6fc8e1919fa03c438586751cba3c4c5d341c5887e037c01c806b00ca071402d86370b7a1e8c2038c4f0cca199c7a78cfd1b5236d46d782b1088e2f5c6d847a3807236cc7278cfd1f56066a3adc10d07fe01ac03385ef0c6221646128cd317ca073407881a50eb60ed43d44749819a02ec1ff847f00d61134224844f0e92334c2038ce48e93037c01c806b00ca071402d86370b7a350c15f8749080e397c75d8c4e8e930afc06f806b00b6398c7278bd70e91187e06680bb07fe11fc44c806b095201a471f861f1b42113472384071c91187e033806b00d237bc0788c7f019a02ec23f843f01be00e403281c5034a33f43ad86750cee127478985cd0d6e080425984e50c3e143431b8e690a161e8a14dcd0d07fe033405d8d0b08fe10fc44c84a901be00e4035829b080e1c146d9429b9a1a0ffc06680bb1a1611fc21f88990952037c01c806b00d20a6c6d087058e0a33f214dcd0d07fe033405d8d0b08fe10fc44c84a901be00e40358c4f0cce3d3c67e829b1b5e111c6a6429b80d2019414d82869a9b037c01c806b00b6313c33286671e9e33f46d88da5056e31a2686c2a11a19350e73084071cc934360348065050d342e44c84a901be00e46868d0a9a6714a46174d0d8e061ac2685c525113212a406f80c900d6008c100819d1b36067c0ce80c90176008c00b80a30a0611342248d0b1a1a065405d801701461124281806b00ca071469985d307ed34ce05d80170146343e2818c2e9a1b01ac03281c5188230ba685c19d033e037c01c80c900d601a4033805b00460a7c15081931c3638247088e191c1a37941cb868b01e2341c333489980ca01ac0338d1d0952355c44c81771a66074c07881410d261b64032806b1a6601a403580651a86353415880e305a133f60d28cfc9a13043404b4d07810a08842774d05807e33f606d80948a03009c00b85011de11d8e0d2876291332264292806500d6019c68e8bc7038a12a41ff80cd004e005c2978d3303a614a429684d708ea0f5c7778d5f19fa011c0d280db04021abc2128f4f1ac6110404a48998a2a2262681c557113f17941924899895201940358d57021a22644588d650b1e3bea44cc3ff019a02ec23f84b3067e139428383cd064a123428e88988c9715a415880e30e1e0fbc00680131b2912a632584a900d6019444f8d551aad227e325806b00ca227c0b88d0a906f0ffc41b489f8952192c68180650802227a681c06502e2343a44fc1711a11192e44f84070c9612a40358eaf00d605c46ef47578eae313a455c665189d227e03584a90c96395c0b88dd88c9712a40358eaf0952100c20281711bb5148e291864b0d2912a625483ff0e13009c00b83d7019a02ec26b847e89533c140b884a88d73019c03281d703c2344a254c0650952019c35c84bd1a0610146dd46b989521ae420286b908b601a4033805b1b9e36ec22381e11bc2021c6548dd28d73019421f845b00d2019c02d8d031a0e111c68683991a1e15a435c87090e3210b427384e91d12341232fc65f0c3912a61ff84a9004e005c23a8ee689530ffc782806b00ce033405d847f02e236e40f084471bba115c6e6844b09520fdc26e83cd075a370444f88ab0b1e187433984089b8301ac2748e891b81373603580cd017611fc0b8844d1afa0cfc032806b1a1602040338db900d2373402d84e5096632a46e84f0580d2) (ReplayFast.packedGroup 6 0x10f2679c0cf01a233ca689c1ed06dd34460be8bea9a1b02841aa8d0b984e18721bec37d0c35341e2d08b8a9a0b172c17a4d018c060d7c31d4cff8bfa186267ec20701a933ee086817d0395309e285876b0ee61b4c33d8c2699f314dc2fc8ee099ef0d6c7ac8eab0ea91cd639a8bdc99eb3b2c7ac446988d20b1c67943ab87560e842ab4233846608a42144cf3853200c421e43c7878e3352678c3ad0aad33a630d86c38ed61b7436986c2991b32342514cd39f221872662c6df1d612d1e2888515168d31fe2c2876a98eb125c2f54b718a3a2dc2638cb990a222e3a5f0c48317c131262d08adc988b16844e54bc389062f0a117cbeb045e3e52621c5370b56167a61ac35b152d30ce08a8ec6983b0ed474f4be1822a2f0e2fd8ed8977b33a47634bb39dd239ba5d6c3d104ba0e22588c1e501a92c262fb8be0919716345c8485986b63d7a3e0c0070f8120e6128838e906f094421447af822a1eba3dcc0070f2d1ebe78184a68f13001c41c478783f6069a3b1c5a115891d862d08b088eaf10542c0475383ca0862384cb570b422d62382c9cb0b42273a364c5ff0b560d8c7bf8fa50c751b0e76084a28d7b16844c846bb81b61d8206ec0db01b91ae60f08bc282c70af40b142258bf608921f6c45d07d9116622c86ba8d6700fc67e46598c8631d2325c2cb1839187e0748c708b0f036435943e38106188c0438c451d36310c0428c351f6230cc5888c490bbe175c1f1452d8c4606640178f0101a210f40f680208a030d4466244c38256232a25dc80b0953020c0428bea87c715ac2c3844487c3181c65b43858c1e0c842f3858286ff0bd42e584a0867317a419042e197661962112c483097d080e4cf8af9022a24b2072c0e51759073624683fc838b0e7c3a841c38c7a0ce418c41b78a0a0d5461740cd844e09e200bc56b1b11001e0338065000e3c140e28017019a05dc68940cd880a019c0bb8de8802f06dc00b8007038a12a408683ff03e6089420184050406033417081cd06fe019c03281c300d601a431b85bd1b0e37c46fe8581034a15ac3d7437f80ce112c6fd42e187fe100c202806700ca070c2808dfa819b0ffc06680bb08fd089600b83ff019a02ec23f84a9000e019c03282e119e206940f981b7038a04340e6837f089608921bfc06500ce01a468a8ba9038601ac31b85bd1a4216042b487ae839b142c0e642e1800e0714032806703860ffc2808225844a346a0dbc007038a019c03281b7080608962008d20836f3c1400b817700ce019400381c3038a12a41ff80cd019602ec034805b004a06dc68a8d1306fe346c23f8501087e111c6788d1f007e11541cc8cfd0ce21a3c21684e71d12344436182b70532345a0dbc40500ce05dc0db8de907fe019c03281c30a02033405d847f087e101401c80df0e0a361a0dbc0671bf5005e00381c5095206dc00b420380ce216461141b7880a14bc0db81d700ce37a20dbc4050a5e019c6f4840508060ffc03381b71bf6019c03281c30a02361a0dbc0df007214940d28756802f14bc0338065000e070c0e284a907fe2ea468986b91a66005c669820319e1005e22d806700ca070c05d80170a0231c40db8d1b087e112468883951a3e03cc0cf84e9085a3c240c3420380ce0194003852f0d72344c29284a901b606946908065000e019c0348d15038a15a422d805b1a32192c1588d95097612d414b86c905c208942ad85cd0cc2080c1bb830e86ff019c03280850102345c14f8cf084c7141c19242058ba6173c261419b890a128206ec03f0ec5009e35e8264800f12a478281c5000e009c0cd826307fe05dc384843f007e03c4034806501ba31fc69440dd8122019402d82051a5634d406e82b108aa078402d8205007e024404080f100ca008c77283e306163d3c6978095033a319c6914205807e020407881d301b6081467e42638ea605dc07883ff00d201942808cff19ea33dc0438455070a33e20cdc3ff0336009a102c6751e9e3c4c1f18141016a0f84131419b888e1c22013c0071e0a05dc25480f1038a0ffc06680bb00d2019402d820503360dfc0e9802708fe10fc224852d1a82352c67d82b101c606946828f4f07c514b61ff80cd017611fc224843f008e12f40e980f100d201940a0868d1e9e33f467b8cf90562116c227438389861392013c177040a0dfc078852507060e540238027087e112422d806900ca016c2968d3b04c633e2296c1d301e201a403280e30ec60e1467b438383a601a40328d411a960ac407184bd08b62fc2013c0cd004e10921bfc0651a6210043c3419b838a001c1028f0502ee12a4078806900ca016c0cd837f08aa14b46a08d311a96356c15881d301c60e0a296c065080234dc20080651aa21004078806900ca14b469f82b3097a113a296c0e303a603c4032805b05623b941858d5c86ff01943c4419b838a001c1028f0502ee12a4078806900ca016c0cd8d351a8a35846a781d3072a011c07182b107c63d3c2778d07043a352469c829d177a33fa0cdcf0506fe066a227c1d301c62fc21bfc37f0662187a0cdc1c5073211547828753000e08140bb84a907fe033405d80650336113c23f843f08a220dc28584fd0a0e011c2008e891a461e6c24f83b50f521e1c29684d3097a1e7a296c1d3000e12a407883ff00d2019402d84e50f7212cc6de861d02821ebc3b4868d0bf2))) (q (q (ReplayFast.packedGroup 6 0xa2428a8511110521c628a883c908b0cec78248418a2a2252411c51110811fc608a84a68f9f134442b438589a21fa2144c007108a0a242688886851301a4032838505121f3a1c2cedb10e222d41c28d37117a01ac034853d0b023c8c2d487f105ae208c185866290470e1445c833b1046340467e8ea0917301ac03488b1897a38fa438cd37117a2a0c3f888b117ea1f3c16b8007108a21c467c88b897eb01a40328289866e093414448b19a6e22f403480650b1222c45fa87cf04aa0cdc1444bf595061fc469b88bd0b1a21142c488b110e212cc2fd82d70c361dac3b486d31ed614cc27a48718906136c4384a8386623c12404c23519e91e3603480670bce1764190439d85b213d21c2c39d18fa34dc45e85fb0c361da43968007108a136c43882250ad222d41c287f100d201ac2c085a90cc60d8c404438580d601a4033833107090e76003884518fa34dc45e85fb00ce185c3b4872d09b621c42418225073a2a0c6fb439d9a42001c42284db10e234dc45e86170ed21e34033805b1bee0cdc0bb81711dc61f3c6f48dbb1b56037c01c8111073a2fd2690c06700ca348263ec06900ce37b469b88bd0bf60cc419b87f118fa1f3a7b9c4fb0c6d31f616b8c7d062134de2718d369ee30b7c1ac830c9edb028c1554f6b910e155c1d683c91d3e21c27b3c89f07113d8611882989ebf0d441738f5d86520bfa182c35306093d5e27c8890831f13fc0c74ee580be3b920edc1d103b51936041864c9eab074c66c46c18d8219ac627800501cd31be0418c6e9ea311d42124f4d849a0a3245bc351116d3d2e2ab8dcf077d3d1e08a836c9e8b0d4431b4f4380aa0f5a79fc0ed1ef13cee26b8a1e9823304430c48c191823b02778c35304aa3bc421485e702e20c0a119c2331e730d54050825105553cde044808f08a13bee7738efa9e6b176c2ee810a9e670f4470642338bde0d541288d3908520aac2ef8099185e08ca798c60f04ea3782797c53f078a155a796c38f085214fc1eb431f8bce176418f4f2b9e2a199a794c16506353c962bb85ea9e47183c2c14f219f6215fc5b9c5b905312d265b98b4917093c7e14c876f817e1dba713c6111c4d31d61e2848f064918363068c748743023c1d043ab88c20eaa734c62f0b7d38a61ad83449c2b176c70a418f831e39a205ec0bd1c51015e02b855687430e840194c318bee30c266cc0f102811b5e018802d0c4639dc36b80d119b2008278ec9c90a22274236fc6df05e930fe3018c3e9e2312f46374ec186b60dea747c49b09fe3b041fe8425031e3a3a784c18d07f93ba677485be9d93183c77385ea96db3b245b64f0786b6277a781c0bf017a0dba77dc61118e93bc621485e705f93bbe17482eb00653b9e1768ee69dd3119423f4ee785de00ca654c0611951170e2e184a0846708cc7734b6d949e0d8c5014b498a2a2db25a3cb4716913b9e3b782989dc3334418182e90065081e103863a985f141461742079a020d6c4f4851113cd07c610381f09dab184476a4ed982a20c6a182c12b060927961ad89e49daf0d6c1a14b49969214745a74ecb94860d8c4fa4ec986be0d6c4f7415582aa313267ec6a90f05040e08081030bd5083e1078cfc9d8b07a41b74ec189fe0fda75dc2d905ae27a2757c8090a2a2002744cc971eb139a624d83fc9ccb08d41414e63873e099a121c24305f939861af83789cbf12142418ac895eb0ee41da8af49cbb16944d34e578b1e2612727c3c10649094e321838a8487090c12980329c930cec6164e478d1e19c26d5c5fd1b5538d60be81c69c630ed40cd48c191820bda714c0d108fd389e24a85ea9c4713fc4154e21867e0c6270dc5ff160d38661d88e9e9c2b124c6f04e118bfa3b5c0cd4e0d84ae0e3a704c3c3071128762fe85f9143937f609683249bf7145428889b69bf3022c04481ca9be317f42fd89f69a5334a42284def874210926f5c27b0631379630782750a7a15fa6eec4810b9637726f0c5830afe11ac1154ddf84fa16026eecec50649376e71a84bd1bd533d667a82fa9bb316a42df4dd38a22349a5b9c51d0a222dca6e8c51d16dd373e2a08245085137362648b789b83168c5094dbd8b462cb2667c1fb199d197632e86189b73358c48e4db58b4a2cda6d9c3b5094136be02b83da9b570b5c3af8ec89b53168c4d34b358b462cd2662c1fb1989323e64784a69b4b0b5c30284f49b43183c1904c8d890632347584d359a6a39ba6cdc63d0665365e04881ac8667182c19983189b1f0b5c17a4d89846a3af2028c0510145354616b8d509b0f168c5564d658b4635926b3c45f1e4d35962d08b249ac70454674cc9319d1358600f80a2998b0d7c6624d5f9aba2e4c2d28b3a9abb168c2d08b389a8b35144ae4d479a8e2b9a6adc5a30b422cfa6abc5a30b422ad26aac5a31345354611a82f487570eac2124d4f88c210926a6c9ab0b4627526a5cec1094935262d28b269a8f169455c4b458b4a2d126a2c5a51265350e2d18ab49a830ee474f4d3f874a119c2124d3b8b42168c4984d3984a20a8a69bc007108934d616b8f909a631e4c60487fe8e6704543994d2f869a0aaa63fcc7f0c3534ae09380329a5311b421e4d278a2a2d9a09ac507079e04d2691c1fb1a3f0d6462e4857800e215a40bc007102d346e0fd8d1986be3172429c00710a5065e0c081969a2f00b4017829901a6) (ReplayFast.packedGroup 6 0x15bc6bd46c58dc6193e34b80051155119e035801901aa0b1415682c91ae635c46ba82210e3e039c07086c50c9e1d742ce84671afd05760ae857917910576259803102ba2f2625e8d7c82bb11ac0ae43e9855e35d20abc405016a029c15683991792157c13c80cd005a35bc01d80710cca3c341f484b302ae12f46b4415783de055a5e4c0a717923eae01d8fa49cf309fc6bb47598eb2051238fc0190ad2159c6be871f1b05003e0ef805f061639e47a08f631ede003c1354e798012002c73c4fa9855e0b427d2cd7704f635ba7d0c2811add3e7600780e69f3306740c941d583aa0acc34b4f93810a0ae47a04f8d874a10aa784c1611ad13c1e0ba8cee8d9f0aec14a86cf0b6d3bee1898d769def021477b48c9919235aa768c1791aed2a0e6bd8747888e2a0a233c46700d60b146b982210e8d0a061408d769d5709ec6bb4e1b82ce35da702cc39117132461aa8c909bf330d45744dc795820d6c5384c87990627f41b18a4a99070d7c1ad89ea83ff037c0ff4c4b958e248c08a8996980313fc7844bed9a3a371a452c3311895228607186e690f30e545f6486782ce2efa09dc05502751dfe0ec8e910d3a17340a0877f030d21760f6810a90ab05c45df48438292042a414c0531df5203600883e88f4f0d7c78340c78c02386a062c1fb1da100660638018811f04dc0474019818a00642c787a70b4221523d3c01908e616942d0886680330064044808d19061f5c64488291f460a941aa82350f5a20340c0885882e709d4145408f86a614246fc401999060064014808f02e63e3409d417387f221743d3408f82e6210c04780c30172322410c835510f1023e047808b09f20fea43cc08901163002421c0c50f4e21e445084731086163445288a98a7a20da43cc0c50b1e11cc421485d818a3e3c23988a10b1e210a3d3c85d0b4622a20b9c1731152022404581851c0a1e9a0b9c0c70112022c0c28f9302e6321c43c859b0fbd21e67028eab07f203146b188789d5703142c788550b4a11cc4334e05990e166c0b94dc39cde3aac7354173811e022404581731b8638140d28d909f271eb42d087b69b87023c044808b02e6370a7c7c507079a3cda7c6c3551f453e2e047808b07f53e262ee85e70af90c9e19382e7116d230616c88c0818b031c0624deb8c7a16fa64ec53d0c0e160c6f58ebc918f0a1c75e8278818f02240468c9c818b231c31e80c7018a0cfc18c86070b7616fa7c3c0c5018e16ea7c2c1a104010e2e1a6838a863b09d42c185e70639231e46785a1118d3e0e13a833105090c161268304913f141c1e6889f18753e0624c83f69efb188c54342498a82092461d4f7b86a209341514f7786b61c5e38b8ec08b0f3eac2c34e8381e207840a042238e8a3a0c2e48554843b087411182f49eb717f47ad8d8e9eeb15542e482f4827b04f43c5492b95ee04544954f73827a01d27b5c44d17993cf629a8da49e0b17f46084c778c6217bc2f880190056022405c80c718ee0f6c694847e809b01343804efb8bde17c43804df79c8637dc1858e549dc739ac14782a2875317c41aa83a887b300741ec4edb84b63af2757cefb00653a8e03e82869667142c28284ff16653a1e15782969bdf17c43118f728127069401f80db012534861b182df068534766f78d1d1a41388e28483249bdf06946904de99ca215a471d4269857a09a26ccc0d900e1362e16382989acf118c1304d219b32067c6c54d1d834638021f2c06307ca1a5a68ac0f7028133f62b482e097a310440e243eb873211541f54a8388c237ba1a2c2df068924a649585111251004e38783eb001b003400986e2916b0abc6b3431180be01841884883869a0a8a438c34d0676094a1d1c211069e3922180c33706010bfe777803302420bfa195c60b06563b0a180c2551b9e3a1c21483010746015409080329083188c7114823869a190c1c6434b8c460d2a3e7cea31d7d06f62748e0a837706f40dd47a980ba2f423cbc03901e6067c06f81871e5601c23c5c45507320fa21c3c0f303a2061a1c0c387070218da3a1c1e10e851c5e54186fa839b13ec0e643ed8bf6356202dcbf50f2e1f1c02d810d0bee3564400405b8f2e1f1c38b881f1d7e1dd43418007107a1e2c144806b00d2019c032805b09b621ac6748111022e146428b87a906f6198c1bc81fd056a2fc47a08f3d1ed201c468a83ed1a391ea6690881e8e2f1e5c3e38007107a220c26d886b1d7e33a43b588b50dda1e7c3d484ff04221c5a3d4c17d0f521fbc7bf88008f530324033806500460cbc0bd821103251e5e14488410f2e0a223ccc6ed0df63b021c2c38505121e643d486090f2d1ea63e788948f331e641c28289096621023ccc28909661e5e00384e310e10e164228385051231f428a881e870b0e14144800711061344411438585120e1427d84ff09fa17d430d87730cf61dac3698eff000e17643cd87970f3213443cf8e9f075a0ee42ab87a8870b17d467e861b0ed61bb400385db07fa05f41c28bf51b76200426887f89b770d6445c4bf58a2a0a221c2c2890bea186c3b586ed000e14541c2861117ea22e44004385870a1fba5fac61117e934de65587729a430d6c7574cfd99fa1f02673c2df19cd33f6144851509a21f1a63ec4d1102d2fd61ad880095071bb445c48bd822a3ac245cc2d9068922d608a84db10d5221e0be8f7e9107)) (q (ReplayFast.packedGroup 6 0xb0c6b982cb1b0635d40f78ed119de36047558d6f0dce3ea42ce86d51afe3da43a38bb91af5042603480131e3635fc0a381091af9051e034801308c6035400c8d80821301a46c08d751da233bc009801901aa11946c18565056a02cc14840ef880a0b82059c1d703c23c246b640a982ee35da011c1d718d1005e6368d70801b02a46be845b0212005c6b58147001a0c1c5ec8d73010a02ca006c00d1ae2051c1648e1b1ad207840548d7d097a07a407780231ec602147d88d72804702a46be82cf0045051e08481468047360c01185651b01051e6bc80a91afa03bc70d8d6902b21d0c789800d1ae2078425e805f03d23d8c7c98d730586051a0acc00d1ae2386c6b481e1015235f425e81e9060e35d46bb81ef04fe09ec0ac8cef1ade00ec038866f04d21ea4388855f1d49056613f8d81080a33ba006c00d1ae9051e0168085053235ca006c1ef1c3635a40f080a91afa12f40f4802d001a15ac6c180b3010a362c6b940b39c3635a40f481e1015235f425e80ef17e10036387800d07dd005e70d8d69016635c40a3830b1af20c1c6ba801702b9051e0548d7d08b635d40f78146802f07bc00b8d83016635c470d8d6903b202a46be81e901de00bc06982cd058e35e46b9830b0682132c0a3818908aa139c21e8d7e802f04240548d7d08ba02cc6b88e1b1ad20764041805f03d21c8c7798d7507d2005c3278cee804702a46be8e1b1ad203bc01180290026035c06a84610d7235fa059c0b3021307bc6ba40b38212386c6b481d9010602a46be81e90166360c6bb827f1b0233bc2b2865a8167020c70d8d6903b207a402f80b302120a5c74880ef005a0b2c13c8307027d0426054845b1af902ce0be8e1b015202cc0be81090592056470d8d69015235f407780230052004c2328d8101aa1bdc14041598152386c16780b2821304246c041479c3635a404181d901de07a4772410982fa02a470d80230052004c05982cb0212114c06a80ed01d61c7a084ce1b015205f405982cb059e157c70d8d6903b2020c0548d7d03d235dc13f865b19dd02ce79a8f890afa179408540a99c3635a402f81e917aa2f4c0a3856f015202cc6b885791b0604246b5808303b2056439186d902be35e46ba835f0eb9057e2b780b31ae209cc0a3830702bb004c1b941598ade02cc6b88273004600a400980d702b104260838109057902ce70d8d6903c235d40f481ef015215bc2af8ef71ae6386c6b48147061635e4183815f0166020c1ba88c8816707bc0af82d300163bac36a40a982ba15cc05480b308a615bc2af8e1b1ad207a4077802f00ee0ffc11584b302823a443608d710af2117c6c14573805e114c07780b31c3635a43328ce1028212cc402456f805e118c20a83f488333a44335807484d307a41058d73010a1ea20a3c4631c3635a40f4802f0026106411583f50966157c0a38cef02ea09a46b681d304e61d646b841479aea00bc20c822b092e12cc1fa8e1b1ad203bc0f081471d2207bc2af8e1b1ad207a45ea8bd30d8235c415e8579020e360c6b5845f18dd10662b98e910cd610646778d75082615bc6bd45739c3635a40f08e1b1ad203bc09f456f97723602265c69b1ede0884185826487d307bc2b58e931f410b3e01180290026035c7bc42bd8aea15ec2f5428181d633bc202807684d3008c01480eb02b107a6156802d05320fa46b941cf8ae63c920aeced119dd004e0ae801319de0a040bc82848027004c6c04163807a301a009c15d1ae2004c06f8d6d03ce07940f48d691ad635e418586e302c61a4c74880051de619ac374855f04d1004e167815d1ae2073c2658d7d0ad2101400982bd1af21d2477c80768997132c6bf808702ba35c416781cf0ade1c1c6278d7b000a3a142af8d951ae915be0ae8d7100c2073c332851b18d1132e20a84ca8a370ac46ba44cb874a05746b880d1019e2f545e98863041a3a542af83171af600f420380710cca3c6477a8d731d36124c7b04317888e34fa167c0d108b6115c6be8d7f074a0b3c1ff84071af6111c7a880bc859f02a422d8d7d059e199422b8d7f074a01c401a803d082a35ec1068447099602f2167cf19016a05746b882cf0abe3bd40738d7304360c5a1aec41504190c5e0678298859f115c6bf82c1882a218a0aecd7502ba07be07180e11e0e35b20aecd7704fe05746bc82b319de15bc33686d91ed201745e4804119c222ac6b6835d059d05765e48ce1062e073c0f781ed0e9235a45fd8d7d058205046c1815d0c950d760e781e703ca07a43718d691ad62fec6bc835d06b2050404181890a363d023a4c1cf03de07b46b48bfb0e912f26332856f1e211d7615a82d28adf36046ba831701a2033c0708bb900ee1a2c6bd84051ade35f406685790ade360c26082c11ad10c5e75583168dd301d420384051af63a146be43179ade0c5c6ba46e383ce079437143179cf233bc01d830701c2313c3328ce1179235dc18b8d690dd21d725e4c1ef03da1b8e5e48d6885830b040f486e31ad93c4673c8cee858339e4160475d9ad6079438fc8ab1ad90b066778d79058222ac6b681e51ad6117c3ae80e11ae91b8e73c845f03da35ac04181cf01a233bc06f871f0dc52f260b48d6a915733bc06f8d791aea02c436a8eab1ed21a2c6b7475d8106073c7d58f648dc73c443718d7c8e3f0ad46ba46e3810631bc7b284b3007a) (ReplayFast.packedGroup 6 0x1c443378c4e858b07b416243a5882a10dc1d2822b1eae1d2a257c40110f10ce62ed833884c317642f385df04c1107e26589950a56276c20f898108b33b047cb8ebe883f14ac4ed84af08b23d643b586ed083e273c265899503f623940fa81fd0fb6145c28889c7092613fc1fe898102fa0d6c71487b10efa0b8c15d833488b311644ea852b13b6163c26889a088b3132c4ca841f139e07ec4728459136a15a626d823288b311644df84cb132a107c4e781fb11ca1f743ef850d138e063c0d98459083e14ac5d34459883e273c265899503f6116447245658906309a09ac3cd1e5e155c2f285411c4604d4695452b89a612ba265c52b0996276a295c41f139e146c1ab882303e630c4293451b988e13b62d4866286e70dcc62344cb996e1824257c9bf083e14544e744678c0e3af413d8d9c88bb0d54415445989a208ca21ec10d1c69109e1ac8345033e3172001c4650005107e270841f13b507a62f881e8883f107c26b89b4883f107c21384751359109e1d884791341107e3e784cd137d0fa61e68cd4878b0d3412941a7822a069a1d3cd8b05490e061288ebd030634e21b9c465069a094c61680ed00050cd60428f0a864714bc19142f98c463722178c2d905f10bae37c830c85c308541c842d386ae057a167c2df0ebd08b664b8ebe839f09d42bb81cf045a0bc2164c41f07a90b1e0e9820085870e9c11542c18b86186a15ec45718ad030e5d8878a817302e40618218852309b476a4281866209c41b28ed884ff19041a88335042d09e61a68dee84d330a412d8388809f013c0514261874e099a084c25b0c6a042412cc80f060507fe24d84991cf907be4f289f68087010c06d81a11832061a0f4c6411145078e2d285a1166d077e12782aa83673d2c6e78c29077e38320d7cd8f1d6a34020c4c3511dde0c0a0b1c2e7065230da0afc28f068505761aa81c682b30b9c1948ed482af0d44351414796d214545c14125822a3b3c2534109878a0f4c2578ee081df0d4417581250d45039e31184fd01af17cc7a240bb866e3d3205ac353181902ce75f876b0dda00d2054c5a1151d01be00b88b8806b3dfc00bc17d07f9004e2848dfc801f08d461d400d878e08ca002c25902720c0a001c2cd18c5000600080031af20acc6ba4003801a0c1c0028d711da233bc00080b5001e035c6ba82af000635cc6be8d810416055c2af8d7f176e2a0a006ce1b1ad23b4467780a90002003c06b800d002635d415980031af235f46c0840500ee005c33287131ad5005e6338e7709fe3242002c51b0001000e00082b31af20abc6b982b51b060ac46b88efb084d000600780ed00023b4422b8d7f1ada116c6be8e1b1ad233bc0028d71000619946708f19082a083443184b30abe3e7435b40039ada00146b88e1b1ad23b44677800f0002116c6be80d7189e042420a80031af63a140e2855f09661b0474886b6800b3e947688cef001e035c345866d0db235d400780d705a100060598017000a35c40008d751c3635a400780d71da233bc02e8c07006a000c01e803b1dca35ec6b783070175000670d8d69001e035c05f8ed119de00340098bd517a6021c04180ab000200246bf8d6b189e319c3328e7719c213b409f8c9107021ce2002c00f01ae35d40378375035e003c06b8ed119de313c0598001000901be00b800f017e004c1b740059aea386c6b4800f01ae03047688cef00ba1a5c7a08c07195219947b78005096601dc07383ff07ce157c1308d7c802f35d400780d71da233bc70d8d691af2077c00b80ef1c3635a46bc81df1da233bc02e800f01ae01bc34b8665021235ec0a38035007635bc05dc227001e02fc05d80b91da233bc00682790abe00cc1d0839f1afe35f41488d80828f386c6b48d7903be3b44677805d001e035c0378c0682133b44677803d001e035c7688c4f19dd01be6bc800f00de03b46b6406f9da233bc0418d6b000200340098f9900dd03be6bc8d7501de020c6b58009060e386c6b4800f1da233bc006801301da35b41bb8f991f3503be1838e1b1ad2077c00780d71da233bc02e86971e821ab47898e1b1ad2077c0078ed119de003400980ed1ada35d40b483771ad63e640ff400f828e03bc6be806b1aea04246b882b11da233bc0f7805d0026118c0078d81003203541638d73010a05647a08ef71ed2157c5dc8e851af5056600780ef1afa01ac23180131b02006406a82cd02b9003e0778d7d1da233bc6ba81ef02c6157c7428d7b007a380c0ac80ef1afa118c0b1855f07ea0e4c0078d7f1b06004c035815f02ba0b146b9859d028e00345ea8bd308b210bc273843f0e96075c0ee8d6d1ad614ac0d9819482c7003c6bf8d8301de35f4231801300d6057c0ae82c51ae616740848d71028e35d4158865082bf003c6bf808702be35d40848d71056207bc0078d7f010e3b44677805d028e03bc6be855f1d0a058c6bd415f828e35d40848d7105623b4467781ef00ba1b120aec1e31af1056607784151af9003e0778d7d058204242af8757021203bc6be8d751b0605646bc81471ae20ac40f7820d0966003c2608d6882b303bc6be8463028e3b44677801308ce36020a3c0ef1afa01ac009845f1b06115c6bf84151e3616e443140ef816635d40848d7105623b4467781ef028e157c6c0845b01dd051e6ba81091ae23b446778d810ad2111432441098212))))) (q (q (q (ReplayFast.packedGroup 6 0xa846f18e0f1c0e03c40a18045043e08ea089c68b02a20434198817b06aa01bc083835109920d0c1a6831f091612cc6f38e0101e2050c34686870aba04641ab87db030234744c689af13360a8467581130b1e08fc70e47db86860d44266806f06aa0d0646f851111b904666f380f11c020434715831b068209f47128e1d053e01145f68118820f041c78081ed186d1a2e2458351068601bc4b684cd0a2225ba32fc5a313550d0e264834d0686197c0378abd099a144455f465f869a01bc1aa8343022a2464242865f063e0b643458235071e3af421483ad123e14cc2fc85588d1708b418f465f868601bc1aa834d0fb6127408a868b1232121432f84d112211f6e264834d06861d8c56046e986b633aa1a1c4d1063e0b6403783550dd21f6c08a811106b6116475f85170df214440fa81fd0ed61dd404181870f421bb4341869d06863a1c7d3465f8b1e197c6d946b5929a16844a8423d8d6a08f23edc6e9099201bc1aa87db0a2224da3edc6e9063e1f3e0fd84588f5332ac370479983f634da374c4c9063e133403783550dd21e645a7818112711e6626684c906aa24ac037831f05b204544a584850f3218743b586d30336334c1d682350aa625541c489590a7a33e44ab47998b1e16344aa88a912ad1ba637c831f89920d4403784cd063e165e4be851112f50c7e18f806f06aa045448384850c2a134448085970d8b19e43b98ebe8b2f0d541a884a11b660eb441c8650863f0d54482834d06a2165c2668a6f03f6122c3a181510c2a1344529831f0b1a163c53988a90ca10c7e1aa83310c2a0d4467583570d8a0c7c2d088370ca1122e374834d06a20d542458597099a1e6408a8d1b12f91e6624e806f06aa18541a8890711a638442428d35075a154c6d582350ca21cee29983888dd30d5424586e909922412374c34d06a20d542458597099a1324374459791fe25d408a84c91485122e037834d06aa1cec2fe83510916165c48c88d5090a34d46d5861b046a1534299876b123a1b4c43d83888b2f04544c68181090a0b7c2fe861b0ed61bb416783490b32107a245c06f069a0d5439d85fd0c6a186c3b5873109160b3c2648abd122a060427585971589122e240848b09922b12245c10d0bfa186c3b586ed0b42168c3cc8f7f03022af4558848b15ad1e6648a891d18aa244a39dc4b306b20b7c7378c5d19021dac3ba81d701e23d5437686831e2639ac1a283790d620214157819f0e76038c227850f04011e5e128838f0b7e1e466e78577074d054e0c08f768217054c085475d954e168455547598b42107a3a9c4cf15451d264ee88bd12e91d0e4b288e9022a278a039c74300e51d1e120824f00651d0e1ad836311d51ce66748a428e470d641a2471f95660ec4552470f83f63b020c9cbab1d4e064a308c5950529148e1da812481672b0c2d58ac480df124c31a806f06aa22440828c4d082a148c037861106aa18d4448810501660c6c13a8cdc8df32c2432d45af939623840fd89908a470cc403740b38c6a22441a6862f1a260b342df406f89920d541a8834d0b5e02cc1ad84cd069a0d441aa84c90b5e01bc2918a190df2134c5ad452386aa1324059871f00de0d341a885af03f623c426986f9128101be38f870f01660d341a88355099216bc24986350a4607ec0fe81f500de0d341a88355099216bc38782d9016612cc377876d0e46134c75f88fc8e471bb437d86810f0a1bbc3548ea9187e3a8468082f706f2336415f8ba28a470b6427384b30e46075c448817d1b761bbc3408ea90d521e1417b8c3f1a02117c291472391ea045467484d314691c7e1a6835106aa13242d7870f0166124c31a837b0df61bb4037470f81660d341a88355099216bc38788d1099a25bc0fd84d308b225ca389c4930ea60ff2387c34d06a20d5426485af0df202cc1a6835106aa13242d782df0c6a134c26689d111ce07ec448817d0f3238a2059c34d06a202cc38784d3132d1c3e1a8834d0166259c1aa84c90b5e1be630186350c361dac44886ed110d1bde6248ae081670d341a88355099216bc26980b316da0d34264835506a2312c50182d90c6a22440be8eb3068902ce1a6835106aa13242d78635092602cc4758d6313e916be2d78a4312ea23fc08a84d319d2293a2d7c4cd0b5e234c4be896506be07ec62e84d3130516be25984d30dee1be408a85ae8df333a437c8a908def1bdc4f145af920a23a42d786c48df31be416b8603198a328c48746f993c633a44f746f794ee2414374cd1b14dd16be16b81150f262424487879106be32043318d1903c23d542d785b103fa3c5a371c41f0d8b243408a8a748d83045466246b9846a2162351c19f1d811a5e1d681248d17247408a8ac08cb70d6c45c465192fe29c44858d63152d193e2ee85d50bc617a47b042318bce17742f185e904623c82083c107033119266838b8e8c13048c09880328a5716845b340ed83a214aa001c0ed000517960e887968bbf074c0a24435886a3e0203bc0e100ed15d601685748ae717942b945c388aa3a322b7c4150add09862e8826084f3190c13c400586a200122cec5071c9d0c1619b83048afb00dc6cc4387833e0e1a2bdc1eb1dd915de0748f6a845308a478f457580363a3a2b9c4991c2915be23183228ad72c0428a8b0c8a47148c66c441188221d2a295c0db1f09132e0ec8d14886f) (q (ReplayFast.packedGroup 6 0x1c0d9420f800e083a1d0c007074117a60038eee8ab3001c77343bf800e0efa123c007048d152e0038e7c81ab001c06a4033800e00ca24cc0071cd90fee1fd84991a9d15262a48a9c85ab169416a45499a822a8227dc5fb09060b7c27d85490a9e156227dc5fb0906185c3b586d3059e152c74f44a3851e0f2a1f6c12b012d0f762d28a50870b080c674437194b6168452f4369859e152c0cd42a981420aa20c2c18515e20b562d08af285133c3c15342438b422c820c2c5a50b462c6a065caff15ea2c72064c007048502d61ca83ba800f211400340a5826e02d42f48e2280cf120c2ac406589f61f6202dc1c70c3e0612003c0670662001a012c3550545001e02d80cb00ca00940038251118d001e00388490b42214a035c35507b901a6052807080b7137c1448067066e149402d406780d61a5c06485f505120da41b8886b0bf6019c3cd81fb0dbd019e43585fb00ce0194034817b021a04ac3e18d590ff901a64358e710eea1a0c0f980690f86130c3f686ef0ff901a6034806505e60e1416a87ed1cca34d21b8c4d107d90da626d83ec819301ac1f6837109b621fa035c3ed09be1a5c1b884a30c7e1f8434383ed0196032403580670d4a130c2688369112a37d425e8e508d4b0dc4144869709461a1c1f6806700ca3a2c41984d102f60dec44a810d17791a1e034806706ae0c6c3fa83591025128e25182890beb137c1f644a38d2e18fc1f6806700ca128c0f981fb09a205ec352810d1785128e033806909460c6c1ab85250c7e0fb434b84d10d0e130c6e285f50dbd1a1e60a87c689471a5c1f684a30d8a134434387ef0c361dd434188010ddf0d641bd46df8d2e01ac034806700ca3a2c6f38e2d1c3e34b477e837c8d8b128c34b863f07da07cc0fd84d10d4b019c03287c70f3e04ac0bd44a380ce019473884830ed61b4c251810d1cfe34dc738463f87da0bcc26f805b89a2016a16ac06900ce019418d832106ae0b5473286de898b075c10040d78c82035a1f6c3710d2e18fc35283ed02661a9408688570f121314144873d02563bfc3dc44c58f12215c352810d000e13345e1883c87db18fc352810d06e2215c3e083ed19d21e221f6c6970f8218fc1b8885707da0a24352800700d6019c09684c90f7220f40fd8de7097a38b21f6c6a5021a001c262883d07da1fe231fc37110ae1a5c0f980070c7e01a4033831b0f1a0d5c003806b00d20dec37e876d1e46186c2fc884e8c7f18fc3f446a580ce01940bd463f800e347c3fc43718c7e138c06580c906e21a5c0358069000e1fa41af863d0d4a0c643038de9109d1a9603480671bed1a5e34b8c7d103d1a5e5fa8479102d1a2e19d83408d0f17ec2fe87ee85c30cec170467d8b4a296a33cc2df05b225ba317c3cd0a0e340a0a1c2ef0285089e2a08227085117164a5851d1289166e03782a28b2f3ec4151455d81162c42175cdfb05d62702291c06f0555144e04080871b21143e7368324899f389c75744a5890e2af2245c6230bd6108e24d842282bb084c282815c88471264019429584420adc14a4343870e3cac10f434186a2330218fca0914620f9c51142eb8a3a26e215cc5f10ecd08ee7378e751a01087e01c80df189d069e22d8403034d07e604282af1e81069e3b2803d1ee505462ee85e70afd04760be871682270bbc0a5406f89a60d54083806f0226046631781a680df1334083806f09a6054411d81f9152204645c28181023a3d1a0fcc511020e134c037862f171e16840d38b8a83570bac1bd41518476041c266806f06aa0d3431a815114922b5448d8ae30302131c55f84cf1e8e045424286db0dc23ab4334867917ba3024252842301220eb4228871e82a301bc1a683550476041c0a88adb1232291c2638abd03562b5c291875283570544037834d06aa041c56d84c7157a291c48c823b0d2e20e20d3c1ab0b7d05462698107069a05442648ac682a308ec083835506a20d340a884d3149e0604491415189a6127452789231062312c0a88c9511722fac390872b05723ab433e867f17ba069c178850f0a26166c0fc821f066908fe14783468477134c1a884cd020e01bc78e41ab86aa09443c8883882a31bbc3928c94823313245ad411392be16844b141078226046416c81070bee328a0a1c1511149047636d86eb0cb5046626484cd020e044c08c8ce914dd04660898107099204741aa8ce90232241208ec4c90226041c1a68738823307ec69b861b0b8a1ea417b4113899a01bc1a88597099a01bc1a881070232270426489b102261c8464a41138c6a0d4403784cd020e044c08c84c9023a27044d881811d5a2f742118ebf0ed61a640d58091088611444d4411d938226c424283ad0d8a129208cc11300de0d441a685110f9e2632089c11306a20d54469834d08b22352089c35106aa044c26888d682270d541a881130992236a089c35506a213341a6806f11ba041c64a86790ee63b4c47188a90eb216ba083c68b02a20d441a184d100de0d5418f848b09660d341988107022607cc0ba87db047608fc0c08de31a4a0464078814300721a943468e910e4a1a1c335811d00ea101c0cd423f9336163c2c689c31152271211dc61d0ed61a6408c818108b2263208ccde31a4a06a407881430072036437a411386aa01bc3458331020e05441a1835109a2133424584b302260d0468e819f053e) (ReplayFast.packedGroup 6 0xade08382b68ac3163c1c6c01503990ade00c8c470c8616e415b838d041217d22a4c1191a71150630a84e48a7714f46ce839f1bc114e62998cf084af108c1fb424584ae091401942e785ce04cc7ae41298a7e1504094441d854610747d8828689eb25f41ad898e845b14441758515045a29e225bc577054d0f7630d876b0da6129c63f8d55083d09de30785b904ee15fa1c2cebf0ed617845a34015802a0cc408c825105463ec414243718f323afa194c1ed0e290c9e02882a6856f190c1ab8dd90cc50866019863f027f0f0c2ab411798fe0baa001cc4700060f12088c47708da0352060c0c101a2086203dc47502b1005600a84d7027d005609f84df06520adc2fb807b0b1a2be4582832709061634423884b060e267c73887690e5a33a408b8111002a0e7452d407b856e01ec194813f16322d745ba8e710ed61b4c70c847516790d16572858d154d0ca603d85890b1e2bec15b8329160d0ade266813e82c7163c46541598b462cf20aac5a50b422d0209fc13f02b20adc2c68b1309b605520acc15902aa0adc2c6813f0a2a136c58241598992055609f815916ae05545b7848306e22b7415b85f915160d6c0b184c3139639c416c86630ed2158427a4163827e05640aa8b6f16ae25545f083271395056609f815502c605641a2436f8a2a2d2a1a2c13f064e14544dd415982b20c5628a8a7c82c7055409f83710619055615b858d027e05542688b1282b33afc3ba86830ed61bb41ad822d08b23e9c3aa866303fa16543734155856e163409f837100f6134452d8aa7068a267c0b1815904e21444689836f161e0c544318154868b2be417986f90a220e140be873d161d0ade09f807b152604fc15b807b172214542648b74856f04fc03d837117222d7415b832713a50ade57282f30df20adc288851502fa2e1c39e8b74858305f4635413f8582134403d83dd1d7e1dac3698589068a29fc09f84db14e50f7616084d10b1201ec1ee832713990f762c4807b0a2a0c9c4de42c180f6163c2c4884d162a0dc4554844514ba0d6c28a8b0709922bec16084590cc6038c15a81f50a2e3c9a1b9c091054d0dc6197801906e50da66e88b8082ab124c0aa413988de11ec06a4129827204a21a5ca9f0b1e2b02190c62d0b7d0c7672b8990863716844dd4151959a1684568414d85b208d47c8407b80f60d5c198860f04ea05cc0b2832109da054203dc33104ea183c00c8f9f063a0c6c0a8846b029a16e406a807b02e50b061bc86fb0dfa1b4c3b6854f05810d162a8822c865339c43b586d3027f153c74f4129825200ca00ac5630a7614e4112801503c23a4409f4127824e001a186c5151599091e1a882e71ebe0ca412382fc856f274c6b1895a84ff0cec10b42219d62107a0ecc243039b15240ec873904423afc3b587690dda09fc1b88363068a07340c0868b0e8d09fe75f87691202135c0e6892884431ce42fe81d90a923afc3b587690dda1b9415b827f06c60b7c3318c81061a3dfc690817f0696088422f81e10bfa168414a86cf0d9614d478982cf096e05021a5c6ed1a42165458d427f8a92076439c82b71d7e1dac36e864314a622f44bb827f14b219f4528834b0a22295a15bc90106c6146a0fbc48506d107662a4871703b207dc26b8ebf07ba1dac3b487750dda0734341834512520604551870f161907de4ef88ed13e211640fd84d7141107662a487170e4a17f40fb861b0ed61da43ba86ed0da61b94341866308be0f7416f8f7f1a423204188830d0106076407b8221056e1d4c3088d190c9a0de4387819f089e3b1c57b4611953e13ec30886cd9e92132a1eeca3f1202346c52c41f78e4a17f438b8ebf0cc61dac3b4877508be1bb4372868307ba0b7c7bf8d2119020c4418681d904420adc3a987671a3219341bc81f718e61b34308476782fa244454f8181154613ec7ab8aa08ea7198c22f892d154e34642ca81f706690f761ee8a5a8e4b282c4ef88ed13e211640fd85a50e4a28223a3c3631d7e1dac376899b045a1d5411a828f110515261d185488e4b11d450245498e2e1ce42a487250ea61d1c5528ebf0ed214440e68aa28ad715ac288851d16051d4e26b85488e4b152452d83dd14b214542648a5487bb11d41ee45498e7217f438b87250a921d1c552861b0a2a14443b58aa115461bb427f8ce711211cf627f88908a931c9438b87390e7a1d1c54f85fd0c361dac23a86d3099a15223a3c19d0c9b0b7c737823b08b232043b5877508be1bb43418d211c523e9c157864c8e7b2a9c39e899f0bfa1be46ac817d021a057239ec50506a6084c09581c702fa2c247bf47258e72296c5298a3f060a25dc68c8ce903e6169408687248393028428581c88e73282c2d08a0c839b0d8c375834502fa0732326c0e30c991c9604b8a508e3f045476642178c8a085a38bc7a713e21e9c1b18a3e8dbf0d5c36f46f586760dca121c24316391bbe67184ea8dbf0cec1c5468b82661a2a298c0bf0a611b162878d8e85530d541544385870a267a287c23500d5001e003850e8abb001c2ae448b800e122a211c0070845133e00384ce8d4b001c3a34609800e1822001c00700050b1600382c4826b001c09a4373800e0dca084c00702110626003818883ff001c0ff4269800e09a234bc0071e351a1e0038ec88c7f001c61445f5800e3cfa180c00706010bfe00382fe8367))) (q (q (ReplayFast.packedGroup 6 0x1442fe808f0c2e1dac0778abf1596120c2d18ab3078e2b7c29b82cf149103be02885fd011e185c3b9867b0ed61b4c07782291842025a077c28900a217f404786170ed61b4c1148d870b462abc40d81b30906081c11d80ef05d508ee2fe82d704760bfa077c50104b603bc0ab85e705d20efc1c442ff99f22ada144c2890ded0bf65608acd154e386455a42c38b4a2ab2144c051011e355c14483530b422b0456684830142342a144c051050f17f430b876b0dba16843628990845304340958bb313123b1c4c5408f84fe04b41448287079a227c047823504510a260968287079a227c0478065046a34d44c6850d13150a1e2d1881b013109fe37b85a1061909f62d08dc084e71684758899081af188c27c80d684df35245af40998a1208cc04c81b30792373c12e8126817f02fc32782a284d336246c7425f8b4629a2116cee31501089624185fd0a6e33e41f3857106120892094c5a11b79029661d8f8f0252227a002c35119a2064c1c485e70009023e04780a4841f13f421a4207805e15d209fc53f027d07c6041851283bf123c2ce411982320e020eac0f70efd073e2028cfc838f118c1d241b581c6075209acf8f02690426280810883271404134418b9b1234d20c1c5a3130d05b604f81de8137026c1554137876a0ecc5304117894a2aea064c3370bd20bfc01680c8814b04dc0528e2304be045a0b1c61b0ed61a646cb82aa82ab0d3413f40bb943625c46b188f681330f241c7405180a2136c0b18099060a02ea067cdd306d1026605d835500a200540a480cf017e026414482aa829322a41288148819f0c7400a805101760d540678149046a05b420f81550cbd05b600a815502da19fc3ba861b0bfa17e451b416d9f2a363c4f541499d46082c15140cf858601442378019019e03542dc82730ead033e02880bb0032033c0a484ff02d90526028842100a202ec00a8355030609040678299054e11bc21d81c70b7a0dac01081490516062c31b81b902ce07c20c5c0190ba617542e785d10b060fc4352818b023e210a0a4c05101760d540c18241019e0a64153846f046a071c23c827b0b5200541b5843b0042033c00c820f036a07c40a481930c6207040e7848104de321c2fb861b0ed239cc5a3822d040e0e141dc8ab284df384c7298d531c5637542748342838f11bc19081c7082e377a0e3c3550eae00541b5827b019e00641078193036b07ac0da817a8327071c0ad81f0813b0d5404e81de8177014423d805108de08c405d41838b2e3a8a05dc05100fa02ec23c861505fa005400c82c302c609bc30982870602007413e8235049e060c14c85bf0642033c312862b032600542fb861b0ed61b74175822d1d760bd2143c0510bee01f405d8e690b5216ec16582871d4509be028816305860bf4137801d04fa2dcc7d88581082a0142137c0510bee01f405d8e690b5209bc143c2350cc600540398c870b4a153c2d083dd164e045420f426f9cd216a402886330c5217dc03e80bb197e0a1c1378579074e028c2bb81670036186c0e7876b09021b4c00a8663190e15442a785a11bb612845a641938846064c1fe43018b2e0a1a0aac58902a90bf61a68c4708e60bf46c5801d803a09047b642fd869a0c9c44142c389a2014212acb5f1ac625720a3c1470a222dc2114cd35131d06362f78e9682db04e40c683fb180102a60548a8a82c711cc028407b84aa10a42f3830080a3014403d801502b33dec126820b066e0a1203dc07b002a05b4118838d00f701442c7858d00f6274c119858f0b1a08c44e9407b8b1a163c028807b04662e6c2c6858f002a08cc51b85fd0c361dac36e81590b1a163c00a86c5146d01ee0b186410f2e01ec0b1c051046216342c78015146e256c0b18d1b045109f619382a284970454647407b8b1a163c028807b173508c608c883904a215dc1554229863a0d120b6c2330399014645480510719045e1258498820f12442a54051869622a417e831d002a163c0838019190e0dac1bf816d0482093c24c8051002613b45e8858104f609f472884051aa50146083816d049e00641208499046a00542fb8c870cc616a473483210462045c11482a701d2014208bc59d086a043408b423180321d443048581000e3ec425b416d802a321c08384ed0be239a42df82a30556189407482311f621604142828708c60b0c115874b02da176c2ce437f8992041a1a5c4d7020d0ade5178515144908ee30d876b0da61b7429e85571d7a0eb411a837e820f22a400a81cd0ac2041c00a831d056e286c5a5834b047614542d4885f16ad0ade0838561063a17d42fb861b0ed61b4c30785151c32184411d85a90b7e19045c988b3115e0ada308cadd08ea2ad2307cacd111622342d88b768beb005451285f51ce10bf61a882fc8beb1dac36985151c3228bc23a8a128bc3242c326891c8b6308ec15bc5b10bc1041e08382fd056d178673787750d0608ec22f8d191cc2158e0eb8f5285fb17cc12683371ef608c417e431d80321bd215bc5610ac63afc3ba86830ed21b943b586dd09660adc11d845f1a3239840eb80e3056a0b4436a8f13063a15fe3ea87d31e4d0c767588cd9187d0ade2b082b70ac62b0418e8ae71d7e1dac36e88bd123a34d411a806b1a85158e083801512e2286c51c8d631d7e23dc3b586dd0b46284c0358475014208d45178d05184d) (ReplayFast.packedGroup 6 0x14430c87730cf63bfc5474149808a01ec04780c91a8a05240ae810f167505760fd8d1f14d50526022807b011e03246a285a50292043c5c941498b4a07ec68f8a948193011403d80c9046217f402886190ed61b7420f8d45117a09ba064c4d700f608c403d8045011e03242fe80510c321dcc33d89331dfe2cea064c04500f6023c2fe80510c321dcc33d85a512ba3bfc5c9408f80f608c40a4407b808a17f402880c90c321dac36e822100f6025c0f9835f1e0901ee022808f00f603242fe80510c321dac36e822102ba1bb40be872314d5023e06485fd00a218643b586ed00f6011436e822102ba05f439182290b4a2a5203dc08f00f61324022805106aa0c1420f8f5b046a0a22047c07b0966011406485fd00a218643b587690dca1bb40af808f14d5057e03d84b30bfa032402886190ed21b943b586ed008a169454a808f85be0d643918e6b1ee23204366829480f7057c12e80c9008a17f402886190ed61b4c3768355011e107c7ad82351dc62a04241807b1d3d023e2fe80510c321dac36986ed04b6023c1164221821a04ac110425d808a057c2b48b5904b314545a6415f808a057c59d85151661057e2d28b770a2a2e4a0a4c0451a8d04a612e80068193032426680450192132456283550bfa014457086170ed61bb40948ab90142309c2e58a4d07960d8c0af4129808a0d542d28ae7029208ca064c04515a203241148ae70b4a11d455c40c9808a1454570407b9b560eb439d404580f60114059cf390461011602284cd00a201ec05981290bfa18643b48e730ed61bb42d08c871e0a17840fd8a8b019239aa094c5fd0c321dac36e86c50b420c142fe86190ed239cc4bf8dc30193165468040b3808a01ec059806f025214040c4812f0242064c1e180c88313096c18181890bce3822084c10d025e04220c4c25b0a020c0c0c485e71759055e64a819b021a0eb412c41298bfa014430c876b0dda16845258c9b0b2a3482059c129008a01ec02885fd1e72132430c876b0ed21b743768e73016618ec64d8ecb0e9201ca059c595016616ac69089751b1e22f411a8ebd123d02ce4c48269016504a6094805100f60a1c0ab41298992011203dc07b099a011203dc2e91cde1dac376804500de0b0c03d82eb04b63b8c09442eb85860bf4174407b858608c403d42c3860a011403d84c903660b0a03dc04500de0ba4737876b0dda01442d185a113563d6c11a8ee300f50ba617482311aad0ba60228d57059f08cc0d9c06f029105660d98232820f084c1f64045820e0ba4022810f866e043c2f188b680f7168412f404585d6041c02282e900f60562047c25b011d01ee280807a82b317f402886190ed6168417f815909060b3c28a8a8a859f17f416742ff94e21c24691893a811f023c74f42cf9b86166416742fd8b42097c6ae8d231a750016099800485d704b408342e9860a041a122c935127a0f9c4924107848a08c408342c384a209fa144c14904ff02747964245820e08cc1aa8148844b005c3c341298b46240c68d8a66820f041c1128129048a168423a865e848b11d411e4129844a041c2fe80510c321dac36981290b4226ec4d984df133e386423a89aa8253089423a85a30bfa011402886190ed63d6c11a85a10dda0d540944225820e011430a8225048a16842d78d1f0ca1091611281070bfa011402886190eea1a0c2d082451ac609ce4aa8515128d091630a8b5712763adc1ac8650847b35946b18d3a844b16840838051044a272c4dd89b30906168c68689aa844b16842fe804500a218643b586ed0dba3d6c11a85a306aa1b14094cee314d1041e26b8107008a16840948159928e346c5b741298b42014409485af1a3e25fa094c5fd0c321dac37686dd1d62168428a8955084e2a2a083c04500a20564083806b025105660ac82351eb616843ea87d30b61056626b806b0a2a3572083c2351eb60c6a047cec7075a04340838388808b01140478230821f17cc1a88341049a22dc687812f055602fc05140458b422b340228ac100a217f430b876b0da63b1c086810f02b1045e72f811682b30114047805102af17f430c876b0dba16844c8891d117a2b02022c4d70089042609084a7075a064a022c27f008a096c75e8158820f179c0ab40a5879a02940ef810704c50016084850104b600140ab8c7507a617a2096c133021f0cdc1a04045825a023c028827f048a17f430b87690e5a1dc432a876b0da601144c5898513123a7c11283ad19aa264a022c5470bfa185c3b4872d0ee219543b586dd1d62363c11a80451d7a09cc45e810f153e2aec40e8ac30a6e0f9c11e8da484e7244448b8915044a247a122c27f048a168c4c383cd107109162a380510bfa185c3b886550ed61b743b48eb11b1e043411a889f1d7a3ac402285a3153a20645578ab7122614dc1f38da5021e08f62b884890962087411e423b8ee2194c25a840883070f9c1d68408825b023c028823b09b611cc2fe86170ed6060c36e85fd05ae361c09688bd122d08ee04784db0d7a16846dc8ac081df091475e408f811e03bc114c4df046504b636984831d3e14e43af40ef81de01440478213025a137c2fe86170ed61b4c04b849d0b420bf2096c10d025617f402886190ed61b7413940ef80a2023c0778213012e135c1618ac081df17f4086812d025621d44c4408f811e08cc144408f8512)) (q (ReplayFast.packedGroup 6 0x23e1a7833b011d076e1b6843d117107361d18197800a065c2c78547039a11cc0ed41978b4202fc116841f0476076c7ac876b0dda1b740cb88bd1eb608d4441828f1a4229d413c8a8f0a222a1a0cbc643069a358c50f8279057227b40cb8a2c847723ec20f8f590ed61bb47ad823511060a3c690890c845b11d40ed41ef8a2a250a0edc0bf00a21d642d2801d046a16847ad8a16803b076c00a801d02c607bc0c88ab5126208b459c81fb0dd229a2116c0bf02c607bc0c889ab03b606440b181ef002a24c426b81491649064605f8163003a07bc0c881db002a08b42d18ae71eb209cc1108217062a2a2a116c16303de168c0c88d4d16ee25745f084d716bd08864dd85151395085e3b587750dba1bb4341800e832302fc26481ef02c606446a641ef817e168411682170b4a076c00a801d1eb207bc3ba8683044200547ac876b0dba1dd434187690dda17dc11e800f1f2a15342a9839d0992136c557823b153908f653384c90a2a298a110c221130d08b626b8217817e169410b87590b42358c593422193521c3c4bc42178b4224ca0fbc11505f6154c6a541ef9eb21dd4341876b0dba244c48188d91f4e3b0467b88a11f29076e00e800483670f5472c401d8c86220c1a6887105c200720c9c0bf0eb1007600e8438808707440214191847a09520c4c34f05f105fe1d0825682c708c40af838f06aa10720afc23304610576243839c82af0cb41e2414b865e085a0a4c11519261b0c30b41418b0e1dda09ac635055504ce0b38382825f13e41fe412d821a18ba095cb9512be07ec57440cb8176032a094cba10b462d0a091c191029504862fd85f916e9043e090810e817f0cdc05f41219ab62d12087cd5b173d04262d08ba0820f16845c740f783de0d8c4f28a44819310343398616817f0d041268f7b1f6205bc14140bb81762d841d883b5167d02ee1d983b5165102965cb851516f9023e108839080f716fc23b846d059a06c442e80d4800719646448002800300e401b800080e709ec6f0404596f214745c540358bf217ec567400f8cb61a8c1b64005800a011401a810e800b00140078045006a23ec20f8d631e750116002800f1466280401a837111f500d602284750069011601a84cd001e001450b803500a2289c26b8a1f1eb21dac3698e1909be283201ac005001e00d40228a1700e62834119800f000a132450f805114720ed47ac876b0e8a1b4c6d985c700d608d42aa4073801e00140228473142d0116002800f0b4a28e41198035000a003c2d281b3147100d60078005144e1454519400f801e08c401a400f801e08a401ac035001e001413e8107021d00d60028035008a168405d4045800a003c01a827d042616844b88a1b1a1233a201ac4d7001f00140288045001e01cc01a83510312096c086812b024204bc0c983ad0c3a1dac36984a713ea286447881fb02c63af450e4073801e011400280510c3a1dcc2d0867b13fa28bc03d89fd0eea1a0c095809703e6320c1bd400f811e003c022800500e625bc50c8d63017d01ce007808f008a0014028861d0ee619ec0648f39014a01440028045001e023c79c861d0ed21dac36986dd01ee358c674807309420eb466a88f90a6e1d0c2fc839c80e7172c17a82351d7a23e42d580730ef903de0648f390c3a1dcc33d8eff11e103264b389f51ac63ce447540bf9e7223d2052ceff11a1023e0078045000a014430e876b0dba168451789710176286c68685cb0a1e0bd2007c005008a023c7c783cd0a0e0144052896f049203240868123026233d431f800e814b023c02880050c3a1dac36e86990ed201147c783cd0992141c1248135014a03240868123026202fc31f896b101230ea064c1291ecd02fe2fd8f8f0a0e04340918131095618fc61d823518fe2344112850d12d9029600289671be2377466a89ff0a6e0e744ee408f800a168451785150992289203dceff11ed01160288005008a01ec047861d0b461dac507835104b61b4c08483030bce02fc15583891de22f32047c5a3141e25a46b188ef011e0b3c508408f8c3a1dac36987690bf6120c74f83ad19aa285429b839d13c101ee00280450462168c3f58098808b001413e40359f1e04cc0524005808a17f4028808f02920d4401a825b000a06240868121025e064c1d6807b0c321dac37686d31dc6129c53a407b800a01445628edf021100d603d8149021e052403d8045006a04b406485fd00a218643ba86830ed21b943b586d30dda346c5ac8a8f05be0d643918e6b1ee20c3c1bd81db02fe0a540cf86cb1d8e2262064c5fd00a218643b486e50ed61bb44ae893f121a0b7c1ac87231cd63dc427d830f03b603dc14a8f49028100d6022808f0bfa01445738a4d01922b1427d861715a21dac376815715b213f4249803482af1b4c0fb4149808a01ec047814902ba11d420f82d70bfa01440a486190eea1a0c7668157022a2d6475b835914e9055e2fe8051029218643ba86830ed61bb40ab841e82bb107c0ae84d7083e0b5c2fe80510c321dac3768ecd084e346c547415d89ae17f402886190ed61dd434186ed02af3d6c4ac890d06b239ac68f837903fa1b9a0a4c41f05ae17f4028892102921c7c562414989ae032657084c90a2a2b42047c04500f617f404780510c321dac36980c9025a0524376835104b63b8c486815d14ea035c0ab8a8682bb) (ReplayFast.packedGroup 6 0x16c35886af1ed23c5403881870202332a02dc1f31c7e012469e80df0022372c01c8e0b03a2067c230825d0402149423f83ff083601c42f28e3d0cca143402acf0d01f90126705846100220974210847f0a5201546cf804900b6028a09dc0111b9610fc22486b31b3d040e1668e3901fe38ea080c4e71d0103fe07186be81f7149407d852f1c3d03ee040845b00c600446e5825d03ae036c0d2874104020ab435886971e2607ac2788dec80ab00446e5803f0a4a07740d1852f0d76387a027c4e919d900ee25e826e806f07b471d401181f6004463c8c7b020600ec09e80371c7a0154256839f02761c047a181010a060714416853d0c1900de008816f1a7a00ec6cf803701b214bc70f804f1c82115c1cb8441028a382c07f816b0e3503fe07f8e4101f610b4273819882d73da43bb414583420b4a027c011020604f4266820c8077097400880fb02de34f463c8c7b009e0514719803b0a5e11246998e1f1c820a7c06f81d708ae021c71c8e37055e3d920a2c01118f231ec1508d32820704f471f801102de34f40ad84cd020637b209ec4df002103ee63d8c79036e0042077ce45056a38e205ac57d01b21dea008c011012b025403e8d3c812b01b4145401181f605bc69e80ef1c7a025405a82ed002102d60778e3d04ba10fc02780b51b3d00460ad8ded0022134c06380ef1c7a12cc09e839505dd04f6259816f1a7a03bc71e803d01be01c4332868f027a38fc1068e410ad6115c5eb413d82de34f40778e3d007a037c03882870cc902560088c7b02de34f406f8095037e0704415409581de38f40b78d3d007a06746cf80b5012a19d408fcf69017b1c1c72140b584ba10fc22080bd0ede1a5c720401181de38f405a84e502d612cc0b7815b1c3e34f46f680df007a004408f80710cca33842ef830703b1047e0b78d3d01de0bb471e4011816a056c6f6816f1a7a05ac70f84e501de38f42a382ed007a037c259825d00e219943338f0d19c2169c35b8011077a10fc3a58e3f01fb09f43b240f9880a390a077c16f1a7a03e40ad8ded01de040c71f40f981fa02d40b780f907aa08cc09d40f9896603bc71f815b1bda03e407dc16b1c3d03e669e844d1b3e111c720813d080a11541cc80d917ca10fc08f83ef0eee074c33283e519c21a3c35b8145085e03e407d86050a6e16b427b411f9a7a036401b843681fb03f46f680ff1c16047c25984cb0d1a3d3c05a8e9d087e05ac0b78e1f1a7a037c22686211b3d047e07e8ded01de38fc0b78d3d0207390c20284bd018d03be02a80b518f231ec380839f07ae10fc0778e0b023e04ec016810101fa37b4133853d0c1a040c30384e484cf0e7c431826707ea1ca472084b301a6114c26584e90d1a1c642188299199104ee05f813a823f047c00c8e42823f047c05a80550e020e7c10c83d681df02d402a8701011603fc1cf80ef10590bbe71f8397041a390205ac25d016a12b426d874b1c7e05bc66584c9018e12f40ad8dec827b04f42be40b5887e12b471e816f1a7a12740b58e1f016a0bb62038e42816b037c176803d00e219943338ce10b4e02d41dd8e3f07260044231822b0966130435b8dec85db00f41ff841500e238fc33385a701690ba62f28e0a85c306943bc8f5484df05946f6425d81d60a2a049c6671e9e024a11fcc05180618da0e5c1cb051e34420e4c3551eb21ba41ad876b03e61bb40e4817d047e0f2a114c2d90a1e334a113c60b0bda188c66a83c70a7a0f4413785eb0916089c2b9412999e63b72052c0a51531047608e810d06da1b6c37584a30ea9047628580a106aa025c0e581f30239029605282e08213145c36740a5814a3e5436e8128814b0424576835b014a1d5437681298df6097411440a5846a0a3c09482f30552029212ec10915da1c3c4b0835505d204a2052c10915da27644b080a5118207ec114c229172d029612e84c909ae0292175c35b01420ba437d86dd0dda0db467d88b885d33b040f981c900d605f435c422988ea04a2084c22904620422114c1090bde08a45c68643031108a61148511172d08a6114810982122e72170c0bf13b10b7e05f841e85a70e5c22082bd1c8e0252105c31304150b3e088801c8587379400242958c0e0c62039c53d0c0e01ca0fbc6d30dba07da063c2950586031c1188b048587031c1198b04852309440b14253851e0092063c83b107e0a4458380c714aa094c15c8b0b1b3637ac50385a9035e340411a87810f0a1bb40078ee306aa249a15cc35b0b121ba467b877d0cba038c0eb88b484a7295416c82910a8e031c5838aa105462c2c0ec85890c323a243b58235065a1bb41a6825305a6220a151c33d00050a5605f8998852322a43b08b04801f1a0c33f8681001d0a26078875a8003000403841cf88b6038415881ce850f338478684bd08b620343d1427d88b638fa139c0150ef9042e2ac8033099e14b408541ef8a2207ba085c2ef021508666e78f33043109861308e630aad09be1e183d10ab109a64b1811516c909765b1811512c1096e1aa8840835b096c178823505560a8c048828f035a2fbc3aa425b8db61b8437586690eaa06b4147837284af0ed44d1424d88723b620e2c20d038a1142124c2751b4104c617682908217125c085405980f2027c09883cf00b108f61518fb1050508ee0e68004824f090412781270d4908b60b78175012d)))) (q (q (ReplayFast.packedGroup 6 0x363c36d8d9b13d202fc4be808d09a601a2048c091046a02a40468f3904fd0246039808d0056242408a823501222a4431e808d005602a41c783ad191e0ccc75d4091811a00ac05f8051029225f2046c4dd152202a452c80bf12fa02344f485fd01222a342c686170ed61b746a88162812302fc0c5897c811b023445480a8811b137454880150152296454684c914f609841f383311cb501d60a4802a80e702fc4be40718c0e18f418c8cd508ce104c1cf84d3052a01cc75e406994f600ac2418da50a6e2a3a02dcce50806336a02bc43f0321015629e86070852335431e853b04f60a52011c3330045013e26f815e8093015c214404183fa149a01fc11512a900ee28583550142072c154403986b609ca015cb590e12168c0598b228047033416585be803f140c282801c802337a472a4001812a00ec69e803f1c7a0bb400080111b9600ec69e80390082106407f4001800200fc71e803b05da34f2000c0111b9600ec69e803900ea00047208457003e0104024822b005e00fc71e83970046387c332868f085a0af42738e0b03ca0654109856a803f0104024822b003e00fc71e80011c82097463c8c7b087e11040158d9e8093118c020403f807e0154020403f807634f402080231c3e000472080111b96097463c8c7b08c62f4401f8ded0092367c06c856f087e115c0f080ff00b61a347058f15009d01262268053005500fe01f80418046387c0b0803b1bda38fc0008e410022372c69e8039009201a4020878a80d334f407c8e3e809322c46f64043808e1d94020c70d0e223a44337806919b100ee011810080571d2c051861f185d008e01580231c7a0004720845703ae021c01d80411a7a017408f8f40808300ac0008e4108ae075c04381651bda017c7938e388077038c71c402b809234f4021842104ba12cc01d8e3f0ea20ab4231802b01aa010470581ed1c760acc71c4041809234f4021842102ca37b405380011c82008c71e83970022372c0cf84e903aa0e1c38e8041057a1ab421f80fd01c9012605380111b96008c71e8047011a0ffc0388665082a012471f408d804638f4176802300da010c25982ad002238f40f9825d012238fc231875100560354046817a812300446e58047014e01c43328049850e37b40248e38811b000472081eb037a046a021c0a70022372c0118e3d008e000472080431bda023469e8091016a38fc66580c2816b130417680c6812300446e580231c7a011c0008e4108ae0ffc03886651e1a1d9420a8e3e811b010c137404984ba0acc15782b51c7638dc722808d0361010e0008e410092367c71c82af1c6e0a741424023812237b40088dcb016a3d5478986b1008602f405382c70a4a008c1ff80011c8209740248d9f089a11fc23280ee817b02446f680b50022372c07880011c82115c043844f1c7102d625980ec8123008c0b28d3d1c86101471f803f89822f42011c043017a382c045803f03d602440008e4108ae075c0088dcb04ba017401c80df00e219943358f0d0d1e008c2e682ad0402035423284631c8a38fc1cc878b07d614342d68432807f00446e58ded007e34f401c80df00e219946708287016900fe20d80011c8200fc6cf8577089a03ec06384c904660b2205ec0011c8200446e580f309d217941c38d3d0d363c4c0b28ded0f4602d67aa8e3f00ab12cc5e840438022372c0ce81a50aee367a01bc0b1036a1b42000c0bd00aa367c0008e1f0022372c0d280dd1c7a011c01b843f008634f466580b4817b000470f81d700aa367c0088dcb08c2036c12e841506ba12cc26080ff1bda1a341708f4f0a4a04ec23f405588920152048c1651a7901560008e1f04ba00dc20a820d099a1d2a000c0111b96037471e804704ba31e463d80011b3e1184224856f064638fc1ff84211c8602447228055095d024622484610b7a06ec6b0842480ab3dcc69e400182ea04f404880dd1c7a34f406c800101fe3a4433580bc800334f425980dd1c7a004471f8ccb00020154332413d81ba38f40088dcb02c237b4078835d1c7e09f43d184bd0d2a1c443b284011c85046e0088dcb03ce07ac1748e1e8207135c1ea410182ea387a07fc0111b9612cc2608e831bd9037620d831708c2111c01b83231c3d016e04080111b96097407881e117e23364156868d0aba3d3c3598e1e807f00446e581a5007e37b407881d3009212cc02d86890236127407f843f0d66037433885250d1e1084272850d0b8638fc6ff8d6681ff37b402481d30022372c07d8e3d08820374292842101c903ee2598ded01db2f4445840e584ba1d2c458405b809200446e581a501b6097433a86b10d660b1c21f84410a4a38f420888b0809300446e58f550d1a3d3c22186b2808710fc0088dcb088e112409d8e3d1b3e19d433b8f4f0102036c78985cd0086382c02481651f1a37b42598f54808700446e580f301da010c28684cb04dd012671f80630022372c12e827d03ae00ec7db8cd9055a37b40f58696806f38fc230825d18f231ec02480371a7a108423f80fb1b3e06dc0724037809238fc0088dcb00da037c02d86650cd63c342e68037033a06946cf857719960a1c0828dec806f09740808e3d1c8612bc72281d7020638e434b80ff006d0406230825d083611fc07ec5250989016e008821f1b9501260f980111b96382c079819f03a2012469e803901be) (q (ReplayFast.packedGroup 6 0x1642010c093043d0036027810e8017043401d400980121684005876b0041002e05f86ed00e50026004800b06ea00140068083010a02d43b586ed015d00360048051001a1d343b6861c801b0204222800d01a200240058375000a14f475e82770012014404380851e1e0eac725400d8012002c1ba80050102111403f8083010e021405585330b82171c2e480dd0ed61b743768731015a17bc0068ebd026208d4024813f09d61a1c1a482f501a607fc3de40d3817e1f2a056c00b010a3b5c40540ab8012002c1ba80050102111404380850b3e16a405580ad0ed602d2056c00b0106021437687b1101502ae004800b06ea0b0a040c087010a310a005c00901020a44028800b015633fc3f9400b8012020400580b5039902ae00480b50103002c040876b0dda02fc05680aa81a3168c43040ad8dda168403940ab89761f52040c5ef0ed61a6404180810156190c0278071017e1ef41a68511100e06246f78d30815702fc2f7804f0ed61bb425480910c861a640418081010a14443e581890f1e06a41a381f306ae208a039c41f09522042005c02100161daa010cebf0011002e37680bf01a1002601084dd015602fc005800900e6020c043808101a61f2c3df878f012202b424281fb0ddd034e06980ab0042002c03984d301ae0454399813a81af21bc015881d02521cbc5f340d38016002404180870f4a1e745ee87370d0212a43c940d18f7e12a43fb40af8f622042056c0bf0f8902ae270802080170084039808301020214055800b102220bc3d886f30cd22f9c45d80d7083e302426e887c801700840398083010a02b4057863d01a21fdc3df83471a420cac00540d1810602143d887bd0b46039c3fd40af815a12a405785a1101502be01080ad095201cc3fb80ab00fe021c042804f00e22f9c35386690b46195c37f87fb1886333c22282270fc902b605580210106021c04080850de21bcc32b86690b42310c22280d1015e302405687ff0246202a068c0731db6209c5f380d7116502be00480730f7e04043ea804f012102b601080730106020460480ad104e21dc5f384d5116502b604180851d7a08d411740ab8012020c04380850f261ed405586f10cae168462187ab088a3af476d8235045e1e3a055c00900e6020c04287930f621e52010c0090f7601cc41a8119117e2f9c35086eb023e2052004c009102a002405f87e301060214117823500d621a42d188cc801301cc270800880171f9c1ad87e4801302bc01080db03e2020404380851b4e00246d68f030589002604380db0102008400486391b6d002626980210102021c06d81f1065236b412d857b1b0a046c25e8db10012138c62f40098102021c0058009015602b42af85791b460c2c4f9826a815f096c01080db03e2021c04080851b4e034c06880ae81b7036c0108355054d036e12d8469027a1cfc06d8021010602046c986391b1904f612d8cf2823720841ad880280430d54420802107c618f41d480a10236144442d85a3114d046e0418087010a209444d807100561cd43d840218c7a06e41aa85ed004218da06dccf31a2e39da010c0870102021431183e300422f6c06d8be880430f8c36b862301423eb421c82990042034c21d407380e6138408d40db9a2e036a098c52d07c5046e03981198232013c4624073823601cc0988815010e020c08d8073026222b409e888117ba1cdc340811f8952047a09ec073023604c4456850d0992225a098c0bf026104ee4038c39095104c609884d30a2a2212098c4dd09a604a439b8681027612a4098413b8a1a1f22098c50d100504a6041808717ba14344364073823622fc44d84d31112121c0418087017e13ac03987370d0212a4038411b8546046a091c4d9098e015208dc62302361eec27f88cd0b420634462411b8236047e05f87e28237046c13c88808237020c0408c090d421bac254881482331684466410197ce1e3a076c0ed012103fe0378fa281fb190c1d440fb9c9a39441bb8e2c81f32fdc5fc863680a70f6c02982aa81e716845bd40ef94fa0d6c56640ed86da01c2072cf9500e1037e03582351ee9037600a861881b7188c09440d98936048a066c331026101ee014807a818f3e2c0bf40bd809e029e0538a5a816b00547ac40a7814e02d427084d30179030e28a80c6816b0bcc58e81d9002a329405a82030992135c05ec0c70a2a2c4a05acb1d0bee076400a86190ed61bb47448235016a2a9c051c64311060a3c3aa8357014502d658e81d9002a3a2411a825319ed029e05f899e81470cb41c54095988e119408c409185221c12039c2a3083e01cc622408d88b201c2039c07311522732039c08d00e600546cd89d080e725bc046898f00e2024468087810dda39ac147807313a216242a489ca80e725bc68087810dda39ac14785491396162c039409180e219e44c7896f0c0a02343e687d10b6616d42b3835f1ee206ac35481d70dfa3d4c7d3408d811a2744002808d13a23d643ba86830bfe263c3e687d109ea09cc60883790b6616d42b1408d9b361374015898f12de138c4ce8deb0b523404232878102321b4c4e58c1d09a626e2039c4e3133901c614880a880d302a4034808d152200ac52c8071151a163405f897d029208cc4844071811a024401580a919aa08cc1d689090f5e01ca034c0a900d201c45464069812202fc6cd897d13d2) (ReplayFast.packedGroup 6 0x540ab836706ca01c47448235059d008602380210a2a0254295404796d6008605f8047083e168401040478992010c01e80850b42025402180730079010e6cd8022807b008c1a6814b004602fc4e4895315120d3419783c50cb20d5c0f9803d16aa13245a4403d822a06b2018cd6316a1008e04a80230062065c51580511eb63d6411a876b11061bb41478d21150900c604a82a317160a8c0834023817e0a8c4e48197004302544e14019860e0012004c0090c5616fa004c01902f2002200cc00900fa32f400c85ed00f6002431885ef0c6618ac2f88021196a1004658816f09ca05d40b282c901f212cc6298c1b087e02f47aa8bc10d65008600c85ed1932002431886330c5617c42358021196205bc272817502ca03ac07c84b318a6306c23f804701c6075c02f80f11eaa10fc34686931e263d3c36c86b317be112465c80b1072e115c65680dd03f2086c21c8c8a804300242f785f1009900662f785ed0be211e423a807b197a0f5465880510175002602185f10bde002405385d30b9e17b41ea847502660e7c31980228013029c021817700f600c40048407003231842f885ef0bda01ec23a80bb0a4a101c01e816718560a6c0ce801d04f6030a00cc04300f600c40538009080e05dc63080a7008605c403d80310012101c31886330c5608fc0eb80430bda17c427284b3014e059c03d80310012101c10f866519c23364615400982ee17b42f88c9f18b20384004847509ca059c259817118463a645fe400982ee31642e785ed0be2174c00481330e9605c40748bfd00422f8a004c0490012115c69f8cd6801305dc62c804908e211f464f805d00b6337c66d80190012330c16680d503da30f40e38cd709d20d0c0b88bfc80b718ac6ec404980b601ea021c0a7006218ac2df841b082a0ffc0b3817102ee0324070804300ee0064335866d0db2189c02480cb184a2ffc62d80b1198e0b3409c81ed015a3102065c0770cda1b647b4866501c2017422d81cf050e303c60581d7016207e460f820b1825010e31886330c56339466d8c2b008608fa064cc9f1942305c5f9804388b612f402140a78062029c0658c53019211ec64c805d0c5610542df8cbd196a006422d81b1001232b2064c0cb18a6029c01885ef0be201ec069847507aa0322069c07b03ae3264070805d0c6217bc319862b0bda17c4272815b0982053c63b80f9196a100c65883d5088e10fc05e811119721acc1568c690ce1032e0b080a78196081420a807b0062029c0658205082a00c42f785f1196220a41ea8bdf087e0502065cc1b0062034c25e8cb5082a2f4406540d38062034c2f685f109ca105420d8cb5034e32c2069c5ef0be211e423a83d5019701ec064ccb1014f101c65e403190ce2ea40f08031014e0ffc20a841b178e2f1425e845b0eca1c347488cd910aa2e92053c5ed0be2139405385f10bda139423a85ef07aa2f14065807b07be17dc02880c88063219c10284b317522efc20a81e100be2eec0bb8171175e2e940718cd90d263c4c36c8bbb0c5616fc0188579176a0ac416840318c5616fc5dd882d10c600c45e583310c96115c5da82b101a5029e2f785f108f211d403d83d5014e2f3a061cca7190a0384198833b0e160dac66640bd996211345ef405b80da016c053c0a70e062f1a053c401080a2f1203dc07b09c2037c03d80c307c2029c05e875c814f01ec05380110e71029e06180fb1152029c08085a1162d040603d8607014e168457e81850202070c20f410186be0404360892e8203047452f40c3817a029c06185a1163d03ee26e807a8187030c151807a818701ec00880a70326037c03d80111bd6029c2d485a1141a21440618aaa81eb0cfc65740df9b3601ea061c35f05ae17fc29a8c65035e1e043c18785047208dc2a886dd0ebe1aa435586830ada3ac407a8c3f06f60e6c25c81d3023102f6008807b80f602f42a38475030901ee03d8291014d01ee03d823b017e02d43b582d50b422c5c20f80df125e07dc0618afc81bf08ec05f841f016a1dac36e874500a202841aa80c315fa33a406f8d0a8187132406140b78dd207cc05b40f78bee02d43b586dd002a3e5467b8039020208dc084405399d2014c06fc49f01bd02de1ad81da80f70a44121407584aa107a02ac09100ea2552029c0151a19008e6d78052802318f402785bf1b36048c036842101d605bc774862f09a60cfc7108175027e01542158f870bb617742ec82190852155c03d8023075a111c22583f7002202dc07d8037022e12843938653081615aa008c0b7009e15ac0a383e701ee0042091c1230c7a373c2df8d9b0c960cfc14541238c7a327419f863d0516008c146411f83de1712072c0e50121046e79c820702b103ce079811b165d03ce07980b316e9039e680845f06be0b5c341867f0cc20de41bd8d8f1d42038c0eb80e68237168c5bd4037806e1d8c1288ac0806f1d8c0b18ac0804f03740134009801200da08cc0090e9d040600482b881cf002474940dd801213ba06dc0090d09035e004829681a700247a040d180121b1a057c0091e4d02b60cf81d4815714445ca40938766095a043c515144101ce0398b50810b25446b18b52810718643b586dd010a0bec0968082810b18643b586dd1f2a241c6b18a6c8107014430c876b0dba3e54040ca8700ff168c53240739ac62532024c55f00a2))) (q (q (ReplayFast.packedGroup 6 0x60368001075a08ec239807b016a1dc43298015081d000611d80b50ed61b4c239807b003238c40c986dd000208d402582410b423e540038a748003029c050819904760c1c00a80b50ed61b740c9847300f60bcc050833100321dc432986ed013e0a3c7d88001043a3ca41ab875501560bdc6df82dd004d02ae19881650672098c2d086e280c33ec419880cd0499009e036840f00c20ebc1db80dd004e1a34158816902ca37ca04fc23b08e6028404f80b50ed61b4c03d8e31002a166c1988dd71c2e0a1413a826d02ea359c0038e2f1cb6067c12240a7826a064c2398d2f047602d43b586d300f6006471880151a52077c01b82a5051e168467b8a74800f141c79b800680f3141c198807b051a01b403c816f000e026e1d6840e811f0cc465f408d869a08f2043c3f7003102162fd815c81030ad4057402f899a00f4017833102ea05ca017c03d017e02d43b586dd005e006404082350a220392040c03d066205d4037823c805f01c401785311d8a030407f806f007a020400e809b09fa1c4a040c1430d4a13441078322805f00f40668071005e093c00e809f0a4500be01e8085005e125c2688080810b00f407f8033092a082410a828101aa0fcc6284081905a3142038c03d0102130c109809100e21324015806f016a1dac36986ed0dba005410880850b4a021c0cd800b166602dc55940878dba154c0724085842602040f9821100fd02060f980808107168453a40819a6e02d203fc08d15b900460088b9080ef0ec403d40738c4a023a02fc645011d011602f804502aa2ba202fcb9500ee01fc51d807301560064249895f152e0d8c26884c900f6017c54b8b61022a049400b84fd017501fe0228ae900070cbc001407d869a01fa039cb95008a2ba4040803a808b017c03e8045152e01f400c8375099a01cc4af812b02a501f61ba8a971bf201f45bc80830a2a2e52041c6010106257c05f89d7010e04bc0be8084810f020c4af89d7001e1e1431d82d90902156c2c98b9e810b018c26b8b6080fb0dd454b8df900be0dd4041807d1c0a23040be8f570255020e040807315d1020631184ff069e01fe321804c80fb257c08a8b6100fa135c5ca407d92be04545b085151b99005e00b8e0480e702fc61a837500e6043a03bc51516f101ce4eb8a97023a2ba2031c1151c09017e05f89d680bb063c063405b82a2004456980bf1316017401e80b50ed61b7402d801d046a017a02dc05b02a1017e7ca8a4480b7016c569803d016a1dac36e80bf1316058c11a812d05f5016e05f898b00ba245c02d8ad280bb2b4c1488acd00a202fc4c58f590ed61b7437685a5155e2914005cf9506da08d4005405b9ac600da004c0090215015e00481b680a7002473d404d801218da024c4fd0031010e288802a807b00c4002403b8a220062018c33b0005008e23a8d4c803300c4011801909c22b5428a8042803300f4018803b06be0c1c1ba80190092142c0f1404988ba0dac07a403b8062366c018803b1452134c043403d80620044018803b1702134c693403b89c200c6011803d000a00ec00c804900622a1479c807e8063012401e80b50ed61b740268f95046a058c018404d809202fc01d801913863ce46d440498b4200ea023cf9505b2015a01dc2911712006401d8509004636d405f8ad900320d5454382eb083d00ee004801900763df40db8291008e2a1405f803d016a1dac36e8745002a00644bd807100a629b2023c081007700f405a87750d061dc432a876b0dda1b7400a83070bee00640ce80490dd23e9c01c80e303ae0ad422f8047051e009411a8f95007501260118ad8807702fc01d404786b63b5c1a385c905ca0b8c0c3869f0d3a191c06880d70b6e018c2b8403b852200f400a80230032270c4c681c91cb900d67ac87750d061dac376865b19ee1ba47d3803903ba0aec071845f066900c601e801900a22e247ac8ca51d121dac08682350dda00ec59a40238746006600c80310046012400c8106806313840114021876a01ea00cc05b0032013401080b500ba085c01a8031016a011c3b5405d806a1ad2010c015009a016c0108919029200da00cc023009e0062026c023017e013405f80230b4a11d44d3405b89ae008a02bc7750d061dac3768ec11f4e228476b404d809e270a024c04f1715011e0fb8a6c806b013c011c023017e00d4048851509a626da01ac0231b36011c36e86fb0db61b94739803500920b5c1af86031a0230fc750837b06f20c4422f81e1057e038c0574049806a28a4479870f13cd011e011804711e6279c7a38048808f008c02388bd009313742698b46808f008c269811e806b008c26e8021006e008401a89f90042246405f898d022a008c646804389a62b2201acd9b004700840118adb004202fc4c689191ac600dc56c80510b4616845588ad709920fa40b18035046a020a011c021017e008c048894b170a001405a821700e1008e1188023150e16845424023817e008c46e87cf1391008e01182351f2a1b7437d80430e1e254a021cf950cfe1dd401080b50009008e011803d85221922011c0570046151c75e80511eb2145c3ba800f06b61ba433186830f42253c1bc81f503fa16ac15a84f301b5008e00c80230f4225342d080f68047085c05a4019804200640cb8a2a804300841a6814b00450086010889d017e02440118043007a) (ReplayFast.packedGroup 6 0x2e468e4009800a141c148803d016a1dc4329801509b6132403d80010012004c02c800a80273cdc44781831185002e01e800b04da004c00284d7007a02d43b586dd017e043430480ed041e00ea009c0050016135c002803d04da077c019855904e20a44264800102220364067400b800a00f41988507016a1dc4329801509b601ec141806d02de059419c809b064900267c1803c800f001c00284c90012007c000800b007a005405f89bb045229f2004c0050046002c00983cf0a1200242a1851d00ba0062004c005001200f4259800b00260f047984023803e00040118009007a004c05a87710ca60eb403d80151ccd008e28a8b908027004c035800a8027002c00285091e6e049c2478012803f3ce4005c01f0016081c002848d0012142404e801307b2031a00fc00b000a0fe404c400b801208cc00c8005007a02d401b80bf00023534264800b0b462b9c01a8a948017000428e8b2c8013136c002400789ae001614880090046000400f8355000a02d43b586dd0dda009c016810d000e028404b800b03e60844038807f0aca29f2003c005004e001c000802909a2145459685a3004900a605a876b0dba0cc405f80e5046a32fa012c01f000a02d401180010a2a29f41d1803500b5001e03d8027000a02d43b580010012007c01482350dda008c6af80070746009428a828f00c203bc3aa4029816a1dac36986dd0046000417a8f950b9612841d88a68804f007c002802706620a4c02b4027803e00140048331016a1dac36e84df00f60d54282805f0dda00540118001045a040c01383b1156a02dc53440279966015a002c0050746007e0148009017e000403a800500a2008c00f8027029211d469d4027816a1dac36e8023017e00040138954803f008c0008d63003d00a600080510012008c05f834d02aa01d47ac876b0dba1b4c01e8e49005e00a402a801f803e242a004c291000221cc01e80391582371c00a85f704e6304432e845f03ae002201cc039069a05542a0802f1c9100e623c802b00020a44268836e806b1dac36e8046805b33a4011c023017e00040168051006e00d46a640378a36190c36f403588ea000405f89911eb21dcc33d87d30bee02442d780410a32145c675837d06c202ba016c231004702fc000802d009e008a016c3a3017e0004016829112fd00b605f8001005a0a444c8402d8bee02fc048800106b6186c28884590cc61dd428c8517003207f43418cbb031e3e9c15a81590afd00a60008c331e8e29f2013c11501d9007e69d8f590ed61bb4000801f123a145401c835b128e165428883470582006200fcf590ed61bb400080bf11c23a2411a80a2803701440008d4d1d12001e12f8a94800702d43b4872d0ee2195400a830707ce15b42b884bf057e099434882888003169400380030002006c1aa84c9003e2abc01381e90a2a2aca013c6230a3a006200fc07301f9006e0cb80010b42000c003801f04f202fc535801900061324000801b0a3a269200fc01d046a00545208e89130e0d44173401b8002065c00e814d0169001e1ba8005000e3d643ba86830002000c26485a110ca2cc45358ec11f4e00e4290851f0013038c0404007802a08ea001c23b017e000c05a876b046a16942d086dd0002107c7ca8a6a800702d43b586d3011e01ec00380191c62010c00180b50ed61b4c047807b000e00647188037017e000400e83550dda1b7400a801f0b4a268c05b8a60800f0004047854707aa00541988e590006001c01b8001003a0d54047807b09fe02fc05a876b0dda1b7400a8093016e04da003c547002a023c00083d500f60ed41988e58800311cc03d8193047602d43b586ed0dba005400385a10002002c54084c90a1e29d41da82228003006c2d080070002064c11d80b50ed61b742a3820f121a1edc4a48f9506da01bc11a810d019a05b47c185450011006e2d0800109fa188c0c9823b016a1dac3ba8027099207dc00d4027832616840038001047602d43b586dd002a2a0444981491f2a2d3411b8279006a016a003c007047602d43b586d308e601ec60e800103261bb436e8015005204342d0802700163e5449f87b3046e00d413c8920804f29d40138065075a088a014c007047602d43b581930dba16141b685a1004f143c4864007847602d43b586d308e601ec60e800109fa188c0c986dd0d321dd42d0801b091a001c086836d04f2293411284d700d1006e53a800f00fa00da003c23b032602d400085a10eea001c00782790476005405a876b0326000403283ad044608d4239807b0ee2194c7c18e6715d5001e2a384d70a2a02a2000c193047602d43b586dd0ed200640038f95000215340424001832608ec05a876b0dba001c376800b00021b4c239807b003238c40148027047613240c980b50ed61b747ca82350eea003c2d0801b15a100a611d80b50ed61b740c980070dda002c369847300f600647188027047602d43b586ed0326001c00c818111720d5c369847300f638c43ba800f10e200da013c5a1127e13244a4401b865a0232003c007099200642d0851d150100060b78000800f08ec05a876b0da611cc03d80191c62020a000c001047602d43b586d308e601ec00c8e31032601b43b886530dba005420785a10aa63e5453a40018476000400d8029005a11cc0c980b50ee2194c3b58015000e0eb4111823500f1)) (q (ReplayFast.packedGroup 5 0x8c00d8005003e002400584831d3e1c9c390872b0ca60034518831f0006003a006ce731e7a039a005c02114460b5c2d2824b1656014c4a24009802600ac00380210036004400f851501e6000c0d98007002600ac010801b0a2a168400085d70046289c02982d704962522003c01b000a0adc00d8005017e08841af80010bae176c015801b00260014008801f00162dbc00380371ba2003400a8009006a00b4728400b8a221454079801d0092002c0be8b770d9229f200ecb2d003a251c00480328057006c002801100560dbc2d08258806f28bc6468b6e806b083404340019d860002019c45d000100c60188ade805f00c402d402d80620daa014c03115b9009e01889fa804b0cfc00040238c7a000200fcdff0001007603b87f11d723bfa00dc4d30001006616b8605004214d403340179b36000200ac03f0055004e271800080231374000c0010522008a000c0b30001003e204807a801b0f9c03d400b87fa0062004c4ff0031001e0088026800b13840278001800a16840004005800a135c00280130a2a13240044005802e08c4002801d001e004c00b801f002a003400c801b001600040118007041e1c3c37d81f7048e107a00bc00d0032001400e800b09fe0d5408d8023000e0bac16f400f801a00643118057000e0b7c002801d06b6007c00680190036009400780630e5605f47ab8ec70011005600680190036001400e801506be02fc20f802d004a00a46468013001213e42498017000d00b605f841f000a007400a835f001a0064005811b004604740034029800a007400f8025198900360068511002500360038029003e001400e835b001a047416f40298036001400e835b0302018c16f400180020112006c0010019009e00080a4804b000413440238002043a00fc00112c500760008aee803700045b24015800228f2009c0011731002e00088ce801300045bf400780022a6a002c001000a055463840058002188c1a68643012a013427e810e8007162c03d40018002001c00e8251046a02fc00d40018016001426b8007007a136c264800904a20904198824f046a02d43b586dd00f602fc00080e5002a077c009855902fa0414124800311c23e5448540038002048405f80b50ed61b7407287730cf61a6400f80231f2a0bd453e8a930b92172c16d8002804700dc0008007017e16bc293401f806e02fc00082fb0f0e264200ac005007a02d43b586dd0d32001c01b80bf0002043430482fb041e2644470897f018a0062009c009049e0904002800b093200f40ef81130d49002e00284d7007a0cc40048251046a02d43b586dd000e00dc05f8001011602243d687d705f6) (ReplayFast.packedGroup 1 0x25002e0a44015801f0036004c0028001005e000c28a8031005200640134003817e14540484001817e001c3ac80130056001c01080010bae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26560 : (runProg 6 (evenMask 217) (s26560,get4 s26560 0) p26560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h47 h54 h63 h64 h76 h84 h86 h93 h104 h108 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u88 := (R u120 (R u86 (R u84 Z1221 84) 86) 120)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u111 := (R u47 Z2401 47)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s26560 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4386 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z780 u12 12),(R Z5439 u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1821,Z6148,Z1821,Z1821⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7297 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4583,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1010 84),(R (R Z5555 u93 93) u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2083,Z6424,Z2083,Z2083⟩,Z3386⟩,⟨⟨(R u65 Z421 65),(R Z4967 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1338,Z5672,Z1338,Z1338⟩,⟨(R u126 Z2386 126),(R Z6729 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3619⟩,⟨⟨Z609,(R (R Z5336 u93 93) u117 117),Z609,Z609⟩,⟨Z1635,Z5817,Z1635,Z1635⟩,⟨(R Z2662 u116 116),(R Z6899 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4435,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z823 1),Z5473,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z6200,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R Z3119 u116 116),Z7416,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u86 Z293 86),Z4628,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u86 Z1119 86),Z5589,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6506 u88 88),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3451⟩,⟨⟨(R u76 Z469 76),(R Z4987 u117 117),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1391,(R Z5703 u117 117),Z1391,Z1391⟩,⟨(R u63 (R u47 Z2420 47) 63),(R Z6762 u116 116),(R u63 (R u47 Z2420 47) 63),(R u63 (R u47 Z2420 47) 63)⟩,Z3707⟩,⟨⟨Z654,(R Z5359 u117 117),Z654,Z654⟩,⟨(R u65 Z1692 65),(R Z5864 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6964,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z4089⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4482,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 (R u84 Z891 84) 86),(R Z5510 u93 93),(R u86 (R u84 Z891 84) 86),(R u86 (R u84 Z891 84) 86)⟩,⟨Z1931,Z6266,Z1931,Z1931⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7591 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4675,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),Z5611,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2224 108),(R Z6568 u28 28),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3503⟩,⟨⟨(R Z515 u12 12),Z5019,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1461,(R Z5743 u117 117),Z1461,Z1461⟩,⟨(R u121 Z2542 121),Z6810,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3762⟩,⟨⟨Z696,Z5390,Z696,Z696⟩,⟨Z1743,(R Z5992 u28 28),Z1743,Z1743⟩,⟨(R u57 Z2939 57),Z7061,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4266⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4531,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z917,(R Z5532 u93 93),Z917,Z917⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6342 u116 116),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3339,Z7802,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z340 7),Z4946,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1250 57),(R Z5634 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6628,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3569⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z5049,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u63 Z1562 63),Z5777,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2614,Z6857,Z2614,Z2614⟩,Z3839⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R Z5420 u93 93),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨Z1767,Z6068,Z1767,Z1767⟩,⟨(R u121 Z2959 121),(R Z7161 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4394 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z790 76),Z5447,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1839 u40 40) u44 44),Z6172,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u121 Z3047 121),Z7313,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4595,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5564 u93 93),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u57 Z2097 57),(R Z6452 u88 88),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3415⟩,⟨⟨(R u65 Z431 65),(R Z4972 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1355,(R Z5676 u117 117),Z1355,Z1355⟩,⟨(R u126 Z2393 126),Z6740,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3644⟩,⟨⟨Z625,Z5342,Z625,Z625⟩,⟨(R Z1653 u88 88),(R Z5824 u117 117),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2668,Z6920,Z2668,Z2668⟩,Z3935⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4448,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z843 65),Z5481,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1885,Z6212,Z1885,Z1885⟩,⟨(R u126 Z3199 126),(R (R Z7442 u88 88) u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4636 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R u86 Z1127 86) u118 118),Z5593,(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R u108 Z2164 108),(R (R Z6528 u88 88) u116 116),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3456⟩,⟨⟨Z476,Z4994,Z476,Z476⟩,⟨(R u76 Z1423 76),Z5715,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6780,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,Z3713⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5366,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),Z5962,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2825,(R Z6985 u88 88),Z2825,Z2825⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4490,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z897 86),(R Z5514 u93 93),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u104 Z1954 104),Z6292,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3318,(R Z7616 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z327 71),(R Z4695 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),Z5617,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6576,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3519⟩,⟨⟨(R u76 Z520 76),(R Z5025 u117 117),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5754,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u54 Z2561 54),Z6823,(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3789⟩,⟨⟨Z702,Z5395,Z702,Z702⟩,⟨Z1752,Z6004,Z1752,Z1752⟩,⟨(R u57 Z2946 57),Z7076,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4279⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4547,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z942 u20 20),(R Z5536 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2019 71),(R Z6360 u88 88),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3353⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4952 u93 93),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1270 121),Z5641,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u47 Z2310 47),Z6652,(R u47 Z2310 47),(R u47 Z2310 47)⟩,Z3579⟩,⟨⟨(R u76 Z584 76),Z5316,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1600 u93 93),Z5791,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2623,Z6884,Z2623,Z2623⟩,Z3858⟩,⟨⟨(R u71 Z739 71),(R Z5424 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1787,Z6080,Z1787,Z1787⟩,⟨(R u121 Z2963 121),(R Z7200 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4407 u93 93) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z796 76),Z5455,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u104 Z1845 104),Z6184,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z3060 121),Z7336,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z247,Z4603,Z247,Z247⟩,⟨Z1034,(R Z5570 u93 93),Z1034,Z1034⟩,⟨(R u121 Z2119 121),Z6468,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3427⟩,⟨⟨Z450,Z4979,Z450,Z450⟩,⟨(R Z1365 u28 28),(R Z5683 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u63 (R u47 Z2404 47) 63),Z6748,(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,Z3651⟩,⟨⟨Z638,Z5346,Z638,Z638⟩,⟨(R Z1658 u88 88),Z5838,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R (R Z2691 u20 20) u56 56),Z6926,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,(R Z4065 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4461,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),Z5489,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1895,Z6236,Z1895,Z1895⟩,⟨(R u126 Z3205 126),(R Z7466 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4650,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),Z5600,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2187,(R Z6538 u28 28),Z2187,Z2187⟩,Z3471⟩,⟨⟨(R u76 Z481 76),Z5006,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5721 u117 117),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u104 Z2500 104),Z6785,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3735⟩,⟨⟨Z680,Z5375,Z680,Z680⟩,⟨Z1723,Z5972,Z1723,Z1723⟩,⟨(R u63 Z2840 63),Z7016,(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4103⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4497 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 (R u84 Z903 84) 86),(R Z5521 u93 93),(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨(R Z1975 u118 118),(R Z6308 u88 88),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3322,(R Z7734 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z331 71),Z4937,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1205 u20 20) u22 22) u56 56),(R Z5621 u117 117),(R (R (R Z1205 u20 20) u22 22) u56 56),(R (R (R Z1205 u20 20) u22 22) u56 56)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6600,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,Z3545⟩,⟨⟨(R u76 Z529 76),(R Z5032 u117 117),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u126 (R u86 Z1544 86) 126),Z5762,(R u126 (R u86 Z1544 86) 126),(R u126 (R u86 Z1544 86) 126)⟩,⟨(R u54 Z2573 54),(R (R Z6837 u88 88) u116 116),(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3817⟩,⟨⟨(R u7 Z707 7),Z5401,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1757,Z6028,Z1757,Z1757⟩,⟨(R u121 Z2951 121),(R Z7121 u88 88),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4287⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4562,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z948 84),(R Z5545 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6380,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,Z3372⟩,⟨⟨(R u1 Z389 1),Z4956,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1282 u93 93),Z5657,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2344 u111 111),Z6714,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3594⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z5321,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R Z1604 u127 127),Z5797,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2637,Z6888,Z2637,Z2637⟩,Z3862⟩,⟨⟨(R Z754 u111 111),Z5431,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1794,Z6124,Z1794,Z1794⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7225 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4427,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z808,Z5466,Z808,Z808⟩,⟨(R u108 Z1853 108),(R Z6192 u88 88),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7370,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u86 Z287 86),Z4622,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5579 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2126 121),(R (R Z6494 u28 28) u88 88),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3443⟩,⟨⟨(R Z461 u12 12),Z4983,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1384,Z5693,Z1384,Z1384⟩,⟨(R u63 (R u47 Z2411 47) 63),(R Z6753 u88 88),(R u63 (R u47 Z2411 47) 63),(R u63 (R u47 Z2411 47) 63)⟩,Z3663⟩,⟨⟨(R Z650 u93 93),Z5354,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u1 Z1672 1),(R Z5848 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u54 Z2726 54),(R Z6936 u28 28),(R u54 Z2726 54),(R u54 Z2726 54)⟩,Z4078⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4474,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z884,(R Z5495 u117 117),Z884,Z884⟩,⟨(R Z1920 u117 117),(R Z6256 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u63 (R u47 Z3231 47) 63),(R (R Z7578 u28 28) u88 88),(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4658 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R Z5604 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2204,(R Z6546 u28 28),Z2204,Z2204⟩,Z3495⟩,⟨⟨Z486,Z5014,Z486,Z486⟩,⟨(R u76 Z1436 76),Z5732,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u57 Z2521 57),Z6800,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3756⟩,⟨⟨Z687,Z5383,Z687,Z687⟩,⟨Z1729,Z5984,Z1729,Z1729⟩,⟨(R u120 Z2858 120),Z7046,(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4114⟩⟩,⟨⟨⟨Z87,Z4514,Z87,Z87⟩,⟨(R u86 Z907 86),(R Z5525 u93 93),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R u7 Z1993 7),Z6318,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3326,(R (R Z7746 u28 28) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z335 7),Z4941,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),(R Z5628 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2282 108),Z6608,(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3550⟩,⟨⟨(R u76 Z573 76),(R Z5038 u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1554,(R Z5770 u117 117),Z1554,Z1554⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R Z6846 u28 28) u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3825⟩,⟨⟨(R u7 Z716 7),Z5410,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1761,Z6052,Z1761,Z1761⟩,⟨(R u121 Z2955 121),Z7145,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4295⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4568,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z969,(R Z5551 u93 93),Z969,Z969⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z6410 u28 28),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,Z3378⟩,⟨⟨(R u1 Z401 1),Z4961,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5666,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2377 126),(R Z6720 u88 88),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3614⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z5329 u93 93),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5805,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2658,Z6892,Z2658,Z2658⟩,Z3868⟩,⟨⟨Z773,Z5435,Z773,Z773⟩,⟨Z1815,(R Z6132 u28 28),Z1815,Z1815⟩,⟨(R u57 Z3020 57),Z7265,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4374 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4387 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z782,Z5441,Z782,Z782⟩,⟨Z1822,(R Z6162 u116 116),Z1822,Z1822⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7300,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4590,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z5559 u93 93),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u57 Z2086 57),Z6428,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3388⟩,⟨⟨(R u65 Z422 65),(R Z4968 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1339,Z5673,Z1339,Z1339⟩,⟨(R u126 Z2388 126),Z6731,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3620⟩,⟨⟨Z615,(R Z5338 u93 93),Z615,Z615⟩,⟨Z1638,Z5818,Z1638,Z1638⟩,⟨(R Z2663 u116 116),Z6900,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4442,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z825 1),Z5474,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1871,Z6202,Z1871,Z1871⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7421 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z295,Z4631,Z295,Z295⟩,⟨(R (R (R u86 Z1124 86) u88 88) u118 118),Z5590,(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R (R u86 Z1124 86) u88 88) u118 118)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6508 u88 88),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3452⟩,⟨⟨(R u76 Z470 76),Z4989,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1392,Z5710,Z1392,Z1392⟩,⟨(R u47 Z2423 47),Z6764,(R u47 Z2423 47),(R u47 Z2423 47)⟩,Z3708⟩,⟨⟨Z657,Z5363,Z657,Z657⟩,⟨(R u65 Z1695 65),Z5956,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6965,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z4090⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4484,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z892 84),(R Z5511 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u54 Z1934 54),Z6268,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R Z7595 u28 28) u116 116),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4676,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),Z5612,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2241 u111 111),Z6570,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3505⟩,⟨⟨(R Z517 u12 12),Z5021,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5745,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),Z6811,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3763⟩,⟨⟨Z699,Z5391,Z699,Z699⟩,⟨Z1744,Z5996,Z1744,Z1744⟩,⟨(R u57 Z2940 57),Z7062,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4274⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4535,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,(R Z5533 u93 93),Z928,Z928⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6344 u116 116),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3341,(R Z7821 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z342 7),Z4947,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1253 57),Z5636,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z6632,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,Z3570⟩,⟨⟨(R u76 Z580 76),(R Z5052 u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u63 Z1566 63),Z5781,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2616,Z6863,Z2616,Z2616⟩,Z3840⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R Z5421 u93 93),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨Z1770,Z6070,Z1770,Z1770⟩,⟨(R u121 Z2960 121),(R Z7178 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4307⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4399 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z791 76),Z5448,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R Z1840 u40 40) u44 44),Z6174,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u121 Z3048 121),(R Z7322 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4597,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),(R Z5566 u93 93),(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨(R u121 Z2112 121),(R Z6454 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3422⟩,⟨⟨Z436,(R Z4973 u93 93),Z436,Z436⟩,⟨Z1358,Z5678,Z1358,Z1358⟩,⟨(R u126 Z2394 126),Z6741,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3645⟩,⟨⟨Z626,Z5343,Z626,Z626⟩,⟨(R Z1654 u88 88),Z5826,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2669,(R Z6922 u28 28),Z2669,Z2669⟩,Z3939⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4451,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),Z5482,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,(R Z6226 u116 116),Z1888,Z1888⟩,⟨(R u126 Z3200 126),(R Z7444 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4642,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R u86 Z1128 86) u88 88) u118 118),(R Z5594 u117 117),(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,⟨(R u108 Z2166 108),(R Z6532 u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3458⟩,⟨⟨(R u76 Z478 76),Z4995,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1424,Z5718,Z1424,Z1424⟩,⟨(R u104 Z2495 104),(R Z6782 u88 88),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3715⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5367,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z5964,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2836 63),(R Z6994 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4099⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4491,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z899,(R Z5515 u93 93),Z899,Z899⟩,⟨(R u104 Z1961 104),Z6296,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z3319,(R Z7676 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z328 71),Z4703,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),Z5618,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2273 108),Z6580,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3521⟩,⟨⟨(R u76 Z522 76),Z5029,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u126 Z1539 126),Z5755,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u54 Z2566 54),(R Z6831 u88 88),(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3799⟩,⟨⟨Z703,Z5397,Z703,Z703⟩,⟨Z1754,Z6006,Z1754,Z1754⟩,⟨(R u57 Z2947 57),(R Z7097 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4283⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4554,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z943,(R (R Z5538 u93 93) u117 117),Z943,Z943⟩,⟨(R u71 Z2022 71),Z6368,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3355⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4953,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u121 Z1271 121),(R Z5643 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6668 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3589⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z5318,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5792 u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2632,Z6885,Z2632,Z2632⟩,Z3859⟩,⟨⟨(R u71 Z742 71),(R Z5425 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1788,Z6104,Z1788,Z1788⟩,⟨(R u121 Z2964 121),Z7207,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4414 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z797 76),Z5458,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u108 Z1846 108),Z6186,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z3069 u127 127),(R Z7353 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4605 u117 117),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1044 u22 22),(R Z5572 u93 93),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u121 Z2121 121),Z6472,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3428⟩,⟨⟨Z458,Z4980,Z458,Z458⟩,⟨Z1372,Z5687,Z1372,Z1372⟩,⟨(R u47 Z2405 47),Z6749,(R u47 Z2405 47),(R u47 Z2405 47)⟩,Z3656⟩,⟨⟨(R Z646 u93 93),Z5347,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1659,(R Z5839 u117 117),Z1659,Z1659⟩,⟨(R u54 Z2720 54),Z6931,(R u54 Z2720 54),(R u54 Z2720 54)⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4462,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z856 65),(R Z5490 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,Z6244,Z1897,Z1897⟩,⟨(R u126 Z3206 126),(R Z7491 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4651,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),Z5601,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2189,(R Z6540 u28 28),Z2189,Z2189⟩,Z3472⟩,⟨⟨(R u76 Z482 76),(R Z5008 u117 117),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u84 Z1429 84),Z5725,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2507,Z6786,Z2507,Z2507⟩,Z3737⟩,⟨⟨Z681,Z5376,Z681,Z681⟩,⟨Z1724,Z5976,Z1724,Z1724⟩,⟨(R u63 Z2842 63),(R Z7020 u116 116),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4105 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4498 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z904 84),(R Z5522 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1977,(R Z6310 u28 28),Z1977,Z1977⟩,⟨Z3323,(R Z7735 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z332 71),(R Z4938 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5623,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6602,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3546⟩,⟨⟨Z535,Z5034,Z535,Z535⟩,⟨(R u126 Z1545 126),(R Z5764 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u54 Z2579 54),(R Z6839 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3821⟩,⟨⟨(R u7 Z710 7),Z5403,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1758,Z6030,Z1758,Z1758⟩,⟨(R u121 Z2952 121),(R (R Z7126 u88 88) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4289⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4565,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z950 84),(R Z5546 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6400,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,Z3373⟩,⟨⟨(R u1 Z392 1),Z4958,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,(R Z5659 u117 117),Z1288,Z1288⟩,⟨(R Z2345 u111 111),Z6715,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3595⟩,⟨⟨(R u76 Z589 76),Z5325,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5800,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2652,Z6889,Z2652,Z2652⟩,Z3863⟩,⟨⟨Z758,Z5432,Z758,Z758⟩,⟨Z1802,(R Z6126 u88 88),Z1802,Z1802⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7238 u28 28) u88 88),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4428,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,Z5467,Z811,Z811⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z6194 u28 28),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7377,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u86 Z289 86),Z4623,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u86 Z1107 86),(R (R Z5582 u93 93) u117 117),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u121 Z2128 121),(R (R Z6496 u28 28) u88 88),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3445⟩,⟨⟨(R Z462 u12 12),Z4984,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1388,(R Z5694 u117 117),Z1388,Z1388⟩,⟨(R u47 Z2412 47),Z6756,(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3665⟩,⟨⟨(R Z651 u93 93),Z5355,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1674 1),(R Z5853 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u54 Z2729 54),Z6939,(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z4082⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4477,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z885 u20 20) u22 22),Z5497,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z1921 u117 117),Z6260,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7588 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4659 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),Z5608,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u47 Z2206 47),(R Z6548 u28 28),(R u47 Z2206 47),(R u47 Z2206 47)⟩,Z3498⟩,⟨⟨Z491,Z5015,Z491,Z491⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5734 u117 117),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u57 Z2522 57),(R Z6807 u88 88),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3757⟩,⟨⟨Z692,Z5384,Z692,Z692⟩,⟨Z1734,(R Z5986 u88 88),Z1734,Z1734⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7051 u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4115⟩⟩,⟨⟨⟨Z88,Z4523,Z88,Z88⟩,⟨(R u86 Z908 86),(R Z5526 u93 93),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u47 (R u7 Z1995 7) 47),Z6322,(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨Z3328,(R (R Z7752 u28 28) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z336 7),Z4942,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1244 57),Z5630,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z6622 u116 116),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,Z3563⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z5042,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u63 Z1557 63),Z5772,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2611 u118 118),Z6848,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3830⟩,⟨⟨(R u7 Z719 7),(R Z5413 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1762,Z6056,Z1762,Z1762⟩,⟨(R u121 Z2956 121),(R Z7150 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4297 u117 117)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4571,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z998 84),(R Z5552 u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z6412 u28 28),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,Z3382⟩,⟨⟨(R u1 Z402 1),(R Z4962 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5667,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2380 126),Z6723,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3615⟩,⟨⟨(R u76 Z593 76),(R Z5332 u93 93),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5807 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2659,Z6893,Z2659,Z2659⟩,Z3875⟩,⟨⟨Z774,Z5436,Z774,Z774⟩,⟨Z1816,Z6136,Z1816,Z1816⟩,⟨(R u57 Z3021 57),(R Z7270 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4379 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4390 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z783 u12 12),Z5443,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1828,(R Z6164 u116 116),Z1828,Z1828⟩,⟨(R u57 Z3033 57),Z7301,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4591,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),(R Z5560 u93 93),(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨(R u57 Z2089 57),(R Z6442 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3390⟩,⟨⟨(R u65 Z424 65),(R Z4969 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1340,Z5674,Z1340,Z1340⟩,⟨(R u126 Z2390 126),Z6732,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3633⟩,⟨⟨Z618,Z5340,Z618,Z618⟩,⟨Z1639,Z5821,Z1639,Z1639⟩,⟨(R Z2664 u116 116),Z6911,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4443,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z827 1),Z5475,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1879,Z6206,Z1879,Z1879⟩,⟨(R u126 Z3195 126),(R Z7424 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4632,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),Z5591,(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6512 u88 88),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3454⟩,⟨⟨Z472,Z4992,Z472,Z472⟩,⟨Z1393,Z5711,Z1393,Z1393⟩,⟨Z2454,(R Z6769 u28 28),Z2454,Z2454⟩,Z3710⟩,⟨⟨Z663,Z5364,Z663,Z663⟩,⟨(R u65 Z1698 65),Z5958,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6975,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4091⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4486,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z894 84),(R Z5512 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1946 u40 40) u46 46),Z6272,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u126 Z3306 126),(R Z7596 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4687,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R Z5613 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2269 108),Z6572,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3506⟩,⟨⟨(R Z518 u12 12),Z5022,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5748 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2556 u117 117),Z6812,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3776⟩,⟨⟨Z700,Z5392,Z700,Z700⟩,⟨Z1746,Z5998,Z1746,Z1746⟩,⟨(R u57 Z2941 57),Z7070,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4275⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4537 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z938 u20 20),(R Z5534 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6348,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3351,(R Z7832 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z361 71),(R Z4948 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1254 57),Z5638,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 Z2289 108),(R Z6646 u116 116),(R u108 Z2289 108),(R u108 Z2289 108)⟩,Z3572⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z5313 u93 93),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1584,(R Z5784 u117 117),Z1584,Z1584⟩,⟨Z2619,(R Z6867 u116 116),Z2619,Z2619⟩,Z3841⟩,⟨⟨(R u71 Z733 71),(R Z5422 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1771,Z6074,Z1771,Z1771⟩,⟨(R u121 Z2961 121),Z7181,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4315 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4400 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z794,(R Z5450 u117 117),Z794,Z794⟩,⟨(R (R Z1843 u40 40) u44 44),Z6176,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u121 Z3058 121),Z7325,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4599,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),(R Z5567 u93 93),(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨(R u121 Z2115 121),(R Z6456 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3424⟩,⟨⟨Z440,(R (R Z4975 u93 93) u117 117),Z440,Z440⟩,⟨(R Z1363 u28 28),Z5680,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u47 Z2402 47),Z6742,(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3647⟩,⟨⟨Z629,Z5344,Z629,Z629⟩,⟨(R Z1656 u88 88),Z5830,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2674,Z6923,Z2674,Z2674⟩,Z3947⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4453 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R Z5484 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,(R Z6228 u116 116),Z1893,Z1893⟩,⟨(R u126 Z3202 126),(R Z7446 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4643,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1129,Z5598,Z1129,Z1129⟩,⟨(R u108 Z2177 108),(R Z6534 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3469⟩,⟨⟨(R u76 Z479 76),Z4996,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u84 Z1425 84),Z5719,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z6783 u28 28),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,Z3716⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5369 u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1712,Z5968,Z1712,Z1712⟩,⟨Z2838,Z7003,Z2838,Z2838⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4493,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 (R u84 Z901 84) 86),(R (R Z5517 u93 93) u117 117),(R u86 (R u84 Z901 84) 86),(R u86 (R u84 Z901 84) 86)⟩,⟨(R u104 Z1963 104),Z6300,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3320,(R (R Z7690 u28 28) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z329 71),(R Z4715 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),Z5619,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z6594 u116 116),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3524⟩,⟨⟨(R u76 Z525 76),Z5030,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u126 (R u86 Z1541 86) 126),(R Z5757 u117 117),(R u126 (R u86 Z1541 86) 126),(R u126 (R u86 Z1541 86) 126)⟩,⟨(R u54 Z2567 54),(R Z6832 u88 88),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3805⟩,⟨⟨Z704,Z5398,Z704,Z704⟩,⟨Z1755,Z6008,Z1755,Z1755⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7100,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4285⟩⟩,⟨⟨⟨Z141,Z4555,Z141,Z141⟩,⟨(R u84 Z945 84),(R Z5543 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6372,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,Z3357⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4954,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u121 Z1276 121),Z5645,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2330,Z6672,Z2330,Z2330⟩,Z3591⟩,⟨⟨(R u76 Z586 76),Z5319,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5794,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2634,Z6886,Z2634,Z2634⟩,Z3860⟩,⟨⟨(R u71 Z745 71),(R (R Z5427 u93 93) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1790,Z6112,Z1790,Z1790⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7217 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4415 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z801 76),Z5459,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z6188,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z3071,(R Z7355 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z269,Z4614,Z269,Z269⟩,⟨(R Z1046 u22 22),(R (R Z5573 u93 93) u117 117),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u121 Z2123 121),(R Z6488 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3430⟩,⟨⟨Z459,Z4981,Z459,Z459⟩,⟨Z1373,Z5688,Z1373,Z1373⟩,⟨(R u63 (R u47 Z2407 47) 63),Z6751,(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,Z3658⟩,⟨⟨Z647,(R Z5348 u117 117),Z647,Z647⟩,⟨(R u1 Z1663 1),Z5841,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u54 Z2723 54),Z6934,(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z4071⟩⟩,⟨⟨⟨Z35,Z4463,Z35,Z35⟩,⟨Z864,Z5492,Z864,Z864⟩,⟨Z1902,Z6248,Z1902,Z1902⟩,⟨(R u126 Z3209 126),Z7539,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4654,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),Z5602,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u47 Z2200 47),(R Z6542 u28 28),(R u47 Z2200 47),(R u47 Z2200 47)⟩,Z3488⟩,⟨⟨Z484,Z5012,Z484,Z484⟩,⟨(R u76 Z1432 76),Z5726,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u57 Z2509 57),Z6787,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3739⟩,⟨⟨Z683,(R Z5378 u117 117),Z683,Z683⟩,⟨Z1726,Z5978,Z1726,Z1726⟩,⟨(R u63 Z2843 63),Z7021,(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4500 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z905 84),(R Z5523 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1990 7),(R Z6312 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3324,(R (R Z7739 u28 28) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z333 71),Z4939,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1235,Z5625,Z1235,Z1235⟩,⟨(R u108 Z2280 108),Z6604,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3547⟩,⟨⟨Z538,Z5036,Z538,Z538⟩,⟨(R u126 (R u86 Z1546 86) 126),Z5766,(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩,⟨(R Z2584 u58 58),(R Z6840 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3823⟩,⟨⟨(R u7 Z713 7),(R Z5404 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1759,Z6032,Z1759,Z1759⟩,⟨(R u121 Z2953 121),(R Z7128 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4291⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4566,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z952 84),(R (R Z5547 u93 93) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6404,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,Z3375⟩,⟨⟨(R u1 Z396 1),Z4959,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5661,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2346,Z6716,Z2346,Z2346⟩,Z3596⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z5327 u93 93),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1606,Z5802,Z1606,Z1606⟩,⟨Z2655,(R Z6890 u88 88),Z2655,Z2655⟩,Z3864⟩,⟨⟨Z768,Z5433,Z768,Z768⟩,⟨Z1813,(R Z6128 u88 88),Z1813,Z1813⟩,⟨Z3018,(R Z7248 u28 28),Z3018,Z3018⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4431,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),Z5468,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1857 104),(R Z6196 u28 28),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7401 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u86 Z290 86),Z4624,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u86 Z1108 86),Z5587,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2136,(R Z6500 u88 88),Z2136,Z2136⟩,Z3446⟩,⟨⟨(R Z464 u12 12),Z4985,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1389,Z5696,Z1389,Z1389⟩,⟨(R u63 (R u47 Z2413 47) 63),Z6757,(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,Z3666⟩,⟨⟨Z652,Z5356,Z652,Z652⟩,⟨(R u1 Z1675 1),Z5855,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2735,Z6940,Z2735,Z2735⟩,Z4083⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4478,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z5504 u117 117),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z1923 u117 117),Z6262,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7589 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4666,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),Z5609,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u47 Z2207 47),(R (R Z6562 u28 28) u116 116),(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3500⟩,⟨⟨Z493,Z5016,Z493,Z493⟩,⟨(R u84 Z1438 84),Z5738,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2535 121),(R Z6808 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3759⟩,⟨⟨Z693,Z5385,Z693,Z693⟩,⟨Z1735,(R Z5988 u88 88),Z1735,Z1735⟩,⟨(R u120 (R u104 Z2912 104) 120),Z7056,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩,(R Z4259 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4524,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u86 Z909 86),(R Z5527 u93 93),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R u7 Z1996 7),Z6324,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3333,Z7769,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z337 7),Z4944,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1245 57),Z5632,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6624 u116 116),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3564⟩,⟨⟨(R u76 Z577 76),(R Z5043 u117 117),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1558,Z5774,Z1558,Z1558⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6854 u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3833⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R Z5418 u93 93),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨Z1764,(R Z6060 u88 88),Z1764,Z1764⟩,⟨(R u121 Z2957 121),Z7152,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4298 u117 117)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R Z4575 u117 117),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z999 84),(R Z5553 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6416,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,Z3384⟩,⟨⟨(R u65 Z415 65),Z4964,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1336,(R Z5668 u117 117),Z1336,Z1336⟩,⟨(R u126 Z2382 126),Z6724,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3616⟩,⟨⟨Z599,(R Z5333 u93 93),Z599,Z599⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5809,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2660 u116 116),Z6894,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3880⟩,⟨⟨Z778,Z5437,Z778,Z778⟩,⟨Z1817,Z6138,Z1817,Z1817⟩,⟨(R u57 Z3022 57),(R Z7292 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4382 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4391 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z785 76),Z5445,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1834,Z6168,Z1834,Z1834⟩,⟨(R u121 Z3046 121),(R Z7310 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4594,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R Z5562 u93 93) u117 117),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R u57 Z2095 57),Z6448,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3413⟩,⟨⟨(R u65 Z430 65),(R Z4971 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,Z5675,Z1341,Z1341⟩,⟨(R u126 Z2391 126),Z6735,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3642⟩,⟨⟨Z621,Z5341,Z621,Z621⟩,⟨Z1642,Z5823,Z1642,Z1642⟩,⟨Z2665,(R Z6915 u116 116),Z2665,Z2665⟩,Z3931⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4447,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R Z5477 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1883,Z6208,Z1883,Z1883⟩,⟨(R u126 Z3198 126),(R Z7437 u88 88),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4635 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5592,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z6526 u88 88) u116 116),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3455⟩,⟨⟨Z473,Z4993,Z473,Z473⟩,⟨(R u84 Z1422 84),(R Z5713 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),Z6773,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,Z3712⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5365,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),Z5960,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u54 (R Z2795 u22 22) 54) u56 56),Z6976,(R (R u54 (R Z2795 u22 22) 54) u56 56),(R (R u54 (R Z2795 u22 22) 54) u56 56)⟩,Z4092⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4489,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z895 86),(R Z5513 u93 93),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u104 Z1951 104),(R Z6288 u116 116),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3317,Z7605,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z326 71),Z4688,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),Z5615,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2271 108),Z6574,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3517⟩,⟨⟨Z519,Z5023,Z519,Z519⟩,⟨(R (R Z1471 u30 30) u61 61),Z5753,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2560,(R Z6816 u116 116),Z2560,Z2560⟩,Z3787⟩,⟨⟨Z701,(R Z5393 u117 117),Z701,Z701⟩,⟨Z1750,Z6002,Z1750,Z1750⟩,⟨(R u57 Z2945 57),(R Z7072 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4278⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4540 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z940 u20 20),(R Z5535 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2016 71),Z6356,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3352⟩,⟨⟨(R u71 Z362 71),Z4950,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1265 121),(R Z5639 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2295,(R Z6648 u116 116),Z2295,Z2295⟩,Z3575⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z5314,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1585,Z5790,Z1585,Z1585⟩,⟨Z2620,(R Z6872 u116 116),Z2620,Z2620⟩,Z3854⟩,⟨⟨(R u71 Z736 71),(R Z5423 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1773,Z6076,Z1773,Z1773⟩,⟨(R u121 Z2962 121),(R Z7192 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4403 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z795 76),Z5454,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1844 u40 40) u44 44),Z6182,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u121 Z3059 121),(R Z7333 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4600,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1023,(R (R Z5568 u93 93) u117 117),Z1023,Z1023⟩,⟨(R u121 Z2117 121),Z6460,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3425⟩,⟨⟨Z446,(R Z4977 u93 93),Z446,Z446⟩,⟨(R Z1364 u28 28),Z5681,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u47 Z2403 47),(R Z6746 u116 116),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3649⟩,⟨⟨Z632,Z5345,Z632,Z632⟩,⟨(R Z1657 u88 88),(R Z5833 u117 117),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2680,Z6925,Z2680,Z2680⟩,Z4059⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4455 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z853 65),Z5488,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,Z6232,Z1894,Z1894⟩,⟨(R u126 Z3203 126),(R (R Z7451 u28 28) u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z310 7),Z4649,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1132 7),Z5599,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2180,(R Z6536 u28 28),Z2180,Z2180⟩,Z3470⟩,⟨⟨(R u76 Z480 76),(R Z4998 u117 117),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u76 Z1426 76),Z5720,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6784,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,Z3733⟩,⟨⟨Z679,Z5374,Z679,Z679⟩,⟨Z1715,Z5970,Z1715,Z1715⟩,⟨(R u63 Z2839 63),Z7009,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4494,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 (R u84 Z902 84) 86),(R Z5519 u93 93),(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨(R u104 Z1965 104),Z6304,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z3321,(R (R Z7716 u88 88) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z330 71),(R Z4716 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1203 u20 20) u22 22),Z5620,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u108 Z2276 108),(R Z6596 u116 116),(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3525⟩,⟨⟨(R u76 Z526 76),Z5031,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u126 Z1542 126),Z5761,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u54 Z2572 54),(R Z6833 u88 88),(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3806⟩,⟨⟨Z705,(R Z5399 u117 117),Z705,Z705⟩,⟨Z1756,(R Z6022 u116 116),Z1756,Z1756⟩,⟨(R u121 Z2949 121),(R Z7105 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4286⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4559,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z947 84),(R Z5544 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6376,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,Z3359⟩,⟨⟨Z387,Z4955,Z387,Z387⟩,⟨(R u121 Z1277 121),(R Z5648 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2342 u111 111),Z6713,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3593⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z5320,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5796,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2635,Z6887,Z2635,Z2635⟩,Z3861⟩,⟨⟨(R u71 Z748 71),(R Z5429 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1791,Z6120,Z1791,Z1791⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7220,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4422,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z803 76),(R Z5460 u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u104 Z1851 104),(R Z6190 u88 88),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z7360 u28 28) u116 116),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z270 u22 22),Z4615,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1047 u22 22),(R Z5575 u93 93),(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨(R u121 Z2125 121),Z6492,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3441⟩,⟨⟨Z460,Z4982,Z460,Z460⟩,⟨Z1375,(R Z5689 u117 117),Z1375,Z1375⟩,⟨(R u63 (R u47 Z2409 47) 63),Z6752,(R u63 (R u47 Z2409 47) 63),(R u63 (R u47 Z2409 47) 63)⟩,Z3661⟩,⟨⟨(R Z649 u93 93),Z5350,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u1 Z1666 1),Z5845,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u54 Z2725 54),(R Z6935 u88 88),(R u54 Z2725 54),(R u54 Z2725 54)⟩,Z4074⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4470,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z873,Z5494,Z873,Z873⟩,⟨Z1919,(R Z6252 u88 88),Z1919,Z1919⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z7568 u28 28),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4655,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),Z5603,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u47 Z2202 47),(R Z6544 u28 28),(R u47 Z2202 47),(R u47 Z2202 47)⟩,Z3489⟩,⟨⟨Z485,Z5013,Z485,Z485⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5728 u117 117),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u57 Z2518 57),(R Z6791 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3741⟩,⟨⟨Z686,Z5382,Z686,Z686⟩,⟨Z1728,Z5980,Z1728,Z1728⟩,⟨(R Z2848 u56 56),Z7026,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4506,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z906 84),(R Z5524 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u47 (R u7 Z1992 7) 47),Z6316,(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨Z3325,(R Z7741 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z334,Z4940,Z334,Z334⟩,⟨(R u57 Z1239 57),Z5626,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6606,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3548⟩,⟨⟨Z545,Z5037,Z545,Z545⟩,⟨Z1553,Z5768,Z1553,Z1553⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6841 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3824⟩,⟨⟨(R u47 (R u7 Z714 7) 47),Z5406,(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨Z1760,Z6044,Z1760,Z1760⟩,⟨(R u121 Z2954 121),(R (R Z7135 u28 28) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4292⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4567,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z961,(R Z5549 u93 93),Z961,Z961⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z6408 u88 88),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,Z3376⟩,⟨⟨(R u1 Z398 1),Z4960,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5665,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2347 u111 111),Z6718,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3613⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z5328 u93 93),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1614,(R Z5803 u117 117),Z1614,Z1614⟩,⟨Z2657,(R Z6891 u28 28),Z2657,Z2657⟩,Z3866⟩,⟨⟨Z772,Z5434,Z772,Z772⟩,⟨Z1814,(R Z6130 u28 28),Z1814,Z1814⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7255 u28 28) u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4371 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4434,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),(R Z5469 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 Z1859 108),Z6198,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u108 Z3116 108),(R Z7413 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u86 Z292 86),Z4626,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u86 Z1110 86),Z5588,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2145,(R Z6502 u88 88),Z2145,Z2145⟩,Z3447⟩,⟨⟨(R u76 Z467 76),Z4986,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1390,(R Z5698 u117 117),Z1390,Z1390⟩,⟨(R u63 (R u47 Z2418 47) 63),Z6758,(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,Z3672⟩,⟨⟨Z653,Z5357,Z653,Z653⟩,⟨(R u65 Z1689 65),(R Z5858 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2745 u61 61),(R Z6961 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4086⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4479,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z890 u20 20) u22 22),(R Z5509 u93 93),(R (R Z890 u20 20) u22 22),(R (R Z890 u20 20) u22 22)⟩,⟨Z1924,Z6264,Z1924,Z1924⟩,⟨(R u126 Z3303 126),(R Z7590 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4667,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),Z5610,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2213 u44 44),(R (R Z6564 u28 28) u116 116),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3501⟩,⟨⟨(R Z514 u12 12),(R Z5017 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5741,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u121 Z2541 121),Z6809,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3760⟩,⟨⟨Z695,(R Z5386 u117 117),Z695,Z695⟩,⟨Z1741,(R Z5990 u28 28),Z1741,Z1741⟩,⟨(R u120 (R (R (R Z2926 u88 88) u116 116) u118 118) 120),(R Z7058 u28 28),(R u120 (R (R (R Z2926 u88 88) u116 116) u118 118) 120),(R u120 (R (R (R Z2926 u88 88) u116 116) u118 118) 120)⟩,Z4263⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4530,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z910,(R (R Z5528 u93 93) u117 117),Z910,Z910⟩,⟨(R u47 (R u7 Z1997 7) 47),Z6328,(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨Z3337,Z7797,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z339 7),Z4945,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1248 57),Z5633,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6626,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,Z3566⟩,⟨⟨(R u76 Z578 76),Z5045,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u63 Z1560 63),(R Z5775 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2613,Z6856,Z2613,Z2613⟩,Z3835⟩,⟨⟨(R u7 Z722 7),(R Z5419 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,(R Z6062 u28 28),Z1765,Z1765⟩,⟨(R u121 Z2958 121),(R Z7156 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4300 u117 117)⟩⟩,⟨⟨⟨Z194,Z4582,Z194,Z194⟩,⟨(R u84 Z1004 84),(R Z5554 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z2078 104),Z6422,(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z3385⟩,⟨⟨(R u65 Z418 65),(R Z4966 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1337,Z5670,Z1337,Z1337⟩,⟨(R u126 Z2384 126),Z6725,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3618⟩,⟨⟨Z605,(R Z5334 u93 93),Z605,Z605⟩,⟨Z1633,(R Z5812 u117 117),Z1633,Z1633⟩,⟨(R Z2661 u116 116),Z6895,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3881⟩,⟨⟨(R Z779 u12 12),Z5438,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1818,Z6142,Z1818,Z1818⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7295,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4383 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26560 ok26560)
