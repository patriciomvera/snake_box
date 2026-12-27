import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s35755 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3489988619) (lf 90117) (lf 90117)) (node (lf 2886000675) (lf 119852807929896) (lf 2886000675) (lf 2886000675)) (node (lf 128106595147973) (lf 137999716098084) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407411994799) (lf 7305577260705321746440) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 13490069641) (lf 1053942377691824182) (lf 13490069641) (lf 13490069641)) (node (lf 1053937981793255562) (lf 954863182198259764) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 121510330671253) (lf 1103509461450686476) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007261) (lf 6051225687487578062860) (lf 2007261) (lf 2007261))) (node (node (lf 1543675923) (lf 1117012563684425818) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 8412616117599299239990) (lf 12282388643) (lf 12282388643)) (node (lf 14967062686) (lf 999883787524096026) (lf 14967062686) (lf 14967062686)) (node (lf 3408169) (lf 8191102050933888303130) (lf 3408169) (lf 3408169))) (node (node (lf 85232590957989897410068490) (lf 1035913683047989276) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161584323) (lf 8633977051981774651456) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941383) (lf 1130512369530224682) (lf 135805726941383) (lf 135805726941383)) (lf 3440987))) (node (node (node (lf 1138823) (lf 125353654517800) (lf 1138823) (lf 1138823)) (node (lf 55528894308389) (lf 981879282806980652) (lf 55528894308389) (lf 55528894308389)) (node (lf 15772278987) (lf 1130493675550572552) (lf 15772278987) (lf 15772278987)) (node (lf 2056437) (lf 6272613635771236352008) (lf 2056437) (lf 2056437))) (node (node (lf 95118293082253) (lf 126453166161978) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915460059301) (lf 954868679756480564) (lf 103915460059301) (lf 103915460059301)) (node (lf 991319) (lf 1130500273425743892) (lf 991319) (lf 991319)) (node (lf 3211529) (lf 8191120057635816423436) (lf 3211529) (lf 3211529))) (node (node (lf 29139004465171) (lf 981870486713860124) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669479) (lf 8486484158687564480566) (lf 135802102669479) (lf 135802102669479)) (node (lf 15772459235) (lf 134700912476192) (lf 15772459235) (lf 15772459235)) (node (lf 3326257) (lf 828753601907441700) (lf 3326257) (lf 3326257))) (node (node (lf 10478164980977407000588) (lf 1035922479140667432) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125907571876035) (lf 9150566950839874437184) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273269289) (lf 134703463465030) (lf 57731273269289) (lf 57731273269289)) (lf 3359083))) (node (node (node (lf 1409392645) (lf 1035922481624170540) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 981879282807029804) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 137997836746760) (lf 5436465223) (lf 5436465223)) (node (lf 991349) (lf 101164197216264) (lf 991349) (lf 991349))) (node (node (lf 1302673) (lf 1035933476740448320) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 1035944469373550644) (lf 3154468903) (lf 3154468903)) (node (lf 122610245066955) (lf 1103473178237517846) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326223) (lf 828753600833699860) (lf 3326223) (lf 3326223))) (node (node (lf 10256777044238822162438) (lf 819740897981153308) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3959775259) (lf 954873077803057210) (lf 3959775259) (lf 3959775259)) (node (lf 107598678076771388835266596) (lf 1103490771363348516) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309887) (lf 6494019617145101828134) (lf 3309887) (lf 3309887))) (node (node (lf 8117414157133615890572) (lf 981884780365135912) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 98530627489893313900199942) (lf 1026937269984608340) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117020816129425608) (lf 1130534361507938372) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424633))) (node (node (node (lf 1105927) (lf 126453166161972) (lf 1105927) (lf 1105927)) (node (lf 57727649128457) (lf 8043735273822407524396) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436416017) (lf 1130493675819008012) (lf 5436416017) (lf 5436416017)) (node (lf 16712130791) (lf 6051198665889813790732) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473613) (lf 116557561380948) (lf 3288473613) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 981884780365168694) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1810651) (lf 1130534358420930582) (lf 1810651) (lf 1810651)) (node (lf 3375389) (lf 999900282413105174) (lf 3375389) (lf 3375389))) (node (node (lf 12416360585) (lf 1116978477548388380) (lf 12416360585) (lf 12416360585)) (node (lf 4362477601) (lf 136347495612474) (lf 4362477601) (lf 4362477601)) (node (lf 61029808136231) (lf 134702523793446) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342663) (lf 8191246172719034187814) (lf 3342663) (lf 3342663))) (node (node (lf 14966579355) (lf 105558888153128) (lf 14966579355) (lf 14966579355)) (node (lf 40136939708425) (lf 1035953265466703958) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444022773874507946) (lf 1130534361910591562) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3408255)))) (node (node (node (node (lf 155659) (lf 3892641803) (lf 155659) (lf 155659)) (node (lf 15235063971) (lf 1026940568519524392) (lf 15235063971) (lf 15235063971)) (node (lf 127556839325892) (lf 138003608412254) (lf 127556839325892) (lf 127556839325892)) (node (lf 15973810352) (lf 6272568599774962565128) (lf 15973810352) (lf 15973810352))) (node (node (lf 221195) (lf 109955995090951) (lf 221195) (lf 221195)) (node (lf 59926672416811) (lf 1035927976698888244) (lf 59926672416811) (lf 59926672416811)) (node (lf 9003002017000365523092) (lf 1130485979774369812) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974959) (lf 7305604284502109274124) (lf 974959) (lf 974959))) (node (node (lf 5570256915) (lf 1117018061242564708) (lf 5570256915) (lf 5570256915)) (node (lf 1387172460461703188) (lf 954863182332723254) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 778321) (lf 1103472079396962336) (lf 778321) (lf 778321)) (node (lf 3195179) (lf 8191120065332397817882) (lf 3195179) (lf 3195179))) (node (node (lf 8043492070650799079562) (lf 9150611967044938924060) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235342531) (lf 8412670166292385923136) (lf 15235342531) (lf 15235342531)) (node (lf 9076870068535266394310) (lf 1130525563669954602) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490145))) (node (node (node (lf 1204363) (lf 136347495235595) (lf 1204363) (lf 1204363)) (node (lf 125905692565637) (lf 7084369473998944649260) (lf 125905692565637) (lf 125905692565637)) (node (lf 8634058124478159274122) (lf 1130496974085505032) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2056439) (lf 6272631650169745866760) (lf 2056439) (lf 2056439))) (node (node (lf 10537246853) (lf 128652189450298) (lf 10537246853) (lf 10537246853)) (node (lf 103915728511117) (lf 1035933474257109044) (lf 103915728511117) (lf 103915728511117)) (node (lf 8120868937) (lf 1130511268542185492) (lf 8120868937) (lf 8120868937)) (node (lf 3326217) (lf 8191246158425383026700) (lf 3326217) (lf 3326217))) (node (node (lf 10182981059645083369476) (lf 774704901304713244) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1107986675685277862) (lf 8634103147273783115830) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15504007363) (lf 1130531060557086752) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 828755800930730020) (lf 3473717) (lf 3473717))) (node (node (lf 86322065875085) (lf 105557411659816) (lf 86322065875085) (lf 86322065875085)) (node (lf 14295834821) (lf 8412670170690432434248) (lf 14295834821) (lf 14295834821)) (node (lf 66527500509225) (lf 16845832272) (lf 66527500509225) (lf 66527500509225)) (lf 3162479))) (node (node (node (lf 4630683653) (lf 100064886702132) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981061849222) (lf 7379562415175108132908) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989323) (lf 1130531058946473992) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 7453367386077380771848) (lf 2040053) (lf 2040053))) (node (node (lf 1433739) (lf 1116998270033264704) (lf 1433739) (lf 1433739)) (node (lf 7449468967) (lf 128649974693940) (lf 7449468967) (lf 7449468967)) (node (lf 9224371956933029675162) (lf 1130500273559961622) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326229) (lf 6051225692985136201750) (lf 3326229) (lf 3326229))) (node (node (lf 12282159251) (lf 819740899860201500) (lf 12282159251) (lf 12282159251)) (node (lf 12953559197) (lf 1035937872303685690) (lf 12953559197) (lf 12953559197)) (node (lf 128108474179749) (lf 134701180911652) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506497) (lf 8191120071929467584550) (lf 3506497) (lf 3506497))) (node (node (lf 270367) (lf 1116992771199516712) (lf 270367) (lf 270367)) (node (lf 98531217821735768159698950) (lf 8412697198885266473044) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076801099) (lf 1103503967784779846) (lf 61030076801099) (lf 61030076801099)) (lf 3539321))) (node (node (node (lf 581639) (lf 100059450884107) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 1026915279752052780) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 1130496974353940492) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264583272) (lf 828743704692031500) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5435957257) (lf 119855827861590) (lf 5435957257) (lf 5435957257)) (node (lf 11879702701) (lf 1116992771199549494) (lf 11879702701) (lf 11879702701)) (node (lf 1810589) (lf 1130493676758532122) (lf 1810589) (lf 1810589)) (node (lf 3490077) (lf 6125039693076896153626) (lf 3490077) (lf 3490077))) (node (node (lf 101165137297544) (lf 8412580074508629049372) (lf 101165137297544) (lf 101165137297544)) (node (lf 106115288670369) (lf 1117012562409111610) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407277777123) (lf 1130512369261789222) (lf 131407277777123) (lf 131407277777123)) (node (lf 3260747) (lf 1044936280431722544) (lf 3260747) (lf 3260747))) (node (node (lf 4362346525) (lf 954873077803057192) (lf 4362346525) (lf 4362346525)) (node (lf 7047028807) (lf 1117021358502264918) (lf 7047028807) (lf 7047028807)) (node (lf 1957999) (lf 138004279394384) (lf 1957999) (lf 1957999)) (lf 100064618266635)))) (node (node (node (node (lf 548883) (lf 109960223064104) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 1117018059967332392) (lf 12013887651) (lf 12013887651)) (node (lf 127556839309448) (lf 1130484879457419272) (lf 127556839309448) (lf 127556839309448)) (node (lf 974947) (lf 8191029983444245594120) (lf 974947) (lf 974947))) (node (node (lf 1269899) (lf 9060401210) (lf 1269899) (lf 1269899)) (node (lf 59926672416805) (lf 109955995090996) (lf 59926672416805) (lf 59926672416805)) (node (lf 6376054807) (lf 1130491477332590612) (lf 6376054807) (lf 6376054807)) (node (lf 3162371) (lf 8781343810401557757964) (lf 3162371) (lf 3162371))) (node (node (lf 14161191059) (lf 1117021358502264843) (lf 14161191059) (lf 14161191059)) (node (lf 3691405351) (lf 8634031089679745056822) (lf 3691405351) (lf 3691405351)) (node (lf 663585) (lf 1130496975696117792) (lf 663585) (lf 663585)) (node (lf 3391789) (lf 8191264180520473935898) (lf 3391789) (lf 3391789))) (node (node (lf 1286173) (lf 819749693805658152) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 981890277923536960) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 1130514568956166192) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424613))) (node (node (node (lf 1597587) (lf 94561892663307) (lf 1597587) (lf 1597587)) (node (lf 125355399856260) (lf 8412535047308448284716) (lf 125355399856260) (lf 125355399856260)) (node (lf 14832672909) (lf 138001058430984) (lf 14832672909) (lf 14832672909)) (node (lf 2056419) (lf 828753600028393480) (lf 2056419) (lf 2056419))) (node (node (lf 139275) (lf 954868679756480523) (lf 139275) (lf 139275)) (node (lf 846773498580123788) (lf 981894675969933364) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 51133398212635) (lf 137998642053140) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260685) (lf 5682272796012252938260) (lf 3260685) (lf 3260685))) (node (node (lf 14295474325) (lf 9150359765465805717532) (lf 14295474325) (lf 14295474325)) (node (lf 1107986125593821334) (lf 900825483422728250) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1876069) (lf 1103475378200330276) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 828759099465662500) (lf 3408183) (lf 3408183))) (node (node (lf 103914654638221) (lf 119852807651368) (lf 103914654638221) (lf 103914654638221)) (node (lf 117111478853765) (lf 1035937872303800392) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108608659657) (lf 134706147819630) (lf 128108608659657) (lf 128108608659657)) (lf 3342703))) (node (node (node (lf 11074084997) (lf 105562444922932) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 8412580083304722071596) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449862223) (lf 1130484879725854732) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 8560181037701221892104) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695879) (lf 981894679258415176) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 1117012562409111604) (lf 16040468655) (lf 16040468655)) (node (lf 1810525) (lf 1130512368188047382) (lf 1810525) (lf 1810525)) (node (lf 3277079) (lf 6125039690877872898070) (lf 3277079) (lf 3277079))) (node (node (lf 10805764245) (lf 864776894657544220) (lf 10805764245) (lf 10805764245)) (node (lf 4362526767) (lf 981901273039798330) (lf 4362526767) (lf 4362526767)) (node (lf 1099004218327990436) (lf 1103509463061299236) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3195205) (lf 882806693175001126) (lf 3195205) (lf 3195205))) (node (node (lf 6375596059) (lf 5771837480) (lf 6375596059) (lf 6375596059)) (node (lf 927851487757353094) (lf 8634103163766457532500) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13355938164705535475754) (lf 1103512763877933126) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3391869))) (node (node (node (lf 1630343) (lf 954863185889493046) (lf 1630343) (lf 1630343)) (node (lf 90068884532267570048622602) (lf 8634058105779951190060) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14295916739) (lf 1130511268005314572) (lf 14295916739) (lf 14295916739)) (node (lf 1121531563521933496) (lf 666609716033650700) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 9731940489) (lf 126453166162006) (lf 9731940489) (lf 9731940489)) (node (lf 11879686289) (lf 8043645207327418089526) (lf 11879686289) (lf 11879686289)) (node (lf 778327) (lf 134702523695130) (lf 778327) (lf 778327)) (node (lf 3244321) (lf 6272631660065350516762) (lf 3244321) (lf 3244321))) (node (node (lf 50029859676187) (lf 8412616103305648078876) (lf 50029859676187) (lf 50029859676187)) (node (lf 106115221553312) (lf 1053968763756265530) (lf 106115221553312) (lf 106115221553312)) (node (lf 131407277777095) (lf 1130525563401519142) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211601) (lf 108863999836230) (lf 3211601) (lf 3211601))) (node (node (lf 12953329823) (lf 1053952271081603112) (lf 12953329823) (lf 12953329823)) (node (lf 44535120437257) (lf 9150621008329054142554) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927759) (lf 1130534363252768862) (lf 7449927759) (lf 7449927759)) (lf 819740903416971292)))) (node (node (node (node (lf 1138821) (lf 9060401192) (lf 1138821) (lf 1138821)) (node (lf 29139809902627) (lf 864785690750517292) (lf 29139809902627) (lf 29139809902627)) (node (lf 12175256455500754599946) (lf 1130488177992351752) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 811059) (lf 7305604282303086018568) (lf 811059) (lf 811059))) (node (node (lf 24740957921293) (lf 119852807700491) (lf 24740957921293) (lf 24740957921293)) (node (lf 11068532859376786243596) (lf 126450682773556) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 712789) (lf 1130494775867523092) (lf 712789) (lf 712789)) (node (lf 3285391) (lf 6272631652368769122316) (lf 3285391) (lf 3285391))) (node (node (lf 12013756563) (lf 85765799608348) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 1035927976699150390) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7181475939) (lf 1103489671583268896) (lf 7181475939) (lf 7181475939)) (node (lf 3178801) (lf 828753601639006240) (lf 3178801) (lf 3178801))) (node (node (lf 51129237069837) (lf 954857684640038952) (lf 51129237069837) (lf 51129237069837)) (node (lf 11953868501719538221060) (lf 1116998268757917760) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 57731273498697) (lf 1130525564072607792) (lf 57731273498697) (lf 57731273498697)) (lf 3408231))) (node (node (node (lf 872488965) (lf 900814488306286603) (lf 872488965) (lf 872488965)) (node (lf 56628540153895) (lf 864785690750566444) (lf 56628540153895) (lf 56628540153895)) (node (lf 120959836651660) (lf 1130512367248523272) (lf 120959836651660) (lf 120959836651660)) (node (lf 1859763) (lf 7305676339897124077576) (lf 1859763) (lf 1859763))) (node (node (lf 647215) (lf 981890281211904064) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 1117002666804314164) (lf 3288719403) (lf 3288719403)) (node (lf 12765570287955625001034) (lf 1103469879702585366) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3211535) (lf 6125039689778361270292) (lf 3211535) (lf 3211535))) (node (node (lf 1237015) (lf 954848888547082268) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 1026926274868150330) (lf 16711688377) (lf 16711688377)) (node (lf 107598678076773038304280644) (lf 134702523777060) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473723) (lf 1044936279626416164) (lf 3473723) (lf 3473723))) (node (node (lf 8117288054694580748428) (lf 864791188308672552) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15369543813) (lf 8486529204579442917448) (lf 15369543813) (lf 15369543813)) (node (lf 16712016101) (lf 134703328395332) (lf 16712016101) (lf 16712016101)) (lf 3424627))) (node (node (node (lf 13221601413) (lf 119852807651339) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 8412616112101741101100) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972615) (lf 1130488178260787212) (lf 14966972615) (lf 14966972615)) (node (lf 974935) (lf 1044909887320621064) (lf 974935) (lf 974935))) (node (node (lf 7600842271574581133446) (lf 1117002667811340360) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450033) (lf 864791188308705334) (lf 1450033) (lf 1450033)) (node (lf 761941) (lf 1103503964563554326) (lf 761941) (lf 761941)) (node (lf 3195163) (lf 6272640665065582018582) (lf 3195163) (lf 3195163))) (node (node (lf 12416458903) (lf 981870486714007580) (lf 12416458903) (lf 12416458903)) (node (lf 483383) (lf 1117009263874179130) (lf 483383) (lf 483383)) (node (lf 61029942616103) (lf 1130496976098770982) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211591) (lf 999900283486847014) (lf 3211591) (lf 3211591))) (node (node (lf 10805829787) (lf 128649974464552) (lf 10805829787) (lf 10805829787)) (node (lf 1035941177349128326) (lf 9150639019429028773972) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1126030764498763978) (lf 1130525565817438282) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 3506557))) (node (node (node (lf 9740205138888510980100) (lf 1026920779927552054) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 783720904639398026) (lf 9150638997438796218412) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1744981) (lf 134699570298892) (lf 1744981) (lf 1744981)) (node (lf 893021) (lf 5682272791614206427148) (lf 893021) (lf 893021))) (node (node (lf 11879456905) (lf 1035947770123173978) (lf 11879456905) (lf 11879456905)) (node (lf 3959857203) (lf 9150449851752004452406) (lf 3959857203) (lf 3959857203)) (node (lf 6376087631) (lf 1130512368456482842) (lf 6376087631) (lf 6376087631)) (node (lf 3211559) (lf 6272640667264605274138) (lf 3211559) (lf 3211559))) (node (node (lf 50031738707987) (lf 8486457122796149047324) (lf 50031738707987) (lf 50031738707987)) (node (lf 5033730115) (lf 900825484362317888) (lf 5033730115) (lf 5033730115)) (node (lf 128108608413863) (lf 1130500274902138922) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490133) (lf 999907975236288582) (lf 3490133) (lf 3490133))) (node (node (lf 864779649745649808) (lf 1026937269984591912) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 7047094345) (lf 9150639028225121796196) (lf 7047094345) (lf 7047094345)) (node (lf 16040943791) (lf 5682227753418909384712) (lf 16040943791) (lf 16040943791)) (lf 1116978478555529244))))) (node (node (node (node (node (lf 155653) (lf 9328558120) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 125351037157416) (lf 11208532131) (lf 11208532131)) (node (lf 110514274869385) (lf 138000118751274) (lf 110514274869385) (lf 110514274869385)) (node (lf 1076488969238724782) (lf 666607517010395144) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 900799099506311300) (lf 1116992772475125814) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1417261) (lf 100061329932340) (lf 1417261) (lf 1417261)) (node (lf 1098999269653364932) (lf 1103512759985618956) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007229) (lf 6125012663782550487052) (lf 2007229) (lf 2007229))) (node (node (lf 1812111379) (lf 1035953267949748324) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 8486403093894271664182) (lf 12282388627) (lf 12282388627)) (node (lf 122610177917086) (lf 1130525562596212762) (lf 122610177917086) (lf 122610177917086)) (node (lf 3457321) (lf 6494019610548032061466) (lf 3457321) (lf 3457321))) (node (node (lf 120407194837147) (lf 1116978477548617756) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235326147) (lf 9150485886046581620800) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941351) (lf 1130514568553513002) (lf 135805726941351) (lf 135805726941351)) (lf 3490139))) (node (node (node (lf 1204359) (lf 126452897726504) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 1035922479140732972) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698504387) (lf 1103473177297993736) (lf 14698504387) (lf 14698504387)) (node (lf 2007267) (lf 7305631303900850290696) (lf 2007267) (lf 2007267))) (node (node (lf 10537279629) (lf 128649974464519) (lf 10537279629) (lf 10537279629)) (node (lf 95119232770189) (lf 105558888153140) (lf 95119232770189) (lf 95119232770189)) (node (lf 8120885321) (lf 134702523645972) (lf 8120885321) (lf 8120885321)) (node (lf 3227913) (lf 909828289194442764) (lf 3227913) (lf 3227913))) (node (node (lf 29139004465157) (lf 1026906483658653724) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802102669463) (lf 8634058111277509328950) (lf 135802102669463) (lf 135802102669463)) (node (lf 15369789635) (lf 137999447359520) (lf 15369789635) (lf 15369789635)) (node (lf 3375413) (lf 7231871364596804927524) (lf 3375413) (lf 3375413))) (node (node (lf 10478164982626875768844) (lf 1053936877918584872) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 14295802051) (lf 9150620994035402981440) (lf 14295802051) (lf 14295802051)) (node (lf 66527500738633) (lf 134703731900490) (lf 66527500738633) (lf 66527500738633)) (lf 3391851))) (node (node (node (lf 2483134469) (lf 1053936880133685292) (lf 2483134469) (lf 2483134469)) (node (lf 127005875298467) (lf 1026915279751823404) (lf 127005875298467) (lf 127005875298467)) (node (lf 6376005711) (lf 1103503963624030216) (lf 6376005711) (lf 6376005711)) (node (lf 958565) (lf 999900281473581064) (lf 958565) (lf 958565))) (node (node (lf 1433745) (lf 1053947873035026439) (lf 1433745) (lf 1433745)) (node (lf 385067) (lf 1117009263874179124) (lf 385067) (lf 385067)) (node (lf 122610245001371) (lf 1130494776001740822) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178773) (lf 8191120062033862934548) (lf 3178773) (lf 3178773))) (node (node (lf 10256777044239291965446) (lf 7084369465202851627036) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 32439015923739) (lf 109956934729786) (lf 32439015923739) (lf 32439015923739)) (node (lf 107598678076773038304034852) (lf 1130512369127571492) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3350935) (lf 828755801064947750) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 1026920777309929512) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 1035944469373567060) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 1130514570432561222) (lf 1925227) (lf 1925227)) (lf 3449251))) (node (node (node (lf 73735) (lf 136347495333899) (lf 73735) (lf 73735)) (node (lf 10920940892388331929636) (lf 8412670155297269645356) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1513254010252492816) (lf 1103473177566429196) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16712130743) (lf 6124985642184786214924) (lf 16712130743) (lf 16712130743))) (node (node (lf 5435957261) (lf 1117009264881107028) (lf 5435957261) (lf 5435957261)) (node (lf 11215908654132681342992) (lf 1026920777309962294) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14832853149) (lf 1103469879971020826) (lf 14832853149) (lf 14832853149)) (node (lf 3391773) (lf 891795194960723990) (lf 3391773) (lf 3391773))) (node (node (lf 12416458889) (lf 7822284264148849655836) (lf 12416458889) (lf 12416458889)) (node (lf 175926222913568) (lf 1026940568519524410) (lf 175926222913568) (lf 175926222913568)) (node (lf 108203214782563847118798918) (lf 138001058676774) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162443) (lf 8560289140584953397286) (lf 3162443) (lf 3162443))) (node (node (lf 14966579351) (lf 981890277923356712) (lf 14966579351) (lf 14966579351)) (node (lf 5436416071) (lf 1117018059967332438) (lf 5436416071) (lf 5436416071)) (node (lf 7315742821) (lf 134705073340496) (lf 7315742821) (lf 7315742821)) (lf 3441023)))) (node (node (node (node (lf 286731) (lf 9328607272) (lf 286731) (lf 286731)) (node (lf 11476983971) (lf 1053962166686400552) (lf 11476983971) (lf 11476983971)) (node (lf 110514207752328) (lf 1103458883646619656) (lf 110514207752328) (lf 110514207752328)) (node (lf 1949872) (lf 7305586267904576503816) (lf 1949872) (lf 1949872))) (node (node (lf 352267) (lf 109960491499578) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 1053942375476805684) (lf 24741897609229) (lf 24741897609229)) (node (lf 1098999269653250196) (lf 1103466581033435156) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 974943) (lf 7453178237092054122508) (lf 974943) (lf 974943))) (node (node (lf 10134659219) (lf 1053968765970890854) (lf 10134659219) (lf 10134659219)) (node (lf 11363716796102272647188) (lf 8043735279319965663286) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 778273) (lf 1130493677161185312) (lf 778273) (lf 778273)) (node (lf 3244331) (lf 8560054946807259938842) (lf 3244331) (lf 3244331))) (node (node (lf 981871590655615114) (lf 9150620974244193681436) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 14161633475) (lf 8486457142587358347328) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394278) (lf 1130531061228175402) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3514795))) (node (node (node (lf 1335435) (lf 136348770959400) (lf 1335435) (lf 1335435)) (node (lf 94569074278532) (lf 7379517379178834346028) (lf 94569074278532) (lf 94569074278532)) (node (lf 14832722117) (lf 1103478674856214536) (lf 14832722117) (lf 14832722117)) (node (lf 2023651) (lf 828752500516749320) (lf 2023651) (lf 2023651))) (node (node (lf 11610988677) (lf 136347495383051) (lf 11610988677) (lf 11610988677)) (node (lf 103915460010125) (lf 1053947873035026484) (lf 103915460010125) (lf 103915460010125)) (node (lf 991305) (lf 1130512368053829652) (lf 991305) (lf 991305)) (node (lf 3178765) (lf 8781541968785162420236) (lf 3178765) (lf 3178765))) (node (node (lf 10537312403) (lf 7822194192156302082076) (lf 10537312403) (lf 10537312403)) (node (lf 1107986675685277846) (lf 8634112154473037873206) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15504007331) (lf 1130534359092019232) (lf 15504007331) (lf 15504007331)) (node (lf 3506485) (lf 7453250307880231714852) (lf 3506485) (lf 3506485))) (node (node (lf 103914386186381) (lf 109955995041832) (lf 103914386186381) (lf 103914386186381)) (node (lf 15369576645) (lf 9150539933640156676168) (lf 15369576645) (lf 15369576645)) (node (lf 13282128667113555558440) (lf 134705074077790) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3244399))) (node (node (node (lf 4630814725) (lf 3892740107) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981531652230) (lf 7822284272944942678060) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731147) (lf 1130534357481406472) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 882780299124572168) (lf 2007269) (lf 2007269))) (node (node (lf 1695883) (lf 954873081225707592) (lf 1695883) (lf 1695883)) (node (lf 909359) (lf 136347495612468) (lf 909359) (lf 909359)) (node (lf 9224371956933029609626) (lf 134702523662358) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162391) (lf 6125012669280108625942) (lf 3162391) (lf 3162391))) (node (node (lf 12282224791) (lf 8043600157037493141532) (lf 12282224791) (lf 12282224791)) (node (lf 12684992669) (lf 1053952271081603130) (lf 12684992669) (lf 12684992669)) (node (lf 1099005867797004484) (lf 137999715794980) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3522881) (lf 8560054953404329705510) (lf 3522881) (lf 3522881))) (node (node (lf 6375612447) (lf 105557411708968) (lf 6375612447) (lf 6375612447)) (node (lf 127007083520195) (lf 8634058127770183745620) (lf 127007083520195) (lf 127007083520195)) (node (lf 61030076604459) (lf 1130525565549002822) (lf 61030076604459) (lf 61030076604459)) (lf 3187075))) (node (node (node (lf 1122439) (lf 100064886734902) (lf 1122439) (lf 1122439)) (node (lf 58827831877675) (lf 1035922479141011500) (lf 58827831877675) (lf 58827831877675)) (node (lf 5704933395) (lf 1130500272888872972) (lf 5704933395) (lf 5704933395)) (node (lf 136905775456441) (lf 7231790286609372577804) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3288604689) (lf 119856096297046) (lf 3288604689) (lf 3288604689)) (node (lf 12953460911) (lf 7379562420672666271798) (lf 12953460911) (lf 12953460911)) (node (lf 1826911) (lf 1130494776270176282) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 6272613645666841002010) (lf 3522845) (lf 3522845))) (node (node (lf 101165808402568) (lf 8633941003393546321948) (lf 101165808402568) (lf 101165808402568)) (node (lf 106115490054320) (lf 1035953265466703930) (lf 106115490054320) (lf 106115490054320)) (node (lf 128108608643271) (lf 1130514568285077542) (lf 128108608643271) (lf 128108608643271)) (node (lf 3293515) (lf 1071957878195994672) (lf 3293515) (lf 3293515))) (node (node (lf 10625612834976808796176) (lf 109956934729768) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4899528713) (lf 8634103167064992415834) (lf 4899528713) (lf 4899528713)) (node (lf 7449960551) (lf 134706147213392) (lf 7449960551) (lf 7449960551)) (lf 85771235426332)))) (node (node (node (node (lf 548899) (lf 109960491499560) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 1117019159478976552) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 1103464381204840456) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 6051225685288554807304) (lf 974931) (lf 974931))) (node (node (lf 1400971) (lf 5771837451) (lf 1400971) (lf 1400971)) (node (lf 11068262641749675245580) (lf 116553870164020) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7986667591) (lf 1103472078591655956) (lf 7986667591) (lf 7986667591)) (node (lf 3187075) (lf 6125039685380314759180) (lf 3187075) (lf 3187075))) (node (node (lf 10403111059) (lf 1117021359777448042) (lf 10403111059) (lf 10403111059)) (node (lf 3691405335) (lf 9150539923744552026166) (lf 3691405335) (lf 3691405335)) (node (lf 1585318752055590944) (lf 1130500274231050272) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3440941) (lf 6272631663363885400096) (lf 3440941) (lf 3440941))) (node (node (lf 18143888236565) (lf 94561892663336) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042021443) (lf 1026926274868330560) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870067985174806694) (lf 134701986218032) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457381))) (node (node (node (lf 1597603) (lf 94567328596012) (lf 1597603) (lf 1597603)) (node (lf 125355869642884) (lf 8486322023603420708908) (lf 125355869642884) (lf 125355869642884)) (node (lf 14765605060) (lf 1103489669972656136) (lf 14765605060) (lf 14765605060)) (node (lf 2056403) (lf 7305658325498614562824) (lf 2056403) (lf 2056403))) (node (node (lf 647185) (lf 105562176667712) (lf 647185) (lf 647185)) (node (lf 846771849111306380) (lf 1026930672914726964) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 52232909905995) (lf 1130525562193559572) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293453) (lf 6125012668180596998164) (lf 3293453) (lf 3293453))) (node (node (lf 14295408773) (lf 85765799706652) (lf 14295408773) (lf 14295408773)) (node (lf 12953526455) (lf 954868679756480570) (lf 12953526455) (lf 12953526455)) (node (lf 59930162520101) (lf 1130496975964553252) (lf 59930162520101) (lf 59930162520101)) (node (lf 3359035) (lf 792723699739787300) (lf 3359035) (lf 3359035))) (node (node (lf 121506840682637) (lf 126450682724392) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907571875973) (lf 1053952271081717832) (lf 125907571875973) (lf 125907571875973)) (node (lf 16712016103) (lf 138004682702958) (lf 16712016103) (lf 16712016103)) (lf 3482023))) (node (node (node (lf 13221568645) (lf 116553870114827) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241189) (lf 8633941012189639344172) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893198023) (lf 1103464381473275916) (lf 13893198023) (lf 13893198023)) (node (lf 8121147479) (lf 8781541966586139164680) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433759) (lf 1026930675532202056) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 1117018059967332404) (lf 11745452199) (lf 11745452199)) (node (lf 761947) (lf 1130514567211335702) (lf 761947) (lf 761947)) (node (lf 3293463) (lf 8191075027137100775446) (lf 3293463) (lf 3293463))) (node (node (lf 10134659209) (lf 900805692213379100) (lf 10134659209) (lf 10134659209)) (node (lf 532535) (lf 1026937269984591930) (lf 532535) (lf 532535)) (node (lf 1099005867796758692) (lf 1130531060825522212) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3227973) (lf 891813892429758502) (lf 3227973) (lf 3227973))) (node (node (lf 253975) (lf 119852807700520) (lf 253975) (lf 253975)) (node (lf 8486430125394151096454) (lf 9150611997831264501844) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13355929156955920744490) (lf 1130534361642156102) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3416479))) (node (node (node (lf 1122313) (lf 100064618528822) (lf 1122313) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 9150566939844758159404) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916691) (lf 1103490769752735756) (lf 14295916691) (lf 14295916691)) (node (lf 136905574121656) (lf 8191020978444014092300) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 10805715085) (lf 136348502523990) (lf 10805715085) (lf 10805715085)) (node (lf 12953460881) (lf 8412580088802280210486) (lf 12953460881) (lf 12953460881)) (node (lf 6376054815) (lf 138001058578458) (lf 6376054815) (lf 6376054815)) (node (lf 3277089) (lf 6493992588950267789338) (lf 3277089) (lf 3277089))) (node (node (lf 50029725442067) (lf 9150485866255372320796) (lf 50029725442067) (lf 50029725442067)) (node (lf 869298094524989600) (lf 1117019159478976570) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 131407277777063) (lf 1130531060959739942) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244369) (lf 999907981276201030) (lf 3244369) (lf 3244369))) (node (node (lf 10805813393) (lf 1117002666804314152) (lf 10805813393) (lf 10805813393)) (node (lf 7047028805) (lf 9150639022727563657306) (lf 7047028805) (lf 7047028805)) (node (lf 13503516619794991923246) (lf 1130534363923857512) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 85765799510027)))) (node (node (node (node (lf 1204357) (lf 5771689995) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 900814488306352172) (lf 29140078370853) (lf 29140078370853)) (node (lf 12175328513094792527882) (lf 1103469878763061256) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 679987) (lf 7453178234893030866952) (lf 679987) (lf 679987))) (node (node (lf 80999653353768227677749252) (lf 119856096297018) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 128649974464564) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167561) (lf 1103475377126588436) (lf 5839167561) (lf 5839167561)) (node (lf 3318163) (lf 6272640659568023879692) (lf 3318163) (lf 3318163))) (node (node (lf 14161240211) (lf 864776894657396764) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 1053942375477067830) (lf 101717107957927) (lf 101717107957927)) (node (lf 7181492323) (lf 1130511269347491872) (lf 7181492323) (lf 7181492323)) (node (lf 3211569) (lf 7305658338692754096160) (lf 3211569) (lf 3211569))) (node (node (lf 18143888187405) (lf 94563771711528) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953940565910847266820) (lf 8412697187890150195264) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 57731273498665) (lf 1103509463866605616) (lf 57731273498665) (lf 57731273498665)) (lf 3424615))) (node (node (node (lf 1409359877) (lf 954857688331354156) (lf 1409359877) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 900814488306401324) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14765555852) (lf 1103492968507588616) (lf 14765555852) (lf 14765555852)) (node (lf 1728691) (lf 8191120055436793167880) (lf 1728691) (lf 1728691))) (node (node (lf 81605370723245044590002182) (lf 1026926274868150283) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 116554004594740) (lf 3288719399) (lf 3288719399)) (node (lf 12765570287955625000986) (lf 1130491477466808342) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3244303) (lf 6272613642368306118676) (lf 3244303) (lf 3244303))) (node (node (lf 47832446984211) (lf 981870486713958428) (lf 47832446984211) (lf 47832446984211)) (node (lf 136352328261814) (lf 1035933474257109050) (lf 136352328261814) (lf 136352328261814)) (node (lf 107598678076773038304280612) (lf 138001058660388) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522875) (lf 1071957877390688292) (lf 3522875) (lf 3522875))) (node (node (lf 8117414157133615939732) (lf 900819985864507432) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8412670170696942895236) (lf 9150611991234194735176) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241481) (lf 138001863278660) (lf 15638241481) (lf 15638241481)) (lf 3252619))) (node (node (node (lf 11074183301) (lf 119856096297012) (lf 11074183301) (lf 11074183301)) (node (lf 26940786647049) (lf 8486403088396713525292) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714439) (lf 1103469879031496716) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 5534689831825006821388) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187857) (lf 1117002666804314123) (lf 1187857) (lf 1187857)) (node (lf 35737416622121) (lf 900819985864540214) (lf 35737416622121) (lf 35737416622121)) (node (lf 761885) (lf 1130525562327777302) (lf 761885) (lf 761885)) (node (lf 3244315) (lf 828753600967917590) (lf 3244315) (lf 3244315))) (node (node (lf 12416376969) (lf 1026906483658801180) (lf 12416376969) (lf 12416376969)) (node (lf 483375) (lf 119852807929914) (lf 483375) (lf 483375)) (node (lf 57731273252903) (lf 1103478676869480486) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227975) (lf 1044936279760633894) (lf 3227975) (lf 3227975))) (node (node (lf 10805829783) (lf 136347495383080) (lf 10805829783) (lf 10805829783)) (node (lf 1646665) (lf 1026940568519524438) (lf 1646665) (lf 1646665)) (node (lf 1126030764498763946) (lf 1103509465611436106) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 3539325))) (node (node (node (lf 79791760605864921497911300) (lf 1035927976698888203) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633859947400709554314) (lf 100059450884148) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6241820693) (lf 137998105182220) (lf 6241820693) (lf 6241820693)) (node (lf 208914994790492) (lf 7453160222693544607756) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 11879587985) (lf 1053962168901124186) (lf 11879587985) (lf 11879587985)) (node (lf 3557187619) (lf 7822320307239519846454) (lf 3557187619) (lf 3557187619)) (node (lf 6376054863) (lf 1130514567479771162) (lf 6376054863) (lf 6376054863)) (node (lf 3227943) (lf 828753601236353050) (lf 3227943) (lf 3227943))) (node (node (lf 85231410240267290920763402) (lf 8634031075386093895708) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 8043681241621995257920) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 134702523826218) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539285) (lf 1044943972181082182) (lf 3539285) (lf 3539285))) (node (node (lf 1335331) (lf 1035944469373550632) (lf 1335331) (lf 1335331)) (node (lf 5436416009) (lf 9150639029324633423974) (lf 5436416009) (lf 5436416009)) (node (lf 16040911055) (lf 6272523563778688778248) (lf 16040911055) (lf 16040911055)) (lf 1116978477548142603))))) (node (node (node (node (node (lf 286725) (lf 100059182333963) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 126450683002920) (lf 11476967587) (lf 11476967587)) (node (lf 128106595147913) (lf 138000521404464) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927409) (lf 8191020976244990836744) (lf 16040927409) (lf 16040927409))) (node (node (lf 1138699) (lf 105557411708939) (lf 1138699) (lf 1138699)) (node (lf 26941055131685) (lf 981884780365135924) (lf 26941055131685) (lf 26941055131685)) (node (lf 1098999269653364884) (lf 1130534357749841932) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1810621) (lf 6272586616372495335436) (lf 1810621) (lf 1810621))) (node (node (lf 1812127763) (lf 1053967666459263076) (lf 1812127763) (lf 1812127763)) (node (lf 29140480991253) (lf 8633977046484216512566) (lf 29140480991253) (lf 29140480991253)) (node (lf 14966964382) (lf 1130531060154433562) (lf 14966964382) (lf 14966964382)) (node (lf 3522857) (lf 828755800259641370) (lf 3522857) (lf 3522857))) (node (node (lf 120407060603027) (lf 9150566931048665137180) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624729795) (lf 954868679890862144) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 134701583564842) (lf 131407143297191) (lf 131407143297191)) (lf 3539291))) (node (node (node (lf 1335431) (lf 126453166161960) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 1116987273641361452) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15772246211) (lf 1130494775062216712) (lf 15772246211) (lf 15772246211)) (node (lf 2007251) (lf 720650712538939400) (lf 2007251) (lf 2007251))) (node (node (lf 11611021453) (lf 128651921014842) (lf 11611021453) (lf 11611021453)) (node (lf 103915728511141) (lf 981890277923356724) (lf 103915728511141) (lf 103915728511141)) (node (lf 696393) (lf 138001058529300) (lf 696393) (lf 696393)) (node (lf 3260681) (lf 1071957875780075532) (lf 3260681) (lf 3260681))) (node (node (lf 46732801187861) (lf 1053928081825529884) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617327796375) (lf 9150566945342316298294) (lf 100617327796375) (lf 100617327796375)) (node (lf 15369789603) (lf 1103503965234642976) (lf 15369789603) (lf 15369789603)) (node (lf 3391797) (lf 8560036937906308562980) (lf 3391797) (lf 3391797))) (node (node (lf 88521223397525) (lf 1116987273641295912) (lf 88521223397525) (lf 88521223397525)) (node (lf 15369543875) (lf 9150639008433912496192) (lf 15369543875) (lf 15369543875)) (node (lf 66527500738601) (lf 138002266783818) (lf 66527500738601) (lf 66527500738601)) (lf 3441003))) (node (node (node (lf 4630618117) (lf 1116987273641295883) (lf 4630618117) (lf 4630618117)) (node (lf 819750800901554310) (lf 1053936877918699564) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449747535) (lf 1130525561388253192) (lf 7449747535) (lf 7449747535)) (node (lf 958549) (lf 1044936277747367944) (lf 958549) (lf 958549))) (node (node (lf 1695889) (lf 1116998269764829248) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 125351037157428) (lf 7449468971) (lf 7449468971)) (node (lf 120410684874907) (lf 1130496975025029142) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195157) (lf 891794095449096212) (lf 3195157) (lf 3195157))) (node (node (lf 84023517546408279781031942) (lf 7379517370382741323804) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414162721943142426) (lf 981894675969933370) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 128108474425541) (lf 1103492970386636836) (lf 128108474425541) (lf 128108474425541)) (node (lf 3408193) (lf 7453250308979743342630) (lf 3408193) (lf 3408193))) (node (node (lf 2214846491) (lf 1035927976698888232) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821732469624815622) (lf 1053958868151484500) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61030211084363) (lf 134703462613062) (lf 61030211084363) (lf 61030211084363)) (lf 3473785))) (node (node (node (lf 188423) (lf 136348770959412) (lf 188423) (lf 188423)) (node (lf 10920940888539839889416) (lf 8486457131592242069548) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1728595) (lf 1130494775330652172) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 6272559594774731063308) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214731785) (lf 1117009263874179083) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681310224) (lf 1035927976698921014) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1810645) (lf 1130491477735243802) (lf 1810645) (lf 1810645)) (node (lf 3440925) (lf 8191246163922941165590) (lf 3440925) (lf 3440925))) (node (node (lf 87970997764232) (lf 864776896133988380) (lf 87970997764232) (lf 87970997764232)) (node (lf 106115557171377) (lf 1035947767908483130) (lf 106115557171377) (lf 106115557171377)) (node (lf 108203214782563847118798886) (lf 1130511269750145062) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195211) (lf 891813892698193962) (lf 3195211) (lf 3195211))) (node (node (lf 999887088878043286) (lf 1026926274868150312) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 57729796874311) (lf 1053968763756265558) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742765) (lf 138003608223824) (lf 7315742765) (lf 7315742765)) (lf 3473791)))) (node (node (node (node (lf 548875) (lf 105557411561483) (lf 548875) (lf 548875)) (node (lf 12013854883) (lf 1117012562409111592) (lf 12013854883) (lf 12013854883)) (node (lf 1044945627757707400) (lf 1130480481410842632) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15973810352) (lf 7453160220494521352200) (lf 15973810352) (lf 15973810352))) (node (node (lf 614411) (lf 116557292929082) (lf 614411) (lf 614411)) (node (lf 59926403964965) (lf 1116992771199516724) (lf 59926403964965) (lf 59926403964965)) (node (lf 5839151175) (lf 1130488178797658132) (lf 5839151175) (lf 5839151175)) (node (lf 909407) (lf 693631313797922828) (lf 909407) (lf 909407))) (node (node (lf 10403094675) (lf 1117019159478976523) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461588500) (lf 8412670160794827784246) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6376005665) (lf 1130494776672829472) (lf 6376005665) (lf 6376005665)) (node (lf 3260715) (lf 891813891624452122) (lf 3260715) (lf 3260715))) (node (node (lf 981870491076804746) (lf 9150638988642703196188) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15235375299) (lf 8634031095177303195712) (lf 15235375299) (lf 15235375299)) (node (lf 8781695141208057757862) (lf 1130534359763107882) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375461))) (node (node (node (lf 1597579) (lf 94561490010123) (lf 1597579) (lf 1597579)) (node (lf 125355869642914) (lf 7822239236948668891180) (lf 125355869642914) (lf 125355869642914)) (node (lf 13624713357) (lf 1130500272620437512) (lf 13624713357) (lf 13624713357)) (node (lf 2023635) (lf 7305649318299359805448) (lf 2023635) (lf 2023635))) (node (node (lf 11611119757) (lf 136348770959418) (lf 11611119757) (lf 11611119757)) (node (lf 846773498580123812) (lf 954873077803057204) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1794139) (lf 1130514567077117972) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 8191264172823892541452) (lf 3195149) (lf 3195149))) (node (node (lf 14295408787) (lf 8412490002516081475612) (lf 14295408787) (lf 14295408787)) (node (lf 9076626847213796245654) (lf 9150620988537844842550) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15772442819) (lf 1103473179177041956) (lf 15772442819) (lf 15772442819)) (node (lf 3522869) (lf 8560054952304818077732) (lf 3522869) (lf 3522869))) (node (node (lf 121506572230797) (lf 116553870114856) (lf 121506572230797) (lf 121506572230797)) (node (lf 13490495621) (lf 981894675970048072) (lf 13490495621) (lf 13490495621)) (node (lf 15638257893) (lf 138003608961118) (lf 15638257893) (lf 15638257893)) (lf 3285391))) (node (node (node (lf 9463472261) (lf 9328607284) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 864785692227010604) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989319) (lf 666609718516678668) (lf 6375989319) (lf 6375989319)) (node (lf 2007253) (lf 891787498379329544) (lf 2007253) (lf 2007253))) (node (node (lf 1302663) (lf 109960223178824) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 1026940568519524404) (lf 11879702699) (lf 11879702699)) (node (lf 9224362949183415074970) (lf 138001058545686) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211543) (lf 6272586621870053474326) (lf 3211543) (lf 3211543))) (node (node (lf 100615985488019) (lf 8633895967397272535068) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362559543) (lf 1117002666804314170) (lf 4362559543) (lf 4362559543)) (node (lf 1099005867797004452) (lf 1103503965503078436) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3547567) (lf 8781415882289246978086) (lf 3547567) (lf 3547567))) (node (node (lf 2080595991) (lf 109955995090984) (lf 2080595991) (lf 2080595991)) (node (lf 127007486189767) (lf 9150566961834990714964) (lf 127007486189767) (lf 127007486189767)) (node (lf 58830516477995) (lf 1103509465343000646) (lf 58830516477995) (lf 58830516477995)) (lf 3219847))) (node (node (node (lf 1237127) (lf 864791188308672523) (lf 1237127) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 1116987273641639980) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107619411) (lf 134702523580428) (lf 6107619411) (lf 6107619411)) (node (lf 136905708437736) (lf 7305577262904345001996) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 5436088337) (lf 126452897726550) (lf 5436088337) (lf 5436088337)) (node (lf 106114751766673) (lf 7822284278442500816950) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376087639) (lf 1130496975293464602) (lf 6376087639) (lf 6376087639)) (node (lf 3178785) (lf 7305631313796454940698) (lf 3178785) (lf 3178785))) (node (node (lf 101165808386184) (lf 7822320292945868685340) (lf 101165808386184) (lf 101165808386184)) (node (lf 106115490054304) (lf 1053967664244621370) (lf 106115490054304) (lf 106115490054304)) (node (lf 128108608643239) (lf 134701315129382) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342667) (lf 891809488611885104) (lf 3342667) (lf 3342667))) (node (node (lf 10805829789) (lf 1026930672914726952) (lf 10805829789) (lf 10805829789)) (node (lf 57729259986953) (lf 9150612001129799385178) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076833871) (lf 138004682096720) (lf 61030076833871) (lf 61030076833871)) (lf 85765396856843)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116553870016523) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 819749693805723692) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979639883) (lf 1130485978969063432) (lf 58829979639883) (lf 58829979639883)) (node (lf 974899) (lf 6125012661583527231496) (lf 974899) (lf 974899))) (node (node (lf 1663115) (lf 9328836666) (lf 1663115) (lf 1663115)) (node (lf 11068532859376786292772) (lf 5771837492) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5839052823) (lf 1130493676355878932) (lf 5839052823) (lf 5839052823)) (node (lf 3195139) (lf 6272613637970259607564) (lf 3195139) (lf 3195139))) (node (node (lf 12013723795) (lf 774704900767809564) (lf 12013723795) (lf 12013723795)) (node (lf 3691307031) (lf 981884780365398070) (lf 3691307031) (lf 3691307031)) (node (lf 1859683) (lf 134702523744288) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 828752502127362080) (lf 3457325) (lf 3457325))) (node (node (lf 18143888236557) (lf 864785690750451752) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042054213) (lf 1035933474257289280) (lf 55531042054213) (lf 55531042054213)) (node (lf 1908841) (lf 138000521101360) (lf 1908841) (lf 1908841)) (lf 3539301))) (node (node (node (lf 7158066364012550996100) (lf 864785690750451723) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 8633895976193365557292) (lf 1368103) (lf 1368103)) (node (lf 13557596300) (lf 1130511267736879112) (lf 13557596300) (lf 13557596300)) (node (lf 2056371) (lf 747672310303211528) (lf 2056371) (lf 2056371))) (node (node (lf 385035) (lf 105558888153099) (lf 385035) (lf 385035)) (node (lf 846773498580074636) (lf 1035937872303685684) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 52232909840411) (lf 1130534358286712852) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326221) (lf 6272586620770541846548) (lf 3326221) (lf 3326221))) (node (node (lf 117108525670533) (lf 864776894657495068) (lf 117108525670533) (lf 117108525670533)) (node (lf 136902151184567) (lf 105558888153146) (lf 136902151184567) (lf 136902151184567)) (node (lf 57731139018789) (lf 1103478676735262756) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391803) (lf 882806693040783396) (lf 3391803) (lf 3391803))) (node (node (lf 103914386137229) (lf 136347495333928) (lf 103914386137229) (lf 103914386137229)) (node (lf 15369674949) (lf 1117002666804428872) (lf 15369674949) (lf 15369674949)) (node (lf 15638257865) (lf 1103490773510832196) (lf 15638257865) (lf 15638257865)) (lf 3359091))) (node (node (node (lf 10000375941) (lf 9060401204) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 7822320301741961707564) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966972619) (lf 1130485979237498892) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 8191264170624869285896) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695903) (lf 1035937874518523976) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 1117019159478976564) (lf 16040452267) (lf 16040452267)) (node (lf 6241869909) (lf 134700241387542) (lf 6241869909) (lf 6241869909)) (node (lf 3326231) (lf 6272631657866327261206) (lf 3326231) (lf 3326231))) (node (node (lf 12416376981) (lf 954848888547131420) (lf 12416376981) (lf 12416376981)) (node (lf 532527) (lf 1035944469373550650) (lf 532527) (lf 532527)) (node (lf 1892455) (lf 1103512761596231716) (lf 1892455) (lf 1892455)) (node (lf 3342661) (lf 909828290939273254) (lf 3342661) (lf 3342661))) (node (node (lf 6375596055) (lf 125351036928040) (lf 6375596055) (lf 6375596055)) (node (lf 1035937878814244998) (lf 8634112170965712289876) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407411765419) (lf 134703731048522) (lf 131407411765419) (lf 131407411765419)) (lf 3441021))) (node (node (node (lf 40134926016521) (lf 100064886964278) (lf 40134926016521) (lf 40134926016521)) (node (lf 129204227498147) (lf 9150611975841031946284) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698569923) (lf 1130512367516958732) (lf 14698569923) (lf 14698569923)) (node (lf 2056427) (lf 8559955859918876213260) (lf 2056427) (lf 2056427))) (node (node (lf 11879456909) (lf 136348770959446) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 8486367065097252634678) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 778271) (lf 1103489671180615706) (lf 778271) (lf 778271)) (node (lf 3195173) (lf 828752501724708890) (lf 3195173) (lf 3195173))) (node (node (lf 50031738724379) (lf 8043735265026314502172) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 1117021358502264890) (lf 1597507) (lf 1597507)) (node (lf 135805324288199) (lf 1103512761730449446) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342673) (lf 1071978769453793374) (lf 3342673) (lf 3342673))) (node (node (lf 12953329821) (lf 116554004594728) (lf 12953329821) (lf 12953329821)) (node (lf 4899512329) (lf 8634112179761805312100) (lf 4899512329) (lf 4899512329)) (node (lf 16040943847) (lf 5460866824533992112136) (lf 16040943847) (lf 16040943847)) (lf 85770967367708)))) (node (node (node (node (lf 1335429) (lf 119856096297000) (lf 1335429) (lf 1335429)) (node (lf 24741763391493) (lf 954857684640104492) (lf 24741763391493) (lf 24741763391493)) (node (lf 99740291233317385788735498) (lf 1130491476527284232) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13651122103079349665842) (lf 693629114774667272) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 9887580933094851559428) (lf 125351036928011) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103915728511147) (lf 136347495383092) (lf 103915728511147) (lf 103915728511147)) (node (lf 8120885333) (lf 1130496974890811412) (lf 8120885333) (lf 8120885333)) (node (lf 3350935) (lf 828753600296828940) (lf 3350935) (lf 3350935))) (node (node (lf 7748434236364146507923) (lf 900805692213231644) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 1116992771199778870) (lf 101717107957911) (lf 101717107957911)) (node (lf 6913024035) (lf 1130512368859136032) (lf 6913024035) (lf 6913024035)) (node (lf 3244337) (lf 8191246169420499304480) (lf 3244337) (lf 3244337))) (node (node (lf 10478164982626875818004) (lf 981879282806915112) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13490495683) (lf 8486484164185122619456) (lf 13490495683) (lf 13490495683)) (node (lf 66527500755017) (lf 1130531061630828592) (lf 66527500755017) (lf 66527500755017)) (lf 3457383))) (node (node (node (lf 2483101701) (lf 94567328825388) (lf 2483101701) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 954857684640153644) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 1130514566271811592) (lf 1695823) (lf 1695823)) (node (lf 9224480056518695862450) (lf 828759097586614280) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187979) (lf 1026926277485690944) (lf 1187979) (lf 1187979)) (node (lf 401455) (lf 981901273039798324) (lf 401455) (lf 401455)) (node (lf 12765570287955624935450) (lf 1103472078725873686) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3260687) (lf 7305631310497920057364) (lf 3260687) (lf 3260687))) (node (node (lf 10256632915856606773254) (lf 1026906483658752028) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3959840811) (lf 1053947873035026490) (lf 3959840811) (lf 3959840811)) (node (lf 107598382910851810972958756) (lf 1103489671851704356) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3244351) (lf 891802891542118436) (lf 3244351) (lf 3244351))) (node (node (lf 8117414157133615939724) (lf 954863182198259752) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 9150620998433449492552) (lf 1630279) (lf 1630279)) (node (lf 136904835899593) (lf 1130525565414785092) (lf 136904835899593) (lf 136904835899593)) (lf 3375481))) (node (node (node (lf 13221666949) (lf 125351036878859) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128485) (lf 9150485875051465343020) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040845519) (lf 1130491476795719692) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 5682263784414951669772) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140957193) (lf 1117002668079775816) (lf 1140957193) (lf 1140957193)) (node (lf 35737416605737) (lf 954863182198292534) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241820701) (lf 1103509462121775126) (lf 6241820701) (lf 6241820701)) (node (lf 3277083) (lf 8191102048734865047574) (lf 3277083) (lf 3277083))) (node (node (lf 10805747849) (lf 1035913683047759900) (lf 10805747849) (lf 10805747849)) (node (lf 11732417493144888000542) (lf 126450683002938) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 61029808365607) (lf 1130500274633703462) (lf 61029808365607) (lf 61029808365607)) (node (lf 3260743) (lf 1071957877524906022) (lf 3260743) (lf 3260743))) (node (node (lf 14966595743) (lf 900825483422728232) (lf 14966595743) (lf 14966595743)) (node (lf 44535120453701) (lf 1035947767908483158) (lf 44535120453701) (lf 44535120453701)) (node (lf 1126030764498567338) (lf 1130531063375659082) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3359103))) (node (node (node (lf 9740205152083120300038) (lf 1035927979182309430) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1053937981860438154) (lf 864791188308672564) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5704818709) (lf 1103503963892465676) (lf 5704818709) (lf 5704818709)) (node (lf 2056413) (lf 8781325796003048243212) (lf 2056413) (lf 2056413))) (node (node (lf 792721505079361672) (lf 1117012562409111559) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3557187603) (lf 900819986804178998) (lf 3557187603) (lf 3557187603)) (node (lf 14967062734) (lf 134700509823002) (lf 14967062734) (lf 14967062734)) (node (lf 3260711) (lf 7305658335394219212826) (lf 3260711) (lf 3260711))) (node (node (lf 85232590831888008332066826) (lf 9150539909450900865052) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 8412616123096857378880) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526567) (lf 138001058709546) (lf 131407143526567) (lf 131407143526567)) (lf 3359067)) (node (node (lf 2617548835) (lf 1053958868151468072) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874249) (lf 137997837049864) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911023) (lf 7305541231908302716936) (lf 16040911023) (lf 16040911023)) (lf 1116978478823964700))))) (node (node (node (node (node (lf 548869) (lf 100064886702120) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 136347495612456) (lf 12013838499) (lf 12013838499)) (node (lf 128106595131529) (lf 138001863581764) (lf 128106595131529) (lf 128106595131529)) (node (lf 1949928) (lf 5682272789415183171592) (lf 1949928) (lf 1949928))) (node (node (lf 106507) (lf 105562444922938) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 1026920777309929524) (lf 26941055131661) (lf 26941055131661)) (node (lf 1098995421161226388) (lf 1103464382010146836) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 137455329837244) (lf 6493947545257412608012) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 3422773267) (lf 1117018059967332363) (lf 3422773267) (lf 3422773267)) (node (lf 1387172460461703204) (lf 9150485880549023481910) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610177917086) (lf 1130534358689366042) (lf 122610177917086) (lf 122610177917086)) (node (lf 3162411) (lf 765696604417376282) (lf 3162411) (lf 3162411))) (node (node (lf 711654513434574986) (lf 8634103132980131954716) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14161600707) (lf 8043735284817523802176) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 138000118448170) (lf 135805189808295) (lf 135805189808295)) (lf 3318163))) (node (node (node (lf 1597575) (lf 128652189450280) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 819749694074175532) (lf 125905692565667) (lf 125905692565667)) (node (lf 15772377291) (lf 1103475376321282056) (lf 15772377291) (lf 15772377291)) (node (lf 2007219) (lf 8191075019440519381000) (lf 2007219) (lf 2007219))) (node (node (lf 95118293049477) (lf 128649974464523) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 1026926274868150324) (lf 97318390243469) (lf 97318390243469)) (node (lf 991317) (lf 1103489670777962516) (lf 991317) (lf 991317)) (node (lf 3293449) (lf 891789697402585100) (lf 3293449) (lf 3293449))) (node (node (lf 10182981046450943836164) (lf 1116978477548240924) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 828762948696850582) (lf 8486529194683838267446) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15772475619) (lf 1130525562998865952) (lf 15772475619) (lf 15772475619)) (node (lf 3424565) (lf 6494019616045590200356) (lf 3424565) (lf 3424565))) (node (node (lf 88521223397517) (lf 100059182432296) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377182403) (lf 954873077937373256) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731139051561) (lf 16443179088) (lf 57731139051561) (lf 57731139051561)) (lf 3457387))) (node (node (node (lf 2483200005) (lf 1116987274916986924) (lf 2483200005) (lf 2483200005)) (node (lf 1035923583015338118) (lf 1116987273641410604) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 1103509461182251016) (lf 5302214727) (lf 5302214727)) (node (lf 958517) (lf 7305793433487435923464) (lf 958517) (lf 958517))) (node (node (lf 1302667) (lf 1116998268757737483) (lf 1302667) (lf 1302667)) (node (lf 385063) (lf 126450683002932) (lf 385063) (lf 385063)) (node (lf 9224371956933029675210) (lf 1103478675795738646) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227925) (lf 5903651740395191353366) (lf 3227925) (lf 3227925))) (node (node (lf 10671546515) (lf 7822239228152575868956) (lf 10671546515) (lf 10671546515)) (node (lf 12953559213) (lf 1026930672914726970) (lf 12953559213) (lf 12953559213)) (node (lf 128108474425509) (lf 1130514568150859812) (lf 128108474425509) (lf 128108474425509)) (node (lf 3440961) (lf 765703201487142950) (lf 3440961) (lf 3440961))) (node (node (lf 2214846487) (lf 1053942375476805672) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821735768226848774) (lf 1117009263874195540) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 59930564976683) (lf 138001997496390) (lf 59930564976683) (lf 59930564976683)) (lf 3506553))) (node (node (node (lf 319495) (lf 100059450884103) (lf 319495) (lf 319495)) (node (lf 10920940892388331913224) (lf 9150539918246993887276) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 5839167571) (lf 1103475376589717516) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 6493920523659648335884) (lf 2039929) (lf 2039929))) (node (node (lf 3288473609) (lf 1117009265149542484) (lf 3288473609) (lf 3288473609)) (node (lf 106114751783085) (lf 1053942375476838454) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832803997) (lf 1103472078994309146) (lf 14832803997) (lf 14832803997)) (node (lf 3473693) (lf 8560289131788860375062) (lf 3473693) (lf 3473693))) (node (node (lf 101165808402580) (lf 8043645193033766928412) (lf 101165808402580) (lf 101165808402580)) (node (lf 106115557171361) (lf 1053962166686400570) (lf 106115557171361) (lf 106115557171361)) (node (lf 108203214755541699262988326) (lf 1103490771497566246) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3244363) (lf 1071957877793341482) (lf 3244363) (lf 3244363))) (node (node (lf 1318945) (lf 1053947873035026472) (lf 1318945) (lf 1318945)) (node (lf 44535120453641) (lf 1117019159478976598) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693613) (lf 134705744511056) (lf 7315693613) (lf 7315693613)) (lf 9060024331)))) (node (node (node (node (lf 286739) (lf 105562444922920) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 1035953265466703912) (lf 15235080355) (lf 15235080355)) (node (lf 127556839325832) (lf 1103463281693196296) (lf 127556839325832) (lf 127556839325832)) (node (lf 1900720) (lf 675614716265152520) (lf 1900720) (lf 1900720))) (node (node (lf 1155211) (lf 116553870163979) (lf 1155211) (lf 1155211)) (node (lf 26941055082509) (lf 105557411708980) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376054855) (lf 1103469879568367636) (lf 6376054855) (lf 6376054855)) (node (lf 210014640652382) (lf 8191048000041778364428) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12013707411) (lf 1117019160754192486) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 8486457137089800208438) (lf 1499191) (lf 1499191)) (node (lf 761937) (lf 1103475377931894816) (lf 761937) (lf 761937)) (node (lf 3309867) (lf 909828290133966874) (lf 3309867) (lf 3309867))) (node (node (lf 981871590588432522) (lf 94561490010152) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8338874188302428700867) (lf 9150539929242110165056) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076843046387410583718) (lf 1130512369932877872) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391845))) (node (node (node (lf 1335443) (lf 819749699509993516) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 819749695953223724) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14832722061) (lf 134702523547656) (lf 14832722061) (lf 14832722061)) (node (lf 2023603) (lf 6272640657369000624136) (lf 2023603) (lf 2023603))) (node (node (lf 6346382602072256233604) (lf 900825487919087680) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 792728653582860428) (lf 109956934729780) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52233044189259) (lf 134700107169812) (lf 52233044189259) (lf 52233044189259)) (node (lf 3244301) (lf 8781650055176219508748) (lf 3244301) (lf 3244301))) (node (node (lf 117108525670547) (lf 8633850931400998748188) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107986675685179542) (lf 9150639002936354357302) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15772442787) (lf 1130494776941264932) (lf 15772442787) (lf 15772442787)) (node (lf 3359031) (lf 8781415881189735350308) (lf 3359031) (lf 3359031))) (node (node (lf 88521223348365) (lf 5771788328) (lf 88521223348365) (lf 88521223348365)) (node (lf 125908377215173) (lf 1026930672914841672) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835916005) (lf 134705745166440) (lf 136904835916005) (lf 136904835916005)) (lf 3309935))) (node (node (node (lf 10000343173) (lf 105557411659787) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663461) (lf 8043645201829859950636) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731143) (lf 1103463281961631756) (lf 7449731143) (lf 7449731143)) (node (lf 991351) (lf 8191246156226359771144) (lf 991351) (lf 991351))) (node (node (lf 1433735) (lf 109960491614280) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 1035947767908483124) (lf 11879702695) (lf 11879702695)) (node (lf 9224371956382669815962) (lf 1103489670912180246) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227927) (lf 8191048005539336503318) (lf 3227927) (lf 3227927))) (node (node (lf 819742003734659206) (lf 9150404801462079504412) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 532539) (lf 116554004594746) (lf 532539) (lf 532539)) (node (lf 9003056068993060733092) (lf 1130525563267301412) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178821) (lf 828759099599880230) (lf 3178821) (lf 3178821))) (node (node (lf 253979) (lf 116553870164008) (lf 253979) (lf 253979)) (node (lf 127007486173379) (lf 8486529211176512684116) (lf 127007486173379) (lf 127007486173379)) (node (lf 13355938164705535475786) (lf 1130531063107223622) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3375485))) (node (node (node (lf 1368199) (lf 900819990092513334) (lf 1368199) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 8412697176895033917484) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698586323) (lf 1103489670241091596) (lf 14698586323) (lf 14698586323)) (node (lf 136905708437688) (lf 7453151215494289850380) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5436219409) (lf 126450683002891) (lf 5436219409) (lf 5436219409)) (node (lf 12953460909) (lf 864791189785149494) (lf 12953460909) (lf 12953460909)) (node (lf 778331) (lf 1130500273828397082) (lf 778331) (lf 778331)) (node (lf 3211553) (lf 6125057707475405668378) (lf 3211553) (lf 3211553))) (node (node (lf 1269787) (lf 900805693153017884) (lf 1269787) (lf 1269787)) (node (lf 106115489988768) (lf 1117018059967332410) (lf 106115489988768) (lf 106115489988768)) (node (lf 135805726957799) (lf 137999850012710) (lf 135805726957799) (lf 135805726957799)) (node (lf 3178833) (lf 891820490707484740) (lf 3178833) (lf 3178833))) (node (node (lf 106113677910173) (lf 1035937872303685672) (lf 106113677910173) (lf 106113677910173)) (node (lf 5436416069) (lf 8634112174264247173210) (lf 5436416069) (lf 5436416069)) (node (lf 7449960527) (lf 1130531064717836382) (lf 7449960527) (lf 7449960527)) (lf 85771235524636)))) (node (node (node (node (lf 1106053) (lf 116557561364520) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 94561892728876) (lf 1351717) (lf 1351717)) (node (lf 58829979607107) (lf 1103466580228128776) (lf 58829979607107) (lf 58829979607107)) (node (lf 811091) (lf 6272586614173472079880) (lf 811091) (lf 811091))) (node (node (lf 1155085) (lf 119855827861562) (lf 1155085) (lf 1155085)) (node (lf 11068532857727317475340) (lf 119852807700532) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232641372183) (lf 1103473178103300116) (lf 52232641372183) (lf 52232641372183)) (node (lf 3252619) (lf 7305631306099873546252) (lf 3252619) (lf 3252619))) (node (node (lf 14161207443) (lf 85765396955164) (lf 14161207443) (lf 14161207443)) (node (lf 7986405415) (lf 1026920777310191670) (lf 7986405415) (lf 7986405415)) (node (lf 6913040483) (lf 138001058627616) (lf 6913040483) (lf 6913040483)) (node (lf 3522861) (lf 6272640670563140157472) (lf 3522861) (lf 3522861))) (node (node (lf 15944730714125) (lf 900814488306286632) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042021381) (lf 1053947873035206720) (lf 55531042021381) (lf 55531042021381)) (node (lf 66527500755045) (lf 1103503966308384816) (lf 66527500755045) (lf 66527500755045)) (lf 3359079))) (node (node (node (lf 1089541) (lf 900814488306286599) (lf 1089541) (lf 1089541)) (node (lf 56627600613411) (lf 9150404810258172526636) (lf 56627600613411) (lf 56627600613411)) (node (lf 14765605004) (lf 1103490769484300296) (lf 14765605004) (lf 14765605004)) (node (lf 1859795) (lf 6494019600652427411464) (lf 1859795) (lf 1859795))) (node (node (lf 647199) (lf 105562445103168) (lf 647199) (lf 647199)) (node (lf 1433647) (lf 1053952271081603124) (lf 1433647) (lf 1433647)) (node (lf 50033349713947) (lf 1130488178931875862) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162383) (lf 7305604288900155785236) (lf 3162383) (lf 3162383))) (node (node (lf 954848892909928580) (lf 900805692213329948) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16711622839) (lf 981890277923356730) (lf 16711622839) (lf 16711622839)) (node (lf 59930162274341) (lf 1130500274499485732) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440955) (lf 999900283352629284) (lf 3440955) (lf 3440955))) (node (node (lf 6936696433977169445004) (lf 100059450884136) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14295801989) (lf 9150566955237920948296) (lf 14295801989) (lf 14295801989)) (node (lf 136904835915977) (lf 1103492972534120516) (lf 136904835915977) (lf 136904835915977)) (lf 3391859))) (node (node (node (lf 11074117765) (lf 5771788299) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128487) (lf 900814489246040108) (lf 57727649128487) (lf 57727649128487)) (node (lf 16040714443) (lf 1103466580496564236) (lf 16040714443) (lf 16040714443)) (node (lf 974951) (lf 999873890375827464) (lf 974951) (lf 974951))) (node (node (lf 1695919) (lf 1035937872303685643) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 1117021358502264884) (lf 16040452263) (lf 16040452263)) (node (lf 6241869853) (lf 137998776270870) (lf 6241869853) (lf 6241869853)) (node (lf 3162395) (lf 7305649325995941199894) (lf 3162395) (lf 3162395))) (node (node (lf 10805764233) (lf 85767678803996) (lf 10805764233) (lf 10805764233)) (node (lf 532511) (lf 1053958868151468090) (lf 532511) (lf 532511)) (node (lf 61029942616135) (lf 1130534359360454692) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162439) (lf 101166210482214) (lf 3162439) (lf 3162439))) (node (node (lf 778271) (lf 126450682773544) (lf 778271) (lf 778271)) (node (lf 1035941177416278150) (lf 9150621005030519259220) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 129207851638955) (lf 138002265931850) (lf 129207851638955) (lf 129207851638955)) (lf 3473789))) (node (node (node (lf 9740061023700435124228) (lf 981884783653765174) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129204361715875) (lf 9150620983040286703660) (lf 129204361715875) (lf 129204361715875)) (node (lf 14698569875) (lf 1130514566540247052) (lf 14698569875) (lf 14698569875)) (node (lf 2056411) (lf 8781316788803793485836) (lf 2056411) (lf 2056411))) (node (node (lf 10805715081) (lf 1026940571136852058) (lf 10805715081) (lf 10805715081)) (node (lf 3691421747) (lf 8633941017687197483062) (lf 3691421747) (lf 3691421747)) (node (lf 6376087639) (lf 1130511268944838682) (lf 6376087639) (lf 6376087639)) (node (lf 3162407) (lf 8560027925209495666714) (lf 3162407) (lf 3162407))) (node (node (lf 50031738740763) (lf 8412670146501176623132) (lf 50031738740763) (lf 50031738740763)) (node (lf 4765294659) (lf 7822320312737077985344) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288167) (lf 1130534359494672422) (lf 135805324288167) (lf 135805324288167)) (node (lf 3391829) (lf 891820483728162884) (lf 3391829) (lf 3391829))) (node (node (lf 12953329809) (lf 981901273039798312) (lf 12953329809) (lf 12953329809)) (node (lf 57729259970569) (lf 9150621013826612281444) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943823) (lf 5534653800828964536328) (lf 16040943823) (lf 16040943823)) (lf 1053928084040663068)))) (node (node (node (node (lf 1597573) (lf 125351036780555) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 94563771777068) (lf 55528357437477) (lf 55528357437477)) (node (lf 14698537163) (lf 1103472077786349576) (lf 14698537163) (lf 14698537163)) (node (lf 2023669) (lf 8191047997842755108872) (lf 2023669) (lf 2023669))) (node (node (lf 9887652990688889487364) (lf 125353654517818) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390292621) (lf 900825483422728244) (lf 97318390292621) (lf 97318390292621)) (node (lf 712777) (lf 1103478675661520916) (lf 712777) (lf 712777)) (node (lf 3178761) (lf 8191102043237306908684) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 954848888546983964) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 8412697182392592056374) (lf 101717107859607) (lf 101717107859607)) (node (lf 15504023779) (lf 1130514567882424352) (lf 15504023779) (lf 15504023779)) (node (lf 3309873) (lf 6272640672762163413028) (lf 3309873) (lf 3309873))) (node (node (lf 10478164982626875817996) (lf 1026915279751708712) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 117111478853827) (lf 8634058116775067467840) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500754985) (lf 134703329247300) (lf 66527500754985) (lf 66527500754985)) (lf 3228009))) (node (node (node (lf 4630585349) (lf 1026915282369413164) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952419553286) (lf 94563771826220) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465227) (lf 134699301863432) (lf 5436465227) (lf 5436465227)) (node (lf 2007157) (lf 891813890416492552) (lf 2007157) (lf 2007157))) (node (node (lf 1187975) (lf 1035933474257109003) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 1026937269984591924) (lf 7449485359) (lf 7449485359)) (node (lf 12765561280206010400794) (lf 1130493676490096662) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293455) (lf 828752501322055700) (lf 3293455) (lf 3293455))) (node (node (lf 10256777031044682629126) (lf 1116978477548339228) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3959840795) (lf 1116998268757737530) (lf 3959840795) (lf 3959840795)) (node (lf 107598678058756990325784612) (lf 1130511269615927332) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3277119) (lf 8560181053094384680996) (lf 3277119) (lf 3277119))) (node (node (lf 8117414155484147122316) (lf 100061329932328) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 56630687899719) (lf 9150639012831959007304) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712016073) (lf 1103509465208782916) (lf 16712016073) (lf 16712016073)) (lf 3408249))) (node (node (node (lf 13221798021) (lf 125353654517812) (lf 13221798021) (lf 13221798021)) (node (lf 57727112224777) (lf 954857684774584364) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071978770998051014) (lf 1103472078054785036) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986667575) (lf 5903624713299868942348) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214731789) (lf 116557292945492) (lf 2214731789) (lf 2214731789)) (node (lf 91880723694654925561987088) (lf 100061329965110) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14832853205) (lf 1130531059885998102) (lf 14832853205) (lf 14832853205)) (node (lf 3293467) (lf 891813891356016662) (lf 3293467) (lf 3293467))) (node (node (lf 12416458901) (lf 1053928081825677340) (lf 12416458901) (lf 12416458901)) (node (lf 1581121) (lf 128649974693946) (lf 1581121) (lf 1581121)) (node (lf 65428391780391) (lf 101166210785318) (lf 65428391780391) (lf 65428391780391)) (node (lf 3293511) (lf 891803991053746214) (lf 3293511) (lf 3293511))) (node (node (lf 10671579287) (lf 954868679756480552) (lf 10671579287) (lf 10671579287)) (node (lf 4899528773) (lf 1117012562409111638) (lf 4899528773) (lf 4899528773)) (node (lf 1126029114627145898) (lf 1103512764146368586) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 3383707))) (node (node (node (lf 13490004101) (lf 1053942377423388726) (lf 13490004101) (lf 13490004101)) (node (lf 1053936882281627786) (lf 900819985864507444) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 102762974726246480931749908) (lf 1130525561656688652) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056381) (lf 5903651734897633214476) (lf 2056381) (lf 2056381))) (node (node (lf 1204243) (lf 1117012562409111563) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 8043681236124437119030) (lf 3959873587) (lf 3959873587)) (node (lf 122610177917086) (lf 137999044706330) (lf 122610177917086) (lf 122610177917086)) (node (lf 3309863) (lf 7453232287984164061210) (lf 3309863) (lf 3309863))) (node (node (lf 85232590957989897477251082) (lf 981870486714236956) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624713411) (lf 8486403099391829803072) (lf 13624713411) (lf 13624713411)) (node (lf 127008828350631) (lf 1130511270018580522) (lf 127008828350631) (lf 127008828350631)) (lf 3391835)) (node (node (lf 2885984291) (lf 1117009263874179112) (lf 2885984291) (lf 2885984291)) (node (lf 7047028745) (lf 137999045009434) (lf 7047028745) (lf 7047028745)) (node (lf 131407411994831) (lf 8190984947447971807240) (lf 131407411994831) (lf 131407411994831)) (lf 94567328481320))))))
set_option maxRecDepth 524288 in
private def p35755 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x447633a89d9069e279c1ac8333138d446e666823319e51dde3e98776a223191c17c830895ef0d7c33a8af72221445e33a9116a23319d4522834f14a5445e57b8b3ca22b019c33a902504764234676511399d618d43148675196e0cc418a8ae715ef0d6433a834f15ed44461a98ae6a21f40941a982e4a21b0be4183510b812219d413f827d005e034c805510983b204340c7510784d20da482890bd18d60a2c69b510583b24142881c4ef1a0508ce0ef8232a203024433b810d03520632832c0f320c91b1636287cd0d4143fe67685cb19f514062808c18a1fb117428150fb86f60052868c44d0892434287cc4f719b543de078909ca02f03040639016a1eb02bc00f8059085210ca879d0f321ea31440c98c58a1eb066c0ca8c8ca1e73244672819718b943c660e8c450a1a310283bc67520ee180a877c2d90c1543b668f81c719a543ae0e18d11038a071c676823319891a6634c90e6a1d304f408281011919439e03386bd0dfa02ec2f88240a1cb03ac69150418176410438450d78f961c1a85ed0d7217a31a2871c6770cea360c7e68d80a1c308042b08240a1bf1eec37d50dd827a331286dc0e701c2303286cc24f04aa308286bc28f050e34ca86ac7bb0d45434e33b8675187a3f3461c50bb80ce095485d50cd81d64334686507d8b9635aa34bc69720f943466b58fcd1ad1433e03280bb20e20512866c0e702c63092865c677092e141c6b850c981de02ea399c7df0e65431e1bf843aa18b19dc33a8fcd1b8d430e07580e71839430632383071ff619a285fc1c7039a339238dc7090e360b8285ec28518c142ee01d8076a1731c9418350b79ad615846e150b58f9a1ab2859d01f05c142c633b867519d633ec2b08fcd19f13e4e30e867b1f261ed2857cdc7214a3792815c53b0c3a40ac3c650ad80ae02ba855c6f921531f3438450a780ce422a852c459210d428e0e28195214302ec04e909f8d6e1f2c355509d811e0134057509b82a606ea349c0390d3601ec11e869f00261a4c3ab83c2a0d7112c2278dc28d3b1d8405d869d0d811a6e37b86ff0d261a6c34f875f20d5426635d80baa12f02ec35b86bb0d261a5c34f875b20d741ac03d509581760f0c35d90938f761d6a848c6ff0f0e1d7a847c06700d235a2846c1fb0501422e100823ca1130dec24b83c8a10f19dc2835085805e0a02841d0511a2542066c88fcd1b1d08ce0488232a0ff3f346e5507d8d9e04f283dccf91f9a33ea83cc077000604f283bc43d20d91c6e3e6871aa0eb41c405d506fa0de02ea839c7bb0d9d41c636787bb0d7541be34c86bca0db02ec35f82e30e3f1a6c38f506b800e0f0a834c089011633b2833c0ef01ce3102832c08f035e405a831c7cb0d954186032803d01ca417e03b905d8176407680e869ea0b71eb436e4d3f9a7e30841f08d42a0b319d41058280a0af0d7c0f550558dfa1a6634c86d1027940be81786f6a0a7073409e5051834e40f2827c7cb0ded41363e686d8a0970814140504988aa141a823c7cb0ead4116220806903a202ec35d86970eb613b41e050438db241063e686b8a07f07ac05d901d0dd940f633b903b8122062a80cd019032a023c642503981820bd281bc6930d3e01da81ac6d10f5a1bf2819c13d00ee40c6365902f8f961a7a816c7cd0d8940ae3ef87b49f6302547d850298d361bfa3d1c7d30f45406e80d8deca0471bfc05d869b0d7d08ce33b9022845b08b400e8232a04f02448115025840208ea811c113031d408616f901f81761c6480ec7cb0d6d406e33b867501de0b7c38c86930d6e02ec21f8441202540660c88193032a32d4642901780aa02ba80ac6770cea113422490139ba63f346f050119aae403e1018244a01b01c41be83d48f9f1f3c33d500b8cee4026048818ea00f116428350058b2a181a801c64d075213942414feb9fd61cca800c20d041e18f27ffc649067219ba7fec3490c9a1a1a7fdc7bf1ff31f4c3924ff78d261dbc2314ff58cc6192419b866e9fe7198c32483350cdd3f9e3248fe6840f081c01a472f8fbe1cba7f8c4e70d0d3fbe06b85049fdb138c3434feb8fbe1c8a393c309041319ec10487269fd3138434347b98f7218723bec7df0ef93f9e2d9866c9fcb03ec17a4fe38c9216fc33646e58dca3f863e187269fbf0bcc17580d89fbb18143364f998c62188c7cc4fdb86921a1a7ecc2d304f53f5e27283b508653f561cc80150e9e1f2c3484fd389c2109c2194fd18c96152a7e7c4591f553f3604a8453070a10a27e5ce511cb20fa47264fc98dee1f2c38c4fc78182031427f4fc5868e1a1a728c3f907c639427e1c07107a13f0609f8fbf8eba3ef63d686d09f770f4c2bac56b0aea18f27dcc0cb01a200d27dbc67b0f2208263e187d4840f081c104863c9f6b01c422983d09f67025433a8c451f6311542144faf8c0e183c1688fad88ba03627d5c1dd09fd3ea605f80cd03f119ce32486729f4f01ac07c80829f4b01ac7d1c40701053e863ab87cb0edd140661e84b5188913f628080d509f93e7e2748f9d86961a1a7cdc6330c4a3e661a48f9789d21a1a7cac4b90cf61df47c9c7df0f9d3e4616a827c9f1f082c13c4f8d8c8219a429d8f8b8f7e1e3e3e9878e9f1316147c14f8789a612ea7c2c7df0fb911ce238847300693e0e10582d304993e0625084ab16f13dfe25084ab15f93df65cc849f1705) (ReplayFast.packedGroup 6 0x1f1216dc64104c244b469487bf0fa60d84392870483171b2c5b68a9b0626441c11882330c6a18a42ca818b019a034c19885ad048d062e3658313046618d431483310f822db44e383130d96086488383050cfe024433b818b0cfa402c08681c1054603fc891833306aa190489687bf0fa61c9438287c50f661c0c1418233061e018c11a826305b60d8465d8d110116074c1a7813d224a09c2382c675167a443455543058466024433f86350c5219d40ec900b20a2008c1958331046a44dc15882d901f60da416780d9048e42e42ca85b304c61c143a687c9060a44b6320912ca17317ec3034b6d8f821b2c04890b903b2402c828802f16d942e636582330f82024418980730cfe18d43148331226e0acc88081648f8308643658313138e44f41aa87c122460ccc8858d33180208cc31a86290cea0cc488c91451a6e098416e912d167a2aac3df833d0fa642e28a2c0910cfe19f433b82cf05ea030407a818b217b402c08681c08f831b2c1198219227a442c04883130cee18d431481d9031641440fa81f30662446485e87c11a6d44f63658313153608ac883c2330c6a18a41018330a0b30b741b14a9b812219fc33e86770036016c02b818d031e07640e047c1859e0bd210cc3550d960c4c33a87c10432448c19985f18be22a6a3e0c9c704be0d54320912d0f821f0c3a3825b042e1b2c1198091062619d40f381d920b2402c828802f16da442c89e821b06c62aac88383691af144f63658091042e0764828900b005e2db4189823320b219d4522834f0666294a5b6c67f0cea0ad415987dd859a0a022f8c34f15550d5618986cb22460cdc1998675060b2e941a78b748433271c110821b0432097c12d821706261b2c89183330c8e018c11980910cfe18d431486750c9e44b489e87bd0f820be418287df0f862cf45228b6d0fba1d1c1b180e503920d5419891370be20acc8808c9ca27b271c12f86470d9601cc89687bf0fa61c941198309023e059289bc675226d17c631886210a9a19d4453867716ce09bc38487cd0d7216b405d8b7109f217c434751238466416631a862906551cd63e98734991b018c07281c703d604f483986f08e0f1eb438646cba0b23234365815f19e51b2e1899059191a1b2c6728cef0cea33cc1998155196e1c1c1b08b968d97416464686cb02ba4512365c6cb18312d7e3ad83c28d971b2c18986350c52448c365905916be3232889c775217f1d0c35a46cba27a1b2a1e8c37d07a11b2e3658d0520b2323418986350c52451c85f832902aa444a8a4c70f22831e1c35950bf80c60b3c85f913f228201e28a3c0fb228b33fc2888ce4a2831a7c3e587a9059e01bc82c8c8d0cfe0bd43028cff1a0e0b2c22285f30d1a14442aa8d0319ca091c0ee8203041607e40d782b2a17f00e401e8c5919d2229607a82a705e91c1e33b849111491b2e0319059191a0c4c18789c704be09646798ce919d6016c101831f045632dc0af8283054e0a6c85f8ce518b233b483480e500720b0c03c869f0f961b2c383813d001e09ba82cc313061e047c679905902b2058c65b8c1900ca00ec0e990e90d961f2c34f913d00f244fe0748cfea27b0fec67f505999ca072489e8cef0cfe19f408f81bb19e60c4c199913f21e644ec67480f5011e0c3c8a2831f059e32dc82c82f500ca43a4676906905061b4416181ff0f5a45028a2c31319e60ccc4e38ceb222609448a1c15b18314506386826ea27f19d44b5834f12bd44f633f867d023e06ec672831319e60ccc33a913d06c225aa89ecce50cfa047c1898cf30666188433a8633090a07a45558125171944ee04780f5054e42b289cd1210e8d44de10582d3050144d633b84fca267336c898c68d19c1446e1678244a20719a433d87bf0fa61f4243fc7b30e050c4e189835910fe440a80ec0bb1517407403c487f8cea220443f8af7222e19f431086770c6607d40f8894d031612146468a8b024a2c42881c87f15ee445c33f910306d9442600d804d03820632881c67d0c4219d43198339165e12142538b1090ff0c4c33b887f012204340c681a50cfe2bdc88b836d02620ce41ac867516222cbc24e8b1a90ff2bdc88b867f10fe0dac0af836e90ff2bdc88b90f91832047c189887f19e60ce4881487f8cea0d6443f510397fe0c4c4e3867522062a2c59782f906121cb43a687c9225a097c12c8ce9225e33aa881c359062543e633f815d02c20db25afc67f02aa05441b643138626440a452c4fd1a050c4e18982330cee19d45b38b5f09fa43e2189c67511522bdc88b8313114a0ce45ba910922662d5a884c67d0c4218cc24248a58cfe19dc679911b06d90c4e33a88a915ee445c33f867706262dd419c8cf322120db2189c67515ce0c5418988a511522bdc88b89c70cfe19dc320913316ae04c40969131031a1cb46798ceb0e9a05840af87c918320dbc896912f04be33a2899c675093a2d7a898c11f0cea0c2454d512f859e403a881c6770cea440c5b351298cfe19f406980c103b244a417a512d8c9e19a2895c0910cee063c0c5867f0cfa00bc00d810d045644a615381c0a24f1f843bfc7d30efd4496839870aa23b0b642ca85e90c11271e33a89d9138e447288dc1d903ea062a4e3d11b027219d44ec86350c520d644e3912386660caa890c7c30f81447e35f80baa23b0d3c4f3511ba23a446a881c4fd2205)) (q (ReplayFast.packedGroup 6 0x44140b7818b0386035406980630cea022c16180bb0d6e1aec3e587bb0d3e1d6c6b28d6b0b9635dc3018555211235a42b88d7300f20ff46b7517d807200ec6329101193135964e090d12262035406380630cee19d47e684291ad20dd41bf849707820f846b250d18cee19d4868501181aa034c33a901108a31144221844d202a180c2c28dc6a023464401e90110eb61eec35d87570f961a7c89281d90386018c8cd8d1101ca01dc12f917d1b16023482b80bb233b0b2c6c6519ba0221d6c3dd86bb03b2070c031808b0586461405d5191a0221d6c3dd86bb061e07640e18063201e4644685808b0586039405d519986c20b9269fc0d5018e018c03986770cea351c7e684291a860dd41bf84971a7e0f028c8d125201e34ca808d01122fb449418781d90386035406980cd018e018c33b8675048a00bc019818d0852064468f8d8301ca022c16180bb0d6e1f2c376835303d54046892830f226205bc0c581d90386034c0668063011a40442e58d110596403c699906104be092c6c585550af242246c0500f81a603348075011861e44c406980cd00c645f48c891990aaa42248088585201e350a808c30f01a60334808519981aa034c0668675049a180c1018d56a3230234892913103b2070c06a80d30cea4664301808d224a018c2aa90890b0a34748c88d80a33334ac6c69191858641828bec0d3019a018c122824b04061554844917d1ba6355c2bc825f1be545f62c290571a86097c6e7517587c20f0a8b5c555048d44c611981e119b6076465d850d19ad415e06a80d30cea15cc30149c183b2078411981c301aa034c031867520ae270465d8cdb01ca0b1c8b8916b22ea02ec35d87bb0df642341288cbf220e331410082410aaa180c898508d81a6031c33a902504764234662516b8466270416381d91976039482b86350c5208d419880630cfe0dbc664825506c221b48be49c183b201cc4e0916b01ca430c689516b9382415c11986350c5208d4198816f031607640f081c301aa034c031919104aa09446cc8d131a6e45ac3d686d10de646348ca916ea323415c0e182c72065431e06980c70cea409411d908d1a2140ce03190790f0e1bfc11d800f000a40ca4e0d05703c2070c06980c700c619d486382c72322270483c87870dfe409411d9197a11a362283cc0630d4e1b4c83c5191a18e0b1c82b81d90386034c03180e501ba31748809157192234440809055204946062289014938313bc8639057046618d43148235066219dc4e0516189e2050a863d18101a646440ec825104b2461482b82330c6a18a411a833102de062c0f081c301aa018c8b0916b0f5a46548cb90c70d1a22946a7519783c246346f8917f8c0a37ba694d17f1a51465633b9193869e2b82863c25104b205bc0c580d503c24584063867d0cee19d42e5868d218e37628c7cd1f1f9a34728c6c6d10386018c2768142a2c346348b0518183b2094412c918503c246048c791619a9e45846a9519183b2094412c918506be46048c78d3305de442a8c7c1e1231b441c6c48d8b0c0a462e3468d8ca3131eb439f51879a22441c685518581ca460e0748d22a303415c0b7818b03b207840e180d501a6018c8b587ad0da21bcc8b78d271a521a348bfc6051a5545be0e180c700c619dc09e81eb01fe45ba82bc31520ad431e8638428a0af076411980630cfe32ec07282c720ae0dbc894825506c245f41ac8884a2fb08cc0ec8cbb06c2078466d9171038645ee05d91778d6e1f2c38c82e4a0af08cc82b8c550072078466d9171058e076465d80e50386018c069917501761adc3e586ed0d560304063867722ee06340c881eb013645e61af828305e945de11981d919760434644819b0139415e11981e119b645c416381d9197603940e1806301a645d405d86b70f961bb434f9101191200ec03b8251197e415c89d51758116021c6629173a2ae31528b8c6770cea11242268cd31f9a33428b7c191031945b622480baa2530c5466450578322076411981c3197e32ec82b9128a2d70b04100808b0cea1af437e80bb048215542f68603202a37c28b4d0730db5459e57b8b3ca0971e1c3874d378cea34dc6bc809320954596100916506ba0d043468d050c0a341a8b2c6750e7a1d043dd87870df61afc12080bb0aaa114480a916385a2180a8afd15f1a0d441e1029106a2c31a343028d56a2bf0d046c647538f761d4a8aec22d0462456e10282b0a2b31d0c3b05157811e19d414f827ca2ab1e1c36f5153a13e02ea8a8c05705460814115514f8f9a453635c80baa0870d0405d904302f5452e1688606a20b039406e8d0d220a31928a3c103020233ac1198cc2a1d319dc874813d012203fc0c6513d868235e2892c093226d448e07a82f4a20f19d4049829b04fd325616b8608970306440f5496985de0ac24adc969069e256a555c06301ba2aaa5b6c03900763254628913b19412aae04d80791537435435749c7820a04f23e0c34104d91c96269846d09da12ea182c0fb06090d56037912e860b07648058023005e08cc04886350c520cc416782472172036216dc0ad05650866045826c831718d431483130d9608cc19889c70626086436587c116da441c182835500e6448c199818b05b62a6c11886210c62152c11980910cea08d403787030b520594086803507421c165a5834f17011c0e896826310fe) (q (ReplayFast.packedGroup 6 0x4ec65b8089058e077465d80e50c6a18a419881c301aa034c03186770cea1acc11e85550bda180c6648ce10ac233447e68cd3089602ec35b86b90f961f343558709078a33141a085cb04e517b637b813b196e022465d80e50386018c33f82d906de445c8de8ce10bda45ea37bc0d3018e19d40fd820105023312359c0630d62078c09d8cb71986077465d80e5136e0b1c37b87cb0e321acc17291288d67078c35881dd1976039409d8cb70112330c16381c300c61bfc3c386bf01761bec3dd870b0d66035406986770c6218a433a83c5198a08041a082730bde338430186050b1e335c7e6843f19a50f1609d81e3196e02240ee8cbb01ca034c063867504fa455c14183c518a926de04482c70386035406980c70cee19d484686ff0df61e1c3dd86bf0e7a02ec1ae8341198a0a04019842919a610fc66b46b18386034c03186350c5204e43588d2f232a0b1c18a83311a6e34ec4db901b01ba3f240ee90e7218e317437d91570f76344439e905c9f930c5409c8fc9020a0c5416380d501a6031c0318675237e0d0488a823f047615540fd86030502462a88ac1c30dfe1e1c36984f10289406e0e18315058e34dc8194fc9827607946d68d9906d2468c8a08ad8936f1ac46979195062a04e431a8629066234dc69d82c700c60b640738fc92036439c4db8df0a1cf0c5469b8d3b0cfe07741b791ae936f022416390e71b120d044db50e78386035406980c70cee19d4140827d00660a0c21490210896376280dc063058e0c5469b80e71f9234ec044813b0386034c06391bf0d1a19d480d915f050609f27e4c0d501a619d430185551f9208fa69dc2c70276034c06391ab222a1bfc37b87870f961afc35387190d1a341c69d8cef01ce0b9269dc13b0386018c3028cff1a0a03a422183fd0176000403d4d37862a0b1c09d81c301aa018c12a825104b234dc67291ab19e633bc6748369220e44fc436916519d934de1288255062a0b1c0e180d501a6018c33a80891a6e344c8c2918704020d041ae873d0e7e1eec3d686fb21ce09042288d2a9a6f094412a831503ba34dc8d88dad06d2366269bc0d3237e0d0469b8d3b06d213bc8d14d3b9afa441c69d51bf8cee46a68d48ae0a2f70b2403180e722f546f615d80d501a619d43018555047a3f267e482e4a3770a0468851b987a60f6c03d51b78fa646d63db861ca32b0d7c69786b1027204ec31a8629062a0cc48ca91ab235e46c48d9514181120b1c06980c700c619d41a081751b120a0413e915703f60a0c63f823b01ba00e404d91410dfd46ce1a789b6a363022416381c30182034c031825504a209646cc8d4f1bde0bd488388a50c0a0a0c6c48c7f1be23794100834101ba1114820826ca35f022418a82c703860304069806303ba271c36887ad0dfa1c34863825504a2344c8c382f504020d048d6c28304d946ae68181dd19c9465618a9195069e46a627b8ade9a5f1ac409c813b01aa034c06386770c6a18a433a8ceb1a1a07741988d711a5e469425a8d6b1f9a10a46b48033092e0a046ac8341234f0d4c56f51a586a64652697c6b11a1a07746b890d101a604e431a8629066204ec67580890386035406380630cee19d46978d59050209f40198283085235ac25a91a305de357407382bd20d9468e33b91a195e20d6459b4d2f8d6234340ee8d71027633ac33b83411a5e2cdc856c4f7166934be3588d0d058607746b890d103de34bc6ae83691ac534be09d8ceb0112070c06080c700c6039c8368283050e0a1463290ad1a5d467e6b8850d1add46366cc916f8a1a36528b0c283202d451e6d6850d1b5144c60318251007a01da882c2ef06dd41761a0835c9acb035406986750b66180a646d0d50e39270682e807c8d6304ec0f38139226a07921e2c039078911462aa8602878b065404d43519b1a441c6ab413b8386035406980c70cee18d43148675046607840ec89c1226204ec1a88331220a35c4686917d1aca35648858281050600bc019818d085206446b5808d078a0d848ca8d5d231a455c3d68c650d62026a1e2d17d220a07ac64686f3228e1eb464c86b12202026c632435183b203540698675224a0d448b08451078945860459160878b0d440ec83c5224a4586688900f8a1a361a1e2c3510386018c1e2900f20230b0c05d500f827644c40e180630d761eec3679160878b07648c24351a24a04ec89881d903c2070c06080d3018e018c33b8d271b12039404582c306a202ec35b86bb0f961eec35586ed0d9e45bc09e835f06c203fc00181011b32063465982f503224404141809b18fd0d460f086770cea466c6ec8fcd1b9611046f2413ba26227040ec81e10386035406980cd018e018c33b8675061e0d446b88d27224a03946c4808b0586403c6a7803d03fe404483080770d3e1f2c3ab8691233637647e684291b9600cc1ba837f049a00546de855502760f841e2519b81aa034c33a84470896372c6f891918b0a180a808c35103c20c3c4e08d71201e353c8928d8902de062c06a80d3019a031c33b867504be09146f7803320ae10a46f886ef8b9637621a8c9c103b2070c06a80d3018e018c33b86752022441468690d122fa35946ac910b05020a0c0178033040a06342148d2f032235ac04683510f9a1ab404d8c6522ae35741b082bd04b640821a8c6b90dde02ec1a881ea9acb27048be90d12262) (ReplayFast.packedGroup 6 0xf0c2aa919784960bd4187835f06b945e603180bb0d7a1eb439f86bb0f761d6c35c87cd0e120f841bb83c30aaa091c12581fb061e09b48bc835ca32b336c6598c7f020a065c0bd5191878a449409d918f8316462e87f8d06a30f172c20e5183a26a36228bfc2c3233945ae35d87bb0eb60dd4019806307c245ac1e1517b861e09128bbcd37089e11046f64d379a6e1134220917a9a6f035433a80d30c0615541e290570276449483481c3018e018c69b8de907ce45d68ba84629a6f035433a80d30c06155409d83c5224a41a40e180c700c619dc1f6917522ee34dc8bf83c70786125c1ba837b0852334c0ed8d1ea2ff41a40e1875b0f761aec05d82c308c6361a69bc06301aa070c1e29125027641a406986750c0615541f6917f03ba34dc6c4517fa2ee018c06a81c3078a449409d906901a619d4301855507da344469bc2c301761b048ac8d36a2ef018c06a81c3078a449409d906901a619d4301855507da19dc8bb8d370eb61eec35d80bb058613f46c44d3780c619dc1e1837b09fa34da8bdd1351bc945de0f380d503860f14892813b20d2034c33a86030aaa0fb42f680cd09d607942868d870586425c12f8d4b1b520c7c89751758cee19d43b987750f761d0c3ad86c1078602ec1ba837b058645ce2148d82a2e3143467f47579fee1d5a8b7d0d50ee545962e5841aa28319d48c8513f85860d0400880130302105c139512984c20fb484bc063212d34de06a80c700c619dc33a8dd91f9a10a46e5837506fe34da88bc1dd20d71a346c4505d9f9a376280dc497219d17b62f6860aa02b41ac6e984471bc117b62f683c49b831adc05d46f786c20d0451c45eda0ae183a1e2c5ed03b6370480a80d501a619d437b86030aaa17b40ed83c50276031c031901b1a06349c04480e52252445c89f8d9906c246f40fd820120b944fe06a867501a6180c33b86310c5218142c78de51f9a10fc6ec5129a0361bdc1e2825504b245fc6cc5117838602ec35d87bb0df6034c06386750d7e422c8cb505d8502362280dd01501aa034c33a86f70c0615542f681db0276070c06380630cee417480d8ce501ca41ec8738281006607ec21486bf011a33ea873d06919da080435f507b8cee19d4224844d20f5406e82e901501aa034c33a86f70c0615542f681db0386018c33b80892036439c8c186bf089211348c750e781a6031c33a81fb040246ea80dc08920ba405406a80d30cea1bdc30185550386031c03186770c6218a4072901b0b2a163c1de8fcd21ce07ec00282010502438c224905ea1cf1afc22190c78892375a811c6051bd1406e072808920ba405437b81c300c6406c863902301760d848bb50c781aa034c33a8603018e11242268d9d06c246f40fd82010502438a6cecd9d0ae2363a82ec25504b2408e37b85ed03b617a4811905ca11b33bc83fc6051a0941766948d12a0471bdc8b7901b8c0a14346f45015858e17b40ed8dc1878a34ee8cf8d0c8def1bdc697c2cb058e35da37bc6f70bda076c1e2813b0386034c06380630cea34bc6bb8d071a5637c480a808901761adc3e5869f1a76363414082052262355a69dc13b1a0e02240e18063202a02ec35c87cd0e121b6406a80c1018e19dc33a8341040209b4141901902f605fc00884b51bc23f342148dd306fe37041f090451bd934be37b83c5027619dc33a868d1ae2340c6978d89068234ec225844f1f9341fc6ec4d3b9a5e3624100813b1a0602240e180d5018e018c33b867501761ae435d87cd0f761c243ad82730b9637647e684291b960dd41bf85611a6f45d46de4d2f8276340c04481c301aa034c06680c700c619dc33a8281006607ec10284291a9e3764128803d08961afc05d85550ac21adc6e587cb0d3e46e218bc31706223e4a358c6770cea1ac24dbc5cb16cd1bde2f681db23091ac668f83410b9612d45b345ed878a1ac409d81c301a6031c0318675196e330c66d80890dee45c42f68cc5050200cc1028cbf04a226dc67082c91a5e1afc07380dd22e63322697c0d5019a15542b083d919a126de358813b196e0f1466d80c701aa19d406985ed198a0a046618205197e09448b886f70112070c03186030aaa2d7c16386bfa04608f22f6c6b1078a336c8b88cc30dee04ec65b80890386035406980630cea0b042f68ce10c0615544db823d0dfe1e1c35f80bb16bf03a466b49b784aa0964664860519bd17b635883c50d1a336a1e2c6b1027618d4314867503c60cc465b8cc3078a09541288259199232fc66f9107198a0d043028ce10bda08e42f58ae68bdb1ac40f18cc3078a0954664825919be181409d8cb704a232fc8838cc506821bdc04482c703ba32ec07281c300c617b4359cce10cee18c4314867504e62dc438485930f9a3f3435c8cd3089602ea2f6c1e30d62330c1e282551992096466f860519c204ec65b8251197e441c6628089058e077465d80e50386035406380630cee19d42e585ef19a602ec7e684290d76335c66883750f760f9c5af43c58d62078c66186f7027632dc04482c703ba32ec07286350c520cc40e180d501a6018c33b86310cea0f141b08af7234a33242f68ce10c061554302823d0b1e335c37f8fcd0f0e334c35f843f017517b637b813b196e022416380e50386018c2f686ff0f0e1afc05d8415088a113c8628cd28bdb0b1c1a9823a878b1ac40f18cc30dee)))) (q (q (ReplayFast.packedGroup 6 0xdfc21d90c5208a361c16a8280a08b022407483e72089431633a82b7057a036414080f51af12d7e03186751a3e360c6eb80e5012644dc16a85ed85020f9c6b58205058e351c1e2c0bb04a200f40b9c6bb21aa01ea09dc13b02e603a467f817301d20f1406a80d30cee19d42f681dd16be43148bc9133230a46446ec8df1068226da8c8c68d01a603541e2817301d22d7c8998deca30b034c06a83c502e603a45af91330bda07748929160a2f305cc07480d516be43142f681dd078a034c8999179233a17b425a817301d207746f25133a282371a88bcdf1092e33825afcb5f0bda07740b980e920af37b469bc68d1bc932a68ce8de096bf17b40ee81db02e603a41e2912516be361c65486771bca0d0424b8b5a99530f14892817301d2361c1a085ed03b605cc5af83c520ae07741de80e901ba01cc6f28c7b1bd212d424b83ed1bae2d0c216840c8bdb46140b9c3c50276035406986770cea05cc2f68cf91f9a45048c845ed82e604ec1e2912520d2070c06a80d300c634dc2f681db03ba44cc88b80bb0d721f3436c87090eca46ec8a086750cee46ec7e69161237e46c465451bfa36233828ddccd11b0246c60828341030146be1a0817e9a87001c03c4ca999a644fc8c345eda26a0f142f680d301aa05cc89945ed99520f142f68173222e34dc09d912520d2070c03180bb0d721f3438486d920d2070c6a1817f02fa00441a086b90f9a1d948d6c41921c5350e0e180c122c246b433b86750682350c5b38fcd0ddf1a3437751ad9a5640641a0828322d70604007826c8d831b0405d4d3782e604ec1e2912520d2070c06a80d300c619dc33a8d3703ba44cc62a911701761ae43e686d90e121d948b591771f9a45e46ab919d8d1a37628caccdb096a334a8bccdf1096a346a8bbcdd30d1a372a8b5c13b078a449483480d301aa05cc69b91330386018c0ee911701761adc3e5876f20ae45046e78dc707fa118a8b2cce10896334a899c2c3224a36048a0917ea02f10fc6f64d37a26a34da6abd13f22c9350e0c88d1d032606546558c752276405c8d68d429a6f0f140b99117224a315409d90690386018c33b867506820b0c05d8d570d721f3436c8709195205ec00782731a6e372c6f88fcd0ddd34de0b98d36a22f035406986770cea404c8c08dcb23364172809d1411b96110c6e34d5783220f14892817318aa0b0c1a0813b20d2070c03186770cea02ec35c87cd0e1232a469b8dcb1be2349c7e68193032a37646598c7f0b96405c14182709a6f12d43468d1b8cee19d48094ca982e60f1406a80d3228231c66e58d1d0a1a371a62ad0e3096a36220b9d1771a6e17b409d83c5224a41a40e180cd00c645fc05d86b90f9a1b643848ca902e6076c0ee8d3f18e2355c0bd9161001e040c082826d19120a0c68d9065197e0a2c62a4d57878a449409d915f0682445a69fd0691a7e060408291329a7f457c1a0906a98e3064409d83c5224a41a48bb81c300c634dc8bf80bb195205cc0ee81db0d761eec3ad86b90f9a1c2436c85ed02ea45846388d5722f245ac87a828304da34fc0ff8cbea1eb035406080c70cfa19dc33a90f4a2f344ec8b5d1950d1a32126abc097032e46543468cb498e3033406980c103860f1409d912520d217b48bb8d3722fe018c05d8ca902e6076c0ee916122f21aec3dd875b0d721f3438480d5018e19f433b86751a3645ac8dd8d3f0506405c63891b1086d34fe09d83c5224a41a4136827103fe355c6a785cb1a7d45ae01c83eb02760f14892906922ee070c0318d3722fe40728b0d06b1b19346e31a8629225e057c1954ca9a2ee34dc1e2813b01aa034c06680c70cee19d48c8842922d60dfc67b4173995205cc09d83c5224a41a48bb81c300c634dc8bf80bb0d721f3438486d9068205ec008800f04da0a0c1f5919c99530f148928d871a2244d4358c50d1b1105ce09d83c5224a41a48bb81c300c634dc8bf80bb0d721f3438486d90bda030406980cd018e06440b986b121e631841a091790302003c081826d19520a0c02c80ae98c334440c98c9c8d6305cc0c8813b078a449483491770386018c69b917f01761ae43e687090db217b406080c718c20d048d781810d6200440078d1b04da0a0c057919d07ce31ea630c19102760f14892906922ee070c0318d3722fe02ec35b87cb0d3e17b46c38d1107ce0654634913b1a6600f403c4173832204ec1e2912520d245dc0e180631a6e45fc05d86b90f9a1c242f682d902ea46bc3588173000a00f45b68d3318c2458413641738cee13f40b951bb998a315465f9017235b07fc8d651b980c604fa358c1951a22342c0ff828b04d905ce69b917702760f1489290690386018c8bf80bb02ea05cc0c886b90f9a1c2434a80d5019a031c33e86210cee19d431981e50d62064c0ca91b90216346c8dd8483074610a401a843703f6405c00a828306f609b46c151bb821604da8dcccb50d1a32ca68dc3c5224a34dc8bf91770bda04ec83481c30182034c066805d00aa31a48bc8c708d630f148928d3722fe45dc2f6813b20d2070c06a80c101a6033406386770cea34ac6888d2722f21ac468d91b186fe10a28d7c191078a0ef409d80d3019a18c431482032276091c879858900b6467e2d68230a33b04ec1e2912520d245dc0e180631a6e45fc05d86bd0f5a1cfc35d87bb0eb617b406080d3019a) (ReplayFast.packedGroup 6 0x1f343dd869f0db21d6c85f83c516da054403c8007007646fc65a856119312db606880a102de04ec031867f0cfa18d43148c61029e0ca40aa8079037600f45b643c58112073c03180bb0d721f3436c80d7019602840b786751a7e445c1e291070502125c65f81fb23be330a85fc6bb0f761d6c35b87cb0d3e0f9c2208c5580c648123b0c1cf08820224031876118aa02ec163848f1ae131563b081cf07ce0ef4050806300e619dc35b87cb0d3e181403c840f00062d142788c548ec3115c0e780d701960f9c220808900c619d490880bb05860b1c2f68d5906f60c4413e83c118ca0a0c3b090bf2361484603186b90d761f343dd86d90eb6482c1e0520f862210da906d20d0ab635c424b8cc2a41b37bc24b8cde98c3073c06b80cb011219d401780ff02160a040c0817d06823182905c1cf01420224008837b03020d042f65209817641c409f520781761adc35d87cb0f761a7c3ad920580f2001c1e0520386ea0dec6eb92018cee19d48ffc095085147f618a91fb8b962b9a8fcc4591b8d47de03782cf01b1157e6eb8ded0b96157a8f6cc7b0622361a8f4c6310c5219d48f44d578db21c243b28d568abf0ef431886290cea157c6b74dbb85ae47b26d4c0950cee19d422a842906fe0dd409d91e70112018c6b78d951b76080412a803f07c201ec34f87cb0d22005408181051962335c0aa8da8a2830b5c8a051f586c22cf28f3c6310c5219d41688603214a479a8f9d1ef0a0d47c603185550d7e095412c8d9c8523073c0448290a383018c33a86030c0a15548e08de8a3df116422e8dd29a87018c6a14d57839e02246ab51ed8c0647ae2b9860ea3d30b4430191e78c0a163a8f2c45d1bd9478e2208d86814344d405051e18276421a8efc0630ac2094435f5137859602240e7806301761aec3dd875b027619dc6c18d59226e401c6c051378ac205c46c343518d6e1f2c34f8d8d012644dc6bb913106a1477618a9032a3b347646e191db887e371a8ecc4470882375a8ebc2bd058e35728eac67505aa180c2b8860ea3a7018c33a8d691b02363c04982d5050209540fd823ca3a319dc09d90fca38719dc87e4291820a0c5486740a1814213bc14891c322af455c04481cf0cea19dc7e691d11be2372c22782c500c602ec35b87cb0ede118c6f251c3814213bc6f886750cee0a447e68dcb089e02540448d89226e35c416485612386073c8e951c389de362407391c3059a36628e9c095226e35c48e886750cee3f346e591d3212e09546cc51d18cea19dc7e691d11b95474e33a86771f9a372c04a82cd078a47461f38de4852313bc148915781d23792604cd711be218c431486751b96157e2c9855d8ac22dc2188c2cd22ad0a462778dd9014213bc6f8844b0112018c0e782cb01761ae43e686d90e121d9414891251aae3622148c0a109de37c42258089039e018c16580bb0d721f343848d71052236242e58341040209ca148c4ef1ae202846f8844b0112073c03182cb017612c425b91d11b32095404982cb01761aec3dd86fb181219d4859828304fe07ec10286bf0476353c2af855d06220a447c951d181261adc3e586ab09de022433a82cd22ae09f463f82832361473e03191cd81761adc3e5876f23970f9c23151c98d1a37b28e3c37f01ea10ea822d045085147168928d8707ce460404481d100c645fc7fb51c381ce03740748d871b2a455c63d51b18072027a894c33102b20ca27d0c1591b490c5e167860a814319dc33a84ef014202547e684570852372c1ba837f1b7a00fc1f08de50112018c0748441062e0adc16882d71b3235c412a81cf02e50c5e22080e90cea180c2aa84631f4246fa0bbc0e7088e44a2050c4ef1bb212c425b8c0902ee02240318de501d210fc05082b705a20b5c16a8d991ae2362412a8201039e02ec35c86bb0f9a1eec38486fb216609cc81282890b9a0c5a050c4ef1bb2379421f91b1014236240e784ef21f637628e0c2590d7d05c621f806306f605c287dc6750c06155421f80e90112018c16180bb0d721aec3e687bb0db21c243ad86fb227e46fc6e591410ae235c487d8deea37f018c0b8c3e70785028633a84ef1bca03a40bb80890276018c33f8093226e09f41408d710506009410280d91a9e0bc41288d99056a0aec85980a102e224628d8c4ef1bb23794277845b1b960f9c065843f01d2022403181cf078a36248c8c2c31fef02ec7fb86b6878b018c33a9137050235c410282c7078a353a8c2c0e701ba31aa0b9c173017545e610082550d7d45ce2868d1e98ef31dc15886f7850e1bda87dc25921152d7e001807882f319f421b417782ee05e45af8c54a08b009c06c4b5f896a19dc33a834116be00940108027019e0344140917298ab022433a83411b12024c89b82d5218a0a046b88dd903f608141638d4f04a200f46f280630cea03a421f86bf0176155435c86030f9a116c34a90fb1b952d7e25a8177011219d41a08b5f18aa024c89b82d5050207ec1029045218b024c33a82d5050200cc33b84570851411603186751b86375c6b58d4708b603a422182c704a2180c2aa86be96bf0d040bb8b5f089a12d4044813b0cfa19dc33a85ed012a115c214803306ea0dfc21d90c501e6411406c82d51b0d17b603186751b06375c049913705aa03a42f64b5f889a12d4044813b0cfa19dc33a8b5f012a115c214803306ea)) (q (ReplayFast.packedGroup 6 0xd44050808900c635e46c182bd0ec128061a8860b039e28028abc34113a5280622b8a010bdb0d44050808900c6475c2f6876181760dec3b04a0187ce0224031919086a304ec1a882cf140210f469b91572266460487d51579a6e10f422690fb8cee140c6f24a01839e43ec5008351059e44940509137226647249085137a3f244dc8ab868d136d455e6f6913788b6371a87dca0106a20b3c892808900c643ec89b917f017647040448351224a0b3c50090fb239244de03186750c0618146c38555240637a416183ed212943ee5008351224a022403190fb240a45fc05d86b90f9a1d94500920506a244940508089226e455c22a91e5230e375a902c45d1bc943ee5008351224a028403190fb140247228e2d1251b0d43ee04484571bae361c1bd82c301761d863b086b89403073c500835121f647149029211a24a028409d86770a0e26de33b86751b9636246f88fcd068226dc6ec5205a28247846e551c5a1f648445008351059e449403780a1027619dc8a08d810a1a0d0468e889b240943ee5008351224a022403191c521f645fc05d91c18d721f343b28351224a04ec33b850722af02840448df11b12455c8c38dd8a1f70f9c1de8351059e449430291e1014201cc33b86751b1243ec1a091c11bb147168e2921194020d44167912500de02840b7813b0cee2db407d80d911361a348af4b6d89d61a345b6520b868231d28efc08f012a10da8e2c351059e280433a86030aaa1814892806f0142022409d80630cee471407d80d9012a226c69f835b017547161f383bd0142022403180730cee19d428690c71a2202ec1a08d3f2383226c5a28429073a10328c3c37b230d46be33b91dea0bb125c09f4c758a1a3442500c1cf06a24494500917f0112018c05d905d014219dc33a8c750d1a460c1a08b670b9617ac5b286070af2372c22a8dc2a307362422c8d80a0bb073c82e517786f6106282ec351224a28048bf808900c602ec35e87ad0e7e1aec3dd875b0d721f3438486d920ba0314167806f014244dc1a081810022003c8df826d0aaa0a0c8cb5137a24a460a82eca010112018c05d86b90f9a1b6435b87cb0d3e0f9c0509213238a0d42500c351224a0284044806308ae116c0e78a011b02370c161902381761ae43e686d90e121d9490d4a018112018c81180bb05860d448928a011af9408e500845d1b5a115c1f384f12421280622b845d018a0d44167912500de02840448063204602ec2fd86050496091c18f820320ba0b0c33b8d8b198a34cc24b825f1401431e1618d10a047408c1a883e7059e449403780a1011204ec03186b90d7634fc3e687bb0aaa1b64367824b061e0c7c863836903f206444e391af1989431e6938cbb092e4842811c351224a022403190230176143482ec2c31b11408e1a882cf00de018c35d87bb0d9e34fc2aa824b061e0c7c28689c719b534fe35d87bb0eb61ae43e686d9241646fa69bc43d0882421c6324bef858240921e2c50d1a510d461e2813b0cee0d4421e85070cee19d45f791811be2113c225905d22ed2fbe21e86770cea47a47e690c71bc90d461a883c523c2028433b86310c5219d406580d708b2117422a91e523f235bc6eb85930ac22fbc5b285cb069e44dc5ce88f985de09f21a8c1cf078a022481191c11a7e073c04483c52046470469788f9077a34dc0e7808900c602ec35c87cd0eca1c2436c80a106a2486c68d48f9878a028409d86770c6218a42c991771bda158447c8b6506821a348e68d88a38304ec8f482d100e242fc6b78d87058e08048e05023878a408c82b521ba27e1062811c1cf078a0224031845708b6375c6b78dc706f60b1c05d86bb0f761d6c90c83c307da408a90cc55b2045485e3ac92158f9a1d928d6c093059a0362545c34111350f1689a83c51516319633b8675088610fc7e44a8b98ca0f145458d2f235a45da902c0fb01b146b604481cf00c602ec1fd86b90f9a1b6435b87cb0d3e073c050808900c648148d6921386822d7e5af8180a35b01c435c87cd0eca0284044813b239a46b2902c6b70f961a7c6a151cd859a42fa545c0a1027619dc33a91e905a2180c0388fcd0c0a155485f8a8b239a35c46ac834123bf13c45ad51cd839e02840448063058e02ec35c87cd0eca40441fe84191bb940460318ff69933018c05d86b70f961a7c03d80050d7d2a2e0e7808900c6001c64c8d7307fa35645459010a17f19d4049827d1aa70bc406c4a8b80c62a2a64cc013039e022403182c701761afc35c825904a21f346ee8d530db21c2489f91071b15319621e83c50142022403186770cea073c6328d2f01761ae43e6876522ee3f3463a8c99217e461c8ce50bf8cfa106490790e299330f1403180a118ca10f404481cf1a5e02ec8bb86b90f9a1b6469f8c9907b61aec3dd86fb01a20dd4008801303020f542aa8359048131d635c87cd0e121b640e780891a360d4489f8c749a7f35c43468d7699331adc3e5876f087a118a63ac6b90f9a1d9421e80a10112106468d4c65839e10f406b80cb011219d422b845b1b8635a416380bb0d6e1ae43e587cd0d561b6438487650832001c89f8d81062209f463a8283013d0f161de83c523d234bc220808900c6073c8e64c619ab20c446324b6d9be2143469547618f9a1d9420c43c587ce110416c808900c6073c3b08d2f01761adc35c86bb0f96) (q (ReplayFast.packedGroup 6 0x63c0468cd701fe125c5ad835b1b8d408e050845d1afe116c21e80d101963f24168813b00c619dc6d48cf901160b0c119818f0176334407f86bb0f761b3c09e9023062a35a220bc0a108ba35fc22b843d0196041c7e482d1027619dc20b8dbb19f6376404582c30466063c66980ff092e2d6c6e3c359219d105e20b9125014211746bf843d01a2032c7e482d10276018c33b8dc70466063c01780ff048e15540b887b70eba0b0c3d68d89198a1b4482e4dc7882e4494050845d1afe10f47e48ced0586346a20bc0a108ba35fc22b843d01963f24168813b0cee105c6b58dbb19f63764163808b1b8d105e050845d1afe10f406582d1027619dc33a84170466063c017828120fe43ee16182c71ab141fe1bd808d07ce3f2403187b701761aec3dd86050eb648341e04417814211746bf843d1f9233ac16387b70ab641fa083cfc905a2028409d867f0cfa19dc20b8107210b33fc840c091207a063c011810d20fb41f406c41079f92105c050813b0cfe19f433b9081020e450467c8091207a063c8fb810d20f9041e33a8fc9082e19f433b91e91f9a041c1e2c08f086d041e7e4841723d201c484082d1020e0b0c04580a10276018c8f380d91afe319407d80bb0d6e1f2c3b786051f9217a423183fd078a37ba840cfc9082e041c161808b0142018c22083e723c2406e6bf8ff69f93028409d80e501ba03a46918c7b20a233fa20bc0a108ba35fc22d8457087a034406581070586022c09d80630cee02ec35d87bb0d9e105c811901b19fe4814119818f1f92335a811c0a10276018c33b8cf90466063c668802f01fe04f4187911aa037028409d80630cee346c67d8dd90466063c6698fc981fe417220bc10701160b0c050845d1afe10f403180bb0d721f3434a845b08ae032c20b901b1ade3f246eb4417811602840c5813b00c619dc67c8d691b86063c100841701fe043400a803b1955406e050845d1afe115c21e80cb027619dc68d8cfb1bb235ac6e3c233031e334c07f83152035041e16880a1027619fc33e8677020e371c8928d8719da34dc048903d031e043481191f720fb03d407d81c0a04702846768233198a19dc048813b031e043464e803b0316018c22b845d08b636ec6c48da9082e0f9c24b807907824046823869e9b8f041c16880a1027619d46e391e90c0601c41de8571217e438c6c38d591b16023421f82c707fa42946bf90109b8f041c16880a10196115c22e845b1b8e36a46dd8d7f058e3f26046843d0142018c05d86bb0f761d6c68d8cff240a4864119908919ad36a6050813b0cee19d467c8da91b01371e050813b0cee19d46758da91ab136ee050813b0cee19d467d8d831b5342140c74d7f83a6075c66d82331a05346e04691ce9803360c8838d468f6f018c046869d02e1041e06e80e923d9028609d80a1020e039c06e80e90f6e19dc33a8d951bda47b41a0868d16ce37942e58dd708aa43ea44bd04d0eb11ede08380e901ba039c06d80a1027619dc6ca8c7b23da0b441a0808f112e036490280a1235d0d466c884491b31041e08387b682130d8459b410798020424083813b0cee19d41a88dc71f9a375c22490ae86a30d44084843d1a7e041c223844d1bae36a46f24c07a34a468a600cc010f6d301633b86751f913006084835116ca478c871844923a236225b2c43d218a47548ec4b5f9f9a164a084c1090f6d1d8633b850722c1042608381cf0112018c3b08109057a02ec35c87cd0e121b648e2810706a2028404486770682226c0c0817f001e040c0c8826d05060a1c1428cb118f6352c69f805b018a02ba500d07d1aed042608487b786a2182a29ec06301761aec3dd86fb0d6e1f2c38c8255221d04260848761020e028433b853d1add04263b081070cea35bc6c382c701260b54140827d039e07ec14181088ec3041c1a88d94820f041c2208445087e31948e88d1a8bdb0d0418a8ae08a7b09548ab42898cee19d4840410786a2041c30541098112018c05d86bb0f761bec0508255204208ec18791a4820f17b41a880a10112018c3b08107224a34fc15e845708b6073c6e190231b01041e0e785ed0ec217a41a880a10112018c33b8675057a02ec35b86b90f961f3434f86d90e12183c2ca8a0106822d9c5af818107e2003c084810704da0a241428c0516ca146c32b85630f2e1e643ef87d30f1a1edc29e861d16c630042a48c06980b15c48f88d6894030d44307808900c617b43b082bd01761aec3dd86fb180a36ec6c08a0100e215c41ed83f107a60df46bf4dbb8cea0b548ea86030aaa474a602c0a10112018c33a80cb01ae116c0e78d69058e095405d86b70d761f2c3dd87190df642cc1728283234a09f418790251b011d862f483510142022403186770cea363c60281cf1f9a116c8ea8d91228235e489e8d5d23ae08045b391f1017617345b286b90c1e195c3e685950ac61b643cc81810fa6042408391b48bdb0d4430583510ec234fc0e785ec9a7f19d46dd45ed87ce022403185ed058602ec35b86b90f961f3434f86d906822d7e050808900c62d7a2f6c35123ae17b43b083e70112018c33a80bb1402431416a84511a7d2806044806301761aec3dd86fb0d721f3436c86b70f961c6434f80a11ab2095403d8003000a060411d834d05c917b61a88d79218a17b23b0c3510c16073c1f3808900c6464422b8a01224a) (ReplayFast.packedGroup 6 0xb821a8c36103d5062e5008ce082ef05dc083860a82ef041c0bb8d3f02ee32140bb813b0cee141c0838177031612cc04882330276319433b818f0046322416a803123ae018c1a88d5d1ab235a48be8d7101160f648688571017635cc35b8261206d0d460838177031612cc04882330276319433b818f0046322416a803123ae0d4412a853d19420f6464e91dd19a532868ee8cd0993b080404580630aaa47c484584490dfe336c3c3831520f10d460838d911b1e02341a883d89913475c33a86030c1e16542b88d9d1ad232144dfcc8919a114f68ee8cc486a335e41a8820123e112ce8eb80a1027619dc67d8ceb0a0e028467c91d519da023467780e71afe340c83d853c86b712cc2578f92831705dc0838d3f02ee062c1198c85020e319431a862923ae0cc41ad82d5137e36446b58cd3191309548ee4c85814204ec33b85071afd319609d80e501ce420c8c249bf86f6111c04691d70cee024409d818f01fe08cc03180bb0d6e1ae435d87cb0f9a1eec34f86950d9e1bec4df8c651986432c09f4c658cee024409d818f021a03fc11980630402005401d8ca11912095418a9024937f19dc048813b031e04346bc8c9d217635621adc677012204ec0c78023005e08cc33a860301b20a042aa80db0a0e475c0508d7f06b636446b58cd31bb2095424b8315137d0d6e031808d088e1edc6c38d6f22f236520c5c177014233ec08380a119de04ec33b85070142111c04682bd01ce018c6bf80bb0d6e1f2c3b791cb19fd05de08380a10276018c33b86750196034406b843d08ba116c7e48d7f031608cc0c7802f01fe043414086ef02ee363c6e18cd11956023405d86b70d761f2c3dd869f0d9e42ec09e917b1ad105de08380d70cea032c33b813b0316063c01782810dde0434050845d1afe03441ad82470aaa15cc0bb46ef85860af46bc4177a17e37a46c38dd71b2a022c0bb435b81ae19d406586770276041c0c5818f005e0a0408680ff0466028422e8d7f1f9210f403191d71b76022c05d86b70f961a7c377835b1b2235ac85d8cac8ddf3f246b78cb1217636521adc43d020e475c050845d1afe3f2468d418b814211746bf8fc908b610f46778cfb19fe33e415e8d1a820f041c09d867d0cee19d41ad818b224a0b3c82e8da9012a10a48e391f683170d6c050813b0cee19d4377818b012a3f342148cf90062063a0c5c6ef020e34bc1ad813b0cee319482e8507059a02846bf8c85031630163468c04831719dc048813b031e03fc11980a10316018c046844b0b9635646628315027a1b443d686bd0176039406e8d1120a231a2642c0a11afe19dc048813b031e03fc11980631b1a37c4838808b23021b443d686bd190a02ea632c0a1027633e46d4807123991bbe1ad813b0cee141c083835b014204ec33b86750dde0254214803120163192377c107077a34bc1ad80a1031604ec80a8dc720ba0b348b0808b0dde19dc048813b031e03fc11980a11afe338488b8d77062a433c642c0e501ba321282ec67f0cfa19dc8404da98142463a34bc08b219d0d6e1ad869701ae032c050818b027619dc33a91e508aa33fc6eb818f0b9600bc1408d868d2f041c82b835b887a035c06880cb020e028409d80630cee19d4074835b1b5235fc83f912522fe4174119818f005e03fc123908508263f348718cd1011602ec88d86bb061e1a5a842c45f0af2181a83fc0a106b636a46bf81071a5e41fa6d4c0d7019602840c5813b23de429422a8da90b96370a83fc0e9087a035c065813b00c619dc33a905d0466063c01780ff050241fc2098fcd21c635a4668808b062a41ba83fc43d0142062c0318dbb011602ec35d87bb0d9e41c42e58d6b20fe334a838c06319c241fc6bb4dbb887a035c06580631b763564662808d062a02ec83890dca0bb03a421e80d7019602840c580630cee19d467c8d071f9a43fc67d9107062209f40468ce918b20a0c05d803d213e027a1adc0d701a2032c08380a1031604ec33b867506b608cc0c7802f021a0a048bf8699048e155482e8455210a42fe1f380e9087a035c06580630f6e36ec656808b0076407282ec10720ba0d6a34cc0d70cea032c33b813b031e00bc14080ff046602840c5905d08aa1a64842c1d319c2334c500c5cb19891a668bf80e9087a02840c580630d321a4c04580bb0d761eec3678a0100c61584670907f862a04f234cc0e9087a035c06580630f6e37846b58dbb0d32334a82ec0d70cea032c33b813b031e00bc140917f07ce03a421e80a100c635fc8b0808b1fed321669590511909406e2788bdc8d33022c10083150d311a4e6c685611ab10d6e1f380e9087a02840c580631a0e0b2c1ad912520d243fc22a901a86b7028468382cb07ce03a421e818b19d6158434990ff08aa0d6a349c0a100c6441c1888ce918b209443494dc781423196683835b8d1a340a083c2d1014204ec33f867d0cee0d6c842835b0276408c6e3905d23d2041c8528c64a0bb028409d806f228247dc7ef8cf901f60bc48a241078cea0b441ad86050c0615540838fc9014204ec03186350c5247a403890a5217e3f7c6bf8c07066208cc6758d05058e09648734dc7877a47a48f08dc6a04719f48ef4dc7814201bc09d91f71fbe03ec1789145082f340c8b88ce486b7041c7e480a1027619dc065843d08ae11746bf9023082e33fc9028dd70466))))) (q (q (q (ReplayFast.packedGroup 6 0xcc4669831515ca0d041a78d8311f22bd2258c1e323390cfe1ad80d523d234bc31486310b2640548478089038618d45458331096207740bc809706222c8419f855d0d1631822aec3150aba0d04662433f8cea0cfc1a091fa8b8b028461483410b892c8631486310b26405404480a10cfa312c6bb8ce11bda374c695915f062a04140768ae5219e156c1df8df315b62c56203843289632a2c1ad80d523d219f4258920f22c12a2e1ad80d523d234bc80a908f011219fc31a862903b6078c3498c0922c2441c0ad832906da301c25a8d4f1bca349c1888a8b18fd2bde07190a29517038c500c043214526de303895181f2009400e8765880a020a230c0a11896112c612806708c11a4e0508c4b0bdb1a34622435b86b60c440bc4461814230946208c21181a0b1c02180e3082f454c04f435b86b6105c0e78cb4882f073c6bf90a50d310d6e834841706b632d423085ed0cee1a4c6f0868d200e3762359c7870da60512349c341077a18d431483310cee19d434986b30eca2d9c0c585cb062a35da3b2c3bd0d2619dc28386b08d6718d43148331077a116454586b1136e301c34683691b651ac625a9195062a35c2349c3410cee19d45708ae7096a172c8f98df08bdb18a41ad86310b26118465a8635082e0cc41a085ed1ad6334c6f090b7062a2b922f6c46106b632d431a8629082e0cc487d9069096217b4843468992820d4c4a845ed8682171434485ed0c5218c42c986750aba35dc2e58af71ac60da459e455d8cea0c546688ce103161572344c3410b8a405484785ed0d1235dc345cd6f19423432344d08f04020c546688cbb19ae33840c5856101da1aca2f6c0c501a218a431885930cfa19d45738ae50b9635dc6e9855b086e10cc6f9804d1f4517160508675184a30548fe8c4a89630d0431a8629066217b425a87651be111861ad8cb50c6a18a420b83310cee360c6ac8cc51b1a0c5419f900720d50f16219840301050cfe6c68c030cee18c431486751b02164c3498ae516422cac19f84b709621a242e485c51f250d6e31a8629082e0cc405082d1078a33ec60c8ced00d603e41ad845b19550d6e6758cb7062a1b2c2e685c717fe19dc34c8cf91a06125c56f8b15067b1a2c19e835a878b105c23086b100e2116c85282d10cfa157c07c83c48d6318d431483310d320d042f691950d6235ac6e18dd9062a125c56f46b1a32a12d46b88dcb062a125456f45ed8cee2b848d78d71062a336a2afc6350c520cc40508677184a305428085ec88c30b4431a86290662028433e8c291b063564662806b01f20c54230845b078b0f1406c4461998a19dc34c8d811b12125c25a8b14882f1ac420b8cb508c2055c3588417196a157c50090fb214a0ef465a90691a3a30141a090a5077a19dc33a844b0b96228c5b384b51aae349c3e686b9017603b48574d1da14a2db2500c46102ae19dc68e8de10d1a280268ec6770a0e30261a08b6d0b961a346044b6d9be22db46f64cb5a3161b2a2afc4170d6211840ab86b1082e11842af8b7182b636922afc41720d21ac42308a8b214a13ac87d834116e2157c8574b71868218a43188593211e10f433a8cb50b96355c5b887cd0d7202ec0768d0d0ac2347265ac43d018a35dc695820101da02ec35c87cd0db21c241368283203205ec081815319692a2e22f83bd195210f487d8a8b1ae237c46938de500ce3286076914f1aad2a2e25a8b6d226d1d962e58c0888c3028433b86310c5219d46128c3d18960d042e58b670a0242942c9855d1871105e358806d01420b4420b80fb08c247a406c90a502ae306405086770a022a2a230c417014211840ab8c1888c3117420b80a11f4211840ab8c4488c3116c847843d082e1ac487d90690eca1f3435c87590176055c22d908f087a02846208c3906f613c42304765887a1d9438486d9096a486a20bc2d100da43ec0508ca1183233fc67280f901da105c655d02301b132863588ca123d242946558d1b814231140ad8dac995732ac25a8cf7a2e6375a655c341235d328635890fb08ba105c64e8c851a4e03b49024c9d9bae03b468f4c858682319625a91ae88c311841e04761814230740768c408d63028461481570d6241a43b08d111b0636342258d5900ce43ec63280bb01da361a632cd8d0896356403386bb0f761d6c346918306f61a4c6c383e307851ac60508c2902ae361c68891c30d61105e22e9069137e31946428416991312d46d64c85887a116c84780bb0d721f3438486d908ba031416882f505060d04136800f040206046b584b51ae1319622e80a10cfe0db48a180a118ca056c6224c6581420d040ad8501235d26fe6c38c751b111a6622e91e8885311742868d02851310fc67f417788ba34fa083c0630176018c35d87bb0d9e45ec09e40a1820e05dc050860b0277115c69f40a18cee05dc050813b051241246bf4289820e475c33a867702ee3f3420980a108520a2467c8d6901ce08cc4df4429820e05dc8eb8c650cea19dc04a813b190a063c01884290d32115482b4c85a3ae319420980a100c6341c6778ceb2162113c0738255190a48041bf8cf707c2326434d800b0479321622a8dc698cb19d433b8fcd014204ec0318457218a4804018837f201633dc6778cf919d641a401f83e101ce095403d869f0f961adc05d844119fd28062838dd88a7b112c80b44b38506) (ReplayFast.packedGroup 6 0xa2404680eb0392019c05d86bd0f5a1cfc35b87cb0e320d8433a919920da0a0c3658ced12b7024c7c846cb84ae34140508c1900d61b2c135828706ba316411c80f118022cea4a8c2d50c0523e633a8341136d17b605085ec8d63172c6f8435b867e0d6c305455f814219d46258c29183a172c1a091f486b702842af835b0d621a2e5958c3c86b719fc19f867506b6024c16a827d0502081415a855f01e607ec01291d701aa180c2aa868b16e207740ed80a1184a311486c8c1500ce08f4082831522291ac633f833f0cea0d6c04982d504fa0a0410282b50abe03cc01291d7039e02245b280d908ba116c847895b0d62058c64489508d630b5433a80930502081413e82830142309483390d92165157e1ad82d50cea024c140820504fa0a0c19f91d7039e02242af8d6b1b22351c68f8067049e0d840758b652041157e19f867506b6024c16a8281040a07ec012801d0abe030406a86030d162db40508c25183a430c86c806706c246f2345c025003a02845b68c2c8abf19fc33a809305aa09f41408205056a07ec012828323ae073c04480a116ca157c22e80d901e21a2c616455fa3ae073c044855f0d1603c406c845b211e34ec04481cf23ae23e435d87bb0df619fc1b786350c522ffc1988c07096a1ac46a7824f04752ffe04481cf23ae23e435b87cb0e322ffc25a815b12a12ffe6938d4f01d6093c8cc468b8142309460e90c321b2019c1b090208abf4634689435b839e0cfc31a86290cea0d6c06980d50c0615542af8d6b1b062ffc0ed81dd0662334c3458dd897ff360c10080671b22028461e867501aa034c30180c1019a19fc1b78d1f06c203ac54591bd1802095c6ee455f8cea0d6c06a80d30c060304066833f17fe076c0ee817918062dc42af4c0383ba076c2aa80c1019a475c0508c291af235646c48cc51802019c08283151b16445412b823e97ff19d41ad80d501a6180c06080cd226a2ffa600c04d16412ffe33f833f06de04242308b71809a2db63078b218b6a020a1adc33f01420d6c61e8b211657058c6d24b219b060d046c8867f0cee0dbc68f836121fa2b8633b8b37215a3762545cd831b2219fc63b4a018cfe058c1b5495b814230b44ad8d9893731af405d46f782b60cc2230c67f0cfa0ac40de8461068226e450084b51a4e1bdc63f4a018cee2cdc5208361050e31724dcc6771a2631ac6cc8195096a2562230c6771af231a46888d89032a0d8425a89668213028433b8c29185a3074280834102110d6e19f835b08c226e40b18d62937311846ac8341067e357433f867706de34341b08b37096a43f46b84461867e0d6c23091c3137126fe21f90c89373019c8eb81cf02f226e41a0820112b6379421f80f70112366407780bb0d721f3436c870904da0a0c84e9065032232cc081817a937336244adc4b502c6254633f86350c520ca41b58c0688c30cfc1ad91d70cee05e487e80f100ce073c04489bf0682080447c86b90f9a1b64384826d05064274230819102fe05ec082919491f317146ca8d231bca03ac8b645c5887e02ec07780ed1a251186078867f0cfa426c84e43c5a01e36221add1d7039e02240508c25188230a4616806701de10fc1a0820101761ae43e686d90e1209b41418287050a3034610808f00ae0d6c83280f3182202bc081819102f50d6e33b90fd09610cfe33a835b018e034c0e1833f19f633ac0468067058e0f1465a8d07220e0c4413e844b19d231641418043082e037c34691aa878b33ac163806719f602340e180d501a6031c16c86750c06423467f8555087e0f148838311050233a462c81fb04a611821e2ccfb19fe10fc06980d50cea180c2aa91e9011a33ac0508c190386171407183c518b117166768201058e019c0508c1901761aec67987bb0df6056c1208315196d118607186be87a3085401a43c5809a0304066867d07890cfe19f835b01a6031c05086350c5219d41e88d2f08c230f46b585c50662334c18a895b1b060a044a888f91bb9256e6b580671bc202240e1867506820804573868d0bde17ac6ec824103ba1bfc3c38c9d223d171623080a116e230f2230c35b01a619d406385c5050209f41418311220e0f4419f8089038611822e2c35b0c6a18a44ad833107a2171419f49b78b96459a2e2c5c5018203340bc804d0eca181a230c9b708c1256e1ad81e303b60f44697833f0386034c06386750d26256c4db828092b7022433a89bf068215746f88d271bca112c2e58d5701da1f3435c88a3017515763468b6c87a30d6c0e180d501a6031c31a86290cea1814301855507a235ac6ee8067058e15741988cd3020a0c5447c820120aa090247cc6751b06300413e825305de1ace8d989b88d170c5408282c700ce19dc1a0820115c2090427b86b30dfd15766eb81db03c6347c2868dd887a344d431a86290aba0cc419f835b01aa0334050867d03ca05e43458c070a0210cc20183d08d1707bc17790f48abb0d6c33a80d30c0a0cfc06080cd018e19fc33e86210c6a18c431481db03c61574883831104fa0a042a681bd05de0074345815b01060ca40a98403180e43cc25a895b1bde353c29a8dbc8d1702240508c25181a311460e87611842019c1638449140115761ad81e303b626fc1a08c6503c6346a258c0a121e10cfe314835b01aa47a4318859301a6031c31a8675067e35ac6f090b70962)) (q (ReplayFast.packedGroup 6 0x7840e1816f062608cc048867f0cfa19dc36c81c1031a03fc654833f011a062c29e80bb0d761eec367813d062a35642e58d7684db19f4907826c84e302341e6426d85a2042411986350c520cc40bb80f90cfe43ec138826d06da0bd4159839da202059a136c6210c5209b47ee833a84db09b4144cd1f0a22375a136c35f02ee18c431a821501f20b44136808b00d608cc19f816f062619f43108179009a020c1ed82ef0c0a10cc2a68403073a47a434c86cb1f7235fc07f84290512114418a8d0d01da35ba228c6310c52163c19f813d0d9e1eec39e835d04d628cc5178991146248342cd8dce8853022c19f8cc319ae32ec65f8cdf19a2080407682530ab61afa138c109046618d4314833102ee03e416890fb04da022c0b783130cfe01447d383db04e20db417a88a5050636941e6c6d9180e0cfc20a8ccd03a602ec14486b700061f2c20b876f08c631ea138c17700a23e9c31482711fc60cea19fc06500ce330a144c0bb0d6e1aec3e587bb0ede1b3c231813d062a35ba138c0511f4e1884318912b01aa18148f4840305de152c116426d8466360c6ac8d1121d633146c3808d00ce0c5421f80ed01761aec3dd86cf0df604f4033867501fe003c805824101aa11420bbc16f062608cc04880a1184a30f460e8c1500ce0b1c04681c9062a05dc625844b0b9630a4885910706220a0c6108c0d01be010c20b4177811a019c050867505a231043b0843f01761aec3dd86fb02ee09040fd8201050230a20bbc2d1014219d42aa86030c0a116c624855b187104261449125021233ec65a835b19f2111c1bd8177067e44948348ce503920d6c67c806919da0b0c67780eb01761aec3dd875b06c219fc1b782d700de09b410182470aaa0f0c24f83c884db33bc1ad8cf900d20b5c8928ced20d219fc67482ad050a265483b825d0ae634120bbc10919f60a248928cb506b633e41bd844705ae33b416180a1183241a43028cff1a0a0f940bb8ce502c633ca0bbc0690cea072407680bb0d761eec3ad83c30aaa10a4301410984da09c408482890c6a18a40bb83cd02c6055c19585010bda36ca280c2d700de18d4314832b23d6092a1e6c10902ee09c4500417784da0d04138810905124494050867f0cee30b4305868b02ee274c59b82dd14820ab410183cc82ef02840bb85008d170a241e6801d224a05e4079808f014230b4037867f0cee0b5c1e6820318420ab414280af148207bc7d68500879b0b5c03791eb048d09c60848289224a18d4314868b22fe09b4138815702c60cac6d983cd0bdb23e46d243cd85124494345917f021209b413881631b4a0a2403781090d1644948bf826d04e218d4314867f114617b4159804d02ae03ec0b1832b223607ec167824b0106023c0f891f7087a0f3457045ed81f60b3c03786350c520bd438c8369003a1cfc88d42718682449483480a1187a312c2f681dd214a30e41bd80a11896172c22580fb059e1c2417a828304e21c3c3c3876b0835228e0b188a28e330da407d82cf00de18d43148157065607c488d824b00562c8485c91f68d170424050868b051218141ad810901f60b3c03786350c521b2c136871902f2023c0ab81630656446c12581fb15c2301c85c80d903ba3222570c10902c60b0c0e78289224a41a433b81f509fa427414187c10e1e1e1c36f876b191245dc8dd4a8b83b60362451c06f0c6a18a4897873f82ae0caa38cc35b0d96028461c817906f60d6c0508c391882181462483e500d20d0416180fb059e449483486210cee18c433a870905ea22941418c210a9a07fc3e0870b0f761d6c1e185550c06117428089d30b362d8a384c0a106d230c2136c289021202848928c2902c635f2084c67f04da0dbc144912500de028433a8109187a364468f8d8315160d841a0804d01e22cf457081771bc217ac59d8b210c11157e101823088c3080c117410984da182c144826d0cfe0dbc084912500de19f469f80c508ba118402687090c1d042689280a1185a04240bb855e8e132c54041426da26a09b236cc6d91a46038c62e46d981da037c63d46cb888e476a349c0a118521d846208c3918920b0c21f806906f60f9484a426d84da157667b8dd884db073c14482cf224a41a4136869301f24494037855d0c0e01441018b21048d157636c855d1a4e03b421f86ca8db315746f246cba2fe19d4365855d1be236241a085cb03fe228c258d04104e509b6144912520d212c41ad89b704da181416780f905ea0a0c89283c50e32073c39f80bb0d6e1ae43e587cd0ede1b643848b2b1bca361c25a834122d52cae5958def1b960f942314b2ba24a12d490591ae84db44941e289b706b61c6439f826c878b0b0c1e290c6936f0b3c21e844720251cfe892873f1bca32146c3473fa24a03b46888c851a4d1c660348c7086b7116c8a0426d8cfe0db41ad80f9039e449483486210cee18c405d86b90f9a1c2430282ef0a9a1c646f28d871a9612d41a081ff16c6274c10f826c8e3318c4310854d01761af43d6873f0d761eec3ad86b90f9a1c2436c91250cee1b2c4db84b50e32482c4e949b7859e44940378d891bde0d0489f91970aaa16146e583e507851c6633b84b518ea0d040ff826d043e2d8a365cd4f0a1a342a1adc06f066644ba144c28906b60cfe67980a102c63062144c35b19f60cfc8eb8cef0cfe0dbc672860b19d6) (q (ReplayFast.packedGroup 6 0xf4a0a7c06d029d02be04780ae8aa7192c2a9454f8c96153a2a8c64b0aa1122e326848a890f193424344838c9a120a244c64d0911177633a85dc8bc319d42f045d98cea1762041c06b010519c632486708cdf19243374189812206220c3c091030d0636048818c899f19dc26743d580e20f521ebc07107ad1a2e209804684e3024c13846358142434a310c6611fcd17b61c28fb48b9b01447d345c580de3e0a2aec0a11895152e0508c408a7b028461e4501814230e227cc0a1186911460508c2c885302846144415814230921ecc0a118410f360508c0c878b028460c439d814231221c7c0890206064c0bd435b8a5a00d21a8c2970e520cfe3d98714867b1a8c3dd871d23310c4607390ba83730d1c15641b783721a140db4305857a03ac1b082de8513073c0338315138d09b627b84f9219d08ce03883d883d70774282418f8e0e1b720c5c7870e8105e68aa86fe82ef1a141b541098e861db205dc7cb0dad011e084826d0212011c119839d02f1011e0238109014202ec0b18c3d011a076481e81a50322414411980a1185a305486d8c0d18220af403281d3008205dc04d86ad0f9a1ae44df8c4082ef02841418287221630a205dc0470212028405d8c3d1b22347c0b080eb06c205dc0f083c482ef08cc6698cad0202019468f90ed207a06440f586f10f761b3c09f8491226a376205dc04702ee4494377867f06de042405d8161031601940e9818f01a6078418282891922349c0808491067d0a260e9918d01d60d8414443058892466a144c065011a024433b8289031a064481f428980ca01bc01780ff048a0c3c19e813c831f0424023867f06de449437780bb0316074c03280910cfa19dc81e818f038203fc078830505120c4419fc13f067b1b443d686bd06a10c4624891351a4d0c16037843d01b20b5c29e4289821240f40c88047224a1bbc0c581d300ca023414480eb06c240fa144c0470a1644d46cc418b811a011c89286ef0cfe0dbc0848233197633241b0818b060a111c8b2835b19a1062e892867500d2230c668835b031502ee0468233014230b48618c15183a01940e9836105123044080831103c2311422480bb0d761eec367813d027e0c3c2768c06862302841198c1500ca023433b903d032207ac37987ad0d7a02ec21e84490a0e3112144c0a1185230b45fe867f0cee44040868c0d0562402c1439119149e078451c85c70b9a0cf462241778512042402382330c6a18a4198867f06de301c0b78313082a05dc0b08233067e475c046830503a60d4435d87bb0d9e0e3c0f083cd03220c440808cb10a1232ca1e6c1d304660cfc0488677031a43a407f8315027e12446b8438f84660cfc0488677207a063c0c880ff06210d4604685c5017643946ca431183a61adc35d87cb0f761bb4367813d062a357468690cd06a10c161198cbb19920724075836101761adc3e586ed03d6142c0c88cdb03c240f20bbcc0702de0c4c20a808d23ae08cc19f8091014219dc6128c2d2186305460e831503a60d8405d86b70d761f2c3dd86ed0d9e05dc608810d170206320bbc1010279011e0bb82cf224a01bc08482330122028433b86350c52011c0ec905101f640f40c7905d034a00bc00d843d2236091c1958369060a0bd42b9857905062c848bf8c39187a30546208c0d182201a404681d301c6010420b404782ee01bc08482330c6a18a4023832b223600bc80581e1228e345a023c10902ee01bc023911b005e402c0f0816f06260c4400e80c102c2070c06a82cf049615541c7855c878b142c6ec438fa24a0f34046823300de020c1ed82cf224a02441ad89b7071e01941e28d271b9637940769174878b142403291331962152c24b81011f810c460bb91250212028461e8c290622172c625404782ee44940848233061e011c0b083c521da360c6698cad05860194080813d0da21eb435e823319a601948928d83011643b464e8dd70176110c69b81e11bb10f160bb804701f20424228806f010619f41e28428879b181c2ca83cd0a1634442e58d28879b1ac46c443c5808e04240bb833302c20c3c0b7867709fa35fc1e6867702ee13f489283c4879b19dc119835b09fa1b2c04682cf228a0f3428080d5071e02b4032835b0d96023487486d10f5a1af43ae80bb0a9603b42848d268a97019433a86030aaa0d6c365913321123792280c0ad20790f36119867f0cfa070436c838f00ca41d4874438f8cee13f465d850b19b5011e0bb8109014230f41888c4b01424494614844b058608cc60a8065183a0724046876101761ae43e68695014208cc60a8065011a024433b868d188a0784852818f225630e407f810d18420dec60881ff008e0052188c0a1183a072404682cf224a01bc04886770cea0d6c30286930aaa180c12380d5005e063a138c6750fb905de084817704db0764828817882ef042411986350c520cc40bb845104da34bc07c806b02de0c4c048867f0cfa19dc33a808307b60e3c8858311059a0a04141802f031a070487c816104e236921c7c109046618d4314833102ee09b469783cd0a0218c431a82150c0e01ac07c8451010608cc04886310c661d942038167071e043401a4451809e1142280c17701f219f402886071f4a10ca228c0910cfe19f433b9108879b05dc0b083cd01f201ac02680830cfa10a658a8606879b19fc33e81c1207a) (ReplayFast.packedGroup 6 0x1f243344d6b85a6082c1234d69a06204f26aec2cf1aad084610882130c79356604582b9223d355e101824697030df45c04d5381f60da417a4d4f820a34426a5c08d08921cfa6a3c2c703ae426269fc50b0a22395a69dc0e701d23cca69bc0fb03ba0362697c45b07ad34ae166829b040a09e2694cf8b0cd1349e28c8540982330441e04d23a24e12ea68fc0f31ce11c6e2e5871a82f70734082817a9a3b45bc23147d980921f6268dc5db1f991b161fa847d0d8a01e268bc101020a3972362c6c5024d344e08c90089a2301949044d0d839a05ec8b4813e9a17017c2a482309a07017c01a4cff85da0d1c05282b099ef113c2ab83c299e7035c0628247003a020a677c1df0226053a668c45319a133a60e390750285339627480ad0381338628b853a99bf1bc43c64c778a2e40aa486c6630b7219c245fc10d030d21ee45f8cdf18ee24343398c77121a0ce419b887a99bf31dc2df890c99b718dc7e84cd788de400a669c46f090533461c283d2999b1bac0d04cc98e861e9246bc6491f3922fe45f88d6998b16e463048ef85ee1c5c18348bf893e23ba43dc8bf10f5330e26f846f090931262f18c48997f19043654cbb88de122265bc6750d0d32d62dd8fd0996702b421d4cb188de32b61da848899570ed42a847378e6e3f848884ca98a42176245fc353117d32862708427098d3276292803499231a3c644c5e90c0d12f627784bc990b0e4429c4c7f826a122263dc5250a4600d2625c4db189531de25088ee98eb0ba46a94c4589aa3112638c131090931ae09281a098cb1bfc35e4c618a4215321a2c7cf05f21ccc1a24c5d85de182a62cc2f906893126046808b1891312e044808703d2067a624c5190ba5311623484be9883023c07980d8987b006c1154c3989c2133261ac1d3039e075c7674c31a16a1d62616c37b07da30a61e1901100f5309603284970f163efc0a2409b8336026a610c2bd06c20d7260ec64b0461306601f80e704c20fdc03d4c158a4e17621f0c03f07c20f0c608d01100f130360ef8113030d30262ab85f2980f03e4602c0531f49300e0e9831502790e0e1608201070516060718045013d0d6e297835a8af712b427f43898af6160431e438787120e1c31e4c0181160b0c82144b181160b0c1a084b097ff40bc11e4289862a0a2481a823a97fb0aa40da90f697df07f4898902f04752e0620083d296e308241854b6d86ca1a1a5b2c19701392cf62908fd09657134c34a4b2185a20bd2545c06d15152c561a081cf02f52b862fb80d89557042c0a74a0188b208ca4e9c5210bbd271e36386ae937f11647e149b789ca121247cc5710465230e155868691470df47e147df8e7e1b0434f915900f6001c1e047dd8c921a1a361c13f20c61b0a3edc49702891f6623e81268faf0df411947d58e3e0b923e9c55504651f4627286868f9b435403d47cb81ce0fec3d847c386ee0f0a3e0c45b01b11eee1be840107751ee60d880ae8f6f0eac7cc8fd08f6b0df41dd438381364524137438187060e0431e47b380ee40c435b47b1888a118a38dc2b9050a07fc38d826e8f5f1a8485a809c8f5b0d0413947a989d20cbe0d88686864f0c9c317832e8f4f42441e1410780de041a136c1d704d9105e04384168d7f019c35f47a180e23eea3cfc4470f6d1a6e034869a8f3b071c830479b81161f023cbc2bd23311e4e046918685230b1c148479180d243823c5c44921111e260438aaa8f0f16547e547839f023df23bcc06b16411d9603887648eeb071c8dc476d888246fa3b1c08723611d6e02d822a8eab0fec72847518cee3eca03dc06300f501de031807680f3018c03c407d80c601f229fc6430a7d1506321854082f702240bd423b80ce08ea04fc087013d09be045826e82fb02240be4181811206021e1c0690785026e043809a8837023420d43c180d20f021e4c06907910f1e03483c682ff02240bf424180ce090211ec067047908fe033823e828b01940a2413f80ca04fa0a0c0650281050e0328142827b019409e4419811a106204ec08701390c2e323830a8613191c184430d8c8e0c3223fc64508fd0c1e323830684e7022c139441d811a1072334c6410cd1150e32185428a73190c29c453b8c8614ea3a6c7c30f711d2e3e1879a8e871f0c3c846cb8fa61b2a388c7d30e211b8e3e986e28e831eec3cf46c78f761b1a39fc7cb1b811a463e586908e771f2c3d4472d8f961d8a38ec74d0e951c663a6873a8e2f1d3439647158e9a1c5a375c74d0dd51c3e3c587888e131e2c3c147078f161de2374c78b0dd11bfe3d987a68df71ecc3ce46f58f661e4a30ec7df0c391bce3ef87a08de31f7c3cb46ef8e861ec2376c7430ee91b763a187548db31e1c3d740158f9a005236bc7cd0ea11b463e686f48cf71f6c33d46cf8fb219ea365c7d10cf51af63eb867a8d2b1f5433d461d8f6a187200ac69500291a4634880148d770d040e782c306b91ae60338bee8d6f04140329052871f07141c746b180de446a356c64722191a8e0498fd88a9b192c2a6469980de3e22122c06f0489176e33a85da849b01bc126424980de0922123c06f048d092e037824a8503024c1404279812609e213dc09304f509f6049827c8d27024c7c7427f812609fa336c6490cd912163268484899319dc26445df8cea177a265c6770995133633b84cc898f19dc26343d380e2)))) (q (q (ReplayFast.packedGroup 6 0x2352411c06d00e23b940378edd1be216fc773855b04b218844114dfb8dae0e626f9c071116612547bc4df180e201b40358e11092a393a459cdef06720cdc459835310e537be0358ded1c8637b4036807100de3dcc7708f5907d612544668fe30cc2198c476c8ed10e608e440c4ded81a203342824de9848240d40a24de58cee3fa26f0c34b015a0ad2672c34b19c9377614d82f49bb309541288f309baf21bc46ac23911a9374e28f858e9b8f005c01282309b1b1a0c6c64c558d4a1d741f38c5498430724610469b8d3608f26e1c37707be0f026e0c1fd1b7b0b2411e47cd8f9a1dca3a9c43f08320e643a987669b673ee41e94dad88b60f4a6ccc5791aad365606280c30c0535fe25a81809afb073408281449af30e3431e4d7385820902680c117029d03c6078808286cf0d9c2f94bff8de61c8a57bc06f048e00ac06c48eb90920c22454c619061514e628c8538912b18543344881884e10e22d8c51f0b6120ce26984ef09710ece1a580ad05610e861d083b300691c263238dd88b931fdc10e44ed811e02440fa81b6899f2ffc03d421d89da08742e488ac843b13b4419886b043a00640158709099e19c42d988a10b72227c117880b043e08e479044cf8196032433084cf107a13f444a88a109e222a430185eb1ee920f604a8093107921d604a808f09ca10da2d8c5b11fa121c610f8542905f138426547f189de23aa276c35909d91c2606486cf80560912267c0cb018e0254048862d0a0a133a276c4ed10ee36ec36744ed811e024427687f106922204367c871093221d2276c17509a612b44178d730196031c04884ff10ea1c9427687091a021b3a4b4c4e71ff9240e27484369103139c6d6483d8c56177a41dc5f50c11087619c8d9d043a1fdc8ef883d09ca20ea41ec49d107921e629d88498dea1ca23fbc34712d11fbe17b8308843b0ce46ce821d0b911fae047809109ce04c40df45c9894222521b3c6d9223d0d967f086ac843b0ce46ce8d911b660d941b385c9043a1fac3f78d7d1b0d1fbe3f5836902c6371c0ba881d09be129c40b421d80560a0c00c822b043a03240158245050602f400c80931e3e1fbc793825504ae38a43fb8f2c8fdf02440498ef1019200ac1228d531b810876064802b048a0a0c04a808f010a024c10e821b10921fbc43c8ed91c5e3d1474d806504be096c7a58f410c0a354c7a68f171e8e112c1658af690f30324047809304a237747048dfb1aa6388418a81950fe11fbe0b181611b0e1fba424c0bd0032024c0488ef904a609447858e170fef16ec04145c986ce0d946c883391b3a36cc064802b048a0a0c00c822f0fee172442488788b930a0c0158019045e032412285c9100e212642f80931b8517262f38093012a177404885a5043e3bc47958f2f1092172429d87950e2a43bc14a47f786ce364419c8d9d1b661fdc141802b003208bc42f80c90056091404980911de2370c79687f10c0a35e40b18dd28fef1fdc2d28359100d1fde1ac887886cf0d946c883391b3a36cc064802b048a0a0c04a809304d60d9c6a987f713a617743028341110123ee47d88210b2e209247dc59f0b4a240a440c2830056006411780c9048a023c0488881100e21e42d2821f1ded2206440828b1b31220673c83151d051fde44087f7109223ec6bec4e51af93336666867a91f7023c0488d94909313846bf436786820a0c00c802b11f50d966c883391b3a408c00c802b06ca0da40b188491b8e375c6de8c1d06cd371e064802b048a024c0488ecd1df23c0c70b83151b8d21266d988489bbb09441278e369ba70324015824501263c7c7938dc31c52371e12a880686cf0d9c343484986ce0da4064802b048a371c42483411ba5212632088071ae6212426d821b1bb308243564dd385060064015822b0126370c42f8dcb8c961a1a1b2cd911b66408c1b24dc19b8635e43f848fb9bae08ac6de436591f6023c049809106ca374c6e58dc11baf023c048828b050a3a1a6e5c3651b8e05d46e583411b0d374e1b28dc705060064015822b1b7a0d046bc4dc785060064015822b0192091404987f10fd6371c3f74dcb85060064015822b06ca03241228d7d1b7621dc40e8dcb10b5217e42f821b0446208242fc803043e217a6e7c5190a75361e0498d871b9e06540cb8eba9b9f361c04780931cca064c74a4d79811e024c74c81951e2523ee04a8019012600ac04886870c4a188c6bc8c1d099a177c6eb8dcf10b623ec6e9881c9baf00640158c1d01261fbc3f587f71ba7086c1358d309b9f023c048817518ae322c0cd8ce29aff35fc3fb4dcb8126371e10d8dbd0682370e76a83151e3d36ee04a809109be36ea6cecd9d115936ce2748db28ef71c5c3bd4dc19d0a0a3c7814dbd811e024c0488e811de20a1c7794dbb88de13326d9c349011e02446d6c1f5037936a600c802b045536761ac88829b333bbc18a8ec89b2b363c18a8eb11d8e066c73c4d91818e00a40a745698ad218f26c7c08f01223ba4759819b1d05363660e82b29b171af437a85389b0f023c04980911d0a3bac0cd8eb4985b111c6164d838566360600c802b0461319663285d092d3023c04989689aff05d447d4d6f8e2e35ba6bec029003204da6b9c095012617942f38d73110135e601480190c9a04da6bbc4ef09752a6e01c807915361d8a6b9c9d310f135c60fa836c9adf) (ReplayFast.packedGroup 6 0x3332753c4a709322b2a720c4a5094e2ae2600c1cf180112c60e784b09c4301247204c5581d231523a9c3790ea5383e07782e49a8f019c6a34c2583aa3092604c44f18110a2616382888f3f03a43cf4dc781f6383a6bfc1d11afd220627088809b6b038c04e4d0d820a343204dc041013512f626984bc8f370b0c3cd479781d61e5a3c9c4470f251e4616287908f1701a43c5478980721e22693c20d1c41341e02f8dc699f710fc6da4cf983c2248a335c1e10cd532ce2748cb299db178c693476381f21d923a8c0dd0ec50286050875099d7022433a8677011a33ec7e68cf9011633b48928ceb218a341c31886291d4d3b5e33b818d006219d481d80d523fe011a078c04d01e11a4e16986929d8f158434d4ec58112022c62c4ebb88ba0b5406c4ea78ac2164c43d4e9b84460a5a74bc20304893a5610f88009cb3166c10f85e719c13946167824a8e031e3c3804e4188fa04a271ac02f003608c2712d20700020034608431784960b5c18b47b981e61ee2710c31b0491383e1b481f89557080c12448cb955605b2182c28506091a6e465869a9ae708046b94df180b604da6ebc6650a3e16223c3cdd70f0d1d566eb87551cb125c65598ba9024a25c26ebc3eb1d2d371e14d8549040a08ba45fc1e1117d105e0718445082d36f629580349b6b0de420c493d8ae236b2351c20b0d4524b608d84c52011248e22a84c30a05245e29684250bb1245648a89171252088449649178436087c49e4915922a248c111891698070b3c12348ed80b202ba3f4c4a70942237a361ce950cd10c462b08dbc804f009c18883eb00da01ac1f18e0e853b0a7417a466b89860622240c22b0aa10cbe10c904b1ab10c4618883eb004d0c46013806f00d60f8c24a8ec71c6a12ac72088f3066e19ac4768dd6813f4484896406183aa125c09f4027804e1b0c240806d00e23b7c0808f7101d2027c7b981d5088601b40388edf00de3d4c0308327058e0c543f4906e813f009c0388f7109d63882013ce250d8601c46da802707f63db2013c3db1d8a3aec71284810d8600ec038806b0a0202fc013801701ce3b5c080809f180637c412a82bb06221a84353902d0da21c7c6e38e9b03fa10c472883bb0a620894141832f015d394605f801708f2049c0c88e50980701c474b409f80e23a5c073803b00e237c4188869f0d42418c85a8dc7013e0fec753409f813e300a76bc07100da0fec7714c0380e201b476b810118053b1636180711db136d61ed80711b6a3b1276cc3fb07ea3dda762c36900e201ac28080cf019a02fc76286871aa60d2c0fc4ec5819a02fc27481f89b6b3aec6da4e51896602ba712c481023e01b403581649863138421b4c1d80e2005c0128c1d1a811b0e240849f094a01ac038806d023e03340118e510d8637f46188e190312069c0b24c31823e394461887f511d205d44484c3180d601c403686c31bfa047c0b2806b00e230dc28087a88d8701ac038806d1c1604046188e19039a1b0c7124e519986237a712c041032e049a4e3c04101be271a700cfd11bdf18dc2444819876a206269fc4e90911027e147809e9033147c7e8475b8e2e0c32240c75b1ca23904700815f103234fc1ed807100da37bc1fa83fb1eee3b8c240849111bd20661ed806b1bde0fac1f1848f07be237c2408e4a8eb739443ad8e411c022064762806b07c6057c7124ec580e201ac2848e4c903301c403683eb1be20fec7718f6d09222062711c6691ff60c22701c69f00ed206612a88188eb71d6c700c0711c020fac1fd8ec49c0301c40358e031c011d6e728806b004a388c720875b02be3b6469f83e31c4b142c7124ed987d601c46f88e9b04a2375a720c0711c823b561f583fb1ee13b1e038806b07d61e1c1f18e589c470f6c0388e231d763b1c1f58db59b8a0fc46da4e239d6a1a1a69fc4eb00e201ac69f8e229da3080435f4ecf8bce088c1868ecd9092150a764c2c1214d1d6e152875a97df09445f74e4180e201ac71fce3f07c63902763c07100d630dc1ef8c329d77009c00b864d0c960eea75ac0d100d6009c900853d8d1614f2758c615061137c6038806f1be23d7a74dc3fb1e793a5e1fd83ff1ef53a5630e87bc9c070f8c7014e898eba424c7de9099001204fa132c72910fe0992462c5190bc614ea3fcc7f903d22312743c2c723b916467fc830c8b1b1644315858c9ca320447284dc78a92371a4e3c19b138d3a067408eed032e3a5a740c19b03263a22710c3fb1c4132b62728cac9cf3193c3474e57884e1762728c4ab093e23ca710c3e300d601c47104e37a42e10626f9c37b0831353e0e68d4e98630334011900898533fe418349c7813a271c09348cb8026001461448718bce21c2437cc310139208e33183350ce12046038806b1046206424f8df31021208e7fa807100d637cc465882300e201ac43783e307f638866f68e4e9197232c038806b1be637ba1f0c37707c1232e038806b119637ce2df840e9197208c6f880d1019a01c403788cb0a2238847a98f611be63c6a710c0d1019a01bc03688cd092a3b6c76e8ed11be713fc0af8cc29be301c4037806b07c60fec7194def893212944664dd7893e2062476cdd70c42127c4764dd78c423f8c6eb48239bda208a46ac849060d22ce1a48de4904722cc6f88def00e201bc0368df31dba3b941f5833710462044437c86f0c42)) (q (ReplayFast.packedGroup 6 0x3764790515584360b7414951538436098a8a7c4ab16813da610d86ac8a8b2e3c1a78b5887a3450c19441b5953a09ac56b40cf815a3da407a82f505a2181c07880ad00b23da407a842d05ea0b3c29e82cd019e0e94274864b0a8a152434381b50f720164078808f07a13da67b4860ea297177c2fc8278a2870c048a1514994ba451e2528a6682d7078c0b55145a28a0cea1e8c16502da0cec18e83d1228b05240b246c38c821b0a7b4c5490a8a32ac7704e3d9ed238f28a1c303006945061a9835913952e8e16b8246967f0d3c5d14af9967e0d6457c512b89d644aa89fc4fd112214127b4c25b049e38c2448c18303da06ea446c88d09322242722ce451ed209547ad5135a26a1a3a89ec4e708e600d40978484a27307040df81ed201144de275809ea26b0d4c1a791a8a26702b44814f7b869e469a720ce41162538f67a78dd91c7938960348e2495d30d4c1a78ae882232bb41ac8b32821f043c088863c83e707cc7bd5125a24a3d3c12c8e3ca25f13a421c512b89c6131a893c64b06963e5e33a8f96896308042584f759eea1ab2892c25704c238c253eca7d06b22a3a04fc09f1cf1295652a84a9093a295a52aca5f0946295288dc46909aa1f3a766cecd060d446611190aea22f09a420985d2a22b29dc1118ad48b9f14642e750e98cca162a869c46908ce2e4281bc223206d1f3e86987ce853343a414c45b78b6e19b2691c65909ee11b4691868ea21f1e642b1510d894e3e0a856d0ad0a7536f62948dbca1f30ea421947438bc6190c11186951fc21d0c87c45418bce1502834c5190bc641a2884c4d913ed441e7538abaa20312842538a5e99db235467645418c86088c34a87431fc20c34183811f0c32150424450698b4a41a287fc5e70bc629e287dc0ef08c50cbe15c832ea1f333b423e830ca1eb19842d986708ef71dec23f50f3a1a61c8a822c0952089422e110908aa1e316fc8625015867235c27c3c6612029184e3098f86a1db13a43ee454187221502530c4d914c143ae28c85d09b9f08846e750e98e2a1e52873c4d909a62f2255ec4d909a62af26e7cffd1092373a872c2230e0323546e742678e02099a871c2390ac943861d490a69af3115c6bc91fe8f8301c43e050dd870e08ca86dc6431f9543663658c918fc23242869c77d0975324632c84f119210e861d08fd0a1a3195c5d850cd818a14126bbc4691aed225644a8306a19314941154ee989d202a47744e41894a2c1a556caad157212945614aad9c8212ac5564f3d883e10ca770cee11e7a4322865c4d3179916367e1858ca1932f1c24f8baaa18f128455747278c8e1c9a862c3390ce5430e2d78670a14f139c8535075826241d27c7c4650c363e3a85fc21b060d12be257906aa177163c2c590b988b63f0a7c7cf8f091142de10d8ffca16343dc2064bcb89b2134c5e550afa25a3e343df8619185142b630a88d4a14f04c424550a5894212ac5d944818bce1202851c595204b4094303509f9fc222a2240c22309014276332852b0c79426e11182211349425602a80f5015d424626984db13093e8627280a91f4124ee26984db1275423630d8832a117088c4ce5089894212ac5d7508789a6259a842c4e502621222798c1e91e61420e08f87eea103147c2d68fd0a0ff17b42c6507b89b624fa240c647090129862698a6092eb134c26d89748a73178c6948538a0330b6480c50778bce1b2a4cac2230442265283ac1f5038141c602f83baa0d717ac32b868ea0d3087c7c6506583ea06ea830c0f3015d417630f86230b113f668158fd8a0af47fc82ac4570c0d414e10d89f8a0a316fc339504989e21a3a821c2f70cba1872820c51b0bd63c7a64ec5530a9a0ee464e503f89b61b2a81ec5950c1d40de1108998a06b128455d502ba296183a812d1630c1d243619b890ca047198c80950218446179c092830d09ba1914104501983ce0d8a80bc1e906c540562d99013866e19c2807c5e90c15401e2da86069ffb0bdc1834d79871635e23adc75b0cf53fee2dc8606871b00cc00f838c91df146c2f585ce890323bc33d438d871a0dfc2404feb89422f127f4c51f0b5a15327f3c22119c13b6676c847e9e8f16cc7a34fdd8812014c2074fd988ae180a7e5c5190bc63f267db853a9d233a443468e8e9f8303148ff4fbb8b5216745074fb5825e00d27d9c2a308753eb601891fe98ff13941db8c7e9f4f0d1c3ee4fa58c82190c5694fa3804e23627d0c3b708753e7601780310502035c8ff4f4d81a603547a64f9382de31627c8c1f506dd3e3e08f83089f170eac6594f8985b20d8a7c1c4a117813df624c8be29ef707b406c46c38a3619443614f79a2223dd67fd912c9ee3115c16a8f4c9edb084c102854c9ec30ccc1944f5f868e0bbc199836a9e9b0a0401991fe813f027c3f14f4b875616c2758c6cb0d2a1efc7f08eb10cd13d1e33085889e831c8c1834f3d894212ac5d347878b221efa3aac7870ea93cce0778ff69e630d8c89c86689e5f007c1184f2d88ae182a465c8cb02d53cae62c8feb0d593c7e1df85629e3716e42a64f178b7e183a789c3ab0aa13c2e02f843a9e0716ec1d5840c9ddb076406c4ee9877210ea773c6cb0f7e44b2674c06519d13b963278f8c9dc7082c16982809dc31294253849917693b7e19d81669dbb07640fc4d258a1214446924ed98c360c22666c645024a) (q (ReplayFast.packedGroup 6 0x16944fa485582d2310c6e38d9703a6039c712413f83ba3fbc0ee88550c9a192477083db0fea040406c843d08ba11540e9813f0daa3ef48ac8dc3078e22346db8dd51bbe31542ab8c3b080e376a3f4c0490fd121563408625019646c427f47f58c9a237c3fa812510a9486e3268b85154604944b249578c9a2a544ab8125169d372624a84911b91407e077901ea4331994198521384423dd2871c65d21c548468578e510c111c9e26e87269fe319341a58ff087170e2c26091fe917f30e445f84c6a41f0884856520d89ca0ed424151b988ba46e2905c45d08aa305216fd1f504b60b7a88cc64f0bce4462904c64d0cee137c3434e7989de39e2521ca43142e08844c95207a2d20dfc023518d8a4e4632902c5f5182906ee341868103752cee163823e95eb2cec1ac8af49d8f113c7634ebd85aa0a02309c4ef1f0a1df4309868e9d7313942454eb78c8a13743654195832a39b2759ceb31cc5065675e81951d6d3ace75981951d71480e50889b504462692569c21b043e2b4a543d203150e086c51852038442087c50a46cf8d9e03628fac03d23e947f6130807ca3f700f403c4601820a04fa13bc60104ee176a646c4ad03110b7e64682dea3f315b431e51f584b601da8f9ced7078947c61bd8447078500e601c8078a3df104c263418783c2061a742c08b01123a1280fc2bf203e383a172c2b905c91ad636e86b4a3db01447e88230a3d7082c1698244979f2f3c2538bf6a3d3114c1c28232a3cf109c61c50af85ae092a856d0af0c2242b28f2c43f08c5478e121822aa3af19442f5868ea3a319dc8eb51cb8cea1f728e0c4e5087546a6293858aa20b3cb42fb85d89f5307c41b847e58df61f927d1c33303ea0dc278ec5190dea1bfc8e5853a9da70d1c8824eb580be453a6f6c1d9030d05ce03181729a4f15e45c0417d8076040c0c980e502fa46a403c48e99a4e08cc86e803306420922471c441092a370a46cc3851f9a346c466c52704652236223837b0781084e13e827904261762362c03b0d8921ce0e6813e8fb707543ed47e986ee0f7c23e8398899314842ed40d181ce01ea013c10103a61d747de813e802f005c013807100d612843f480d11199005e00b84f1093220444718fa300e201ac068c3a90815005e0138017119a3f8c47940178c5a005c63880d11022198c43983591119005e46c806d00d63ea40b280d1102223a46f6862d019a008c00b813709be061c26440d19d6a03423fccc710fd1034646c862d01a247043fc40d191b2478c7d488f301a20334038806d23a2141476984951e39478e31691c191e631c48e04c598bb609a462c47a7889e07f43d351e18826176246cceb511b1476e27084c88e4b05d43924eb589423ad28ecc1250fdd3ad601388cd0c5a400c3f448d991b23ad48e088f29d6b20446f68eb4a3af138c3ee4eb591d2187c31684e11d6923a627884ef11d1475601391d491b323644088ded09e2187c31684ef11d2137c75aceb50991475627888cc91b3009c46c862d2005474e1d78cb4a3a313c44794eb59d6a033401186870692061a439c4f110e5473e17c861ca39b337c2b351cba1d6085c13482aca3930bbc30751c785de18228e2c66522be18e41984def9bde15428e1d0d500f116c61d785b0a3831fa424c88e2a37f16145d14c5588823152707c2bf1c1d44be056912e8b9f178c2e74c7189ce31c2875c5e321d543e627290f892eb13644ba4f718baa3dc204dc0df0135334e26f8cd29f4b191c7d2506f80ca41ba744c0651d111e9e2b087a7062130461f8803f00f11dd662a83e71f7a1dd400880031821353e0448d4ea37b014410350778c8641da176c2ed05ce03628ddc12522211b963729110a3730b4469b51b58bb61a4c2c951b3811e025421c51b18122025426651af8c5a18bc08e43a78a460e9c7e851ab869e2a428d4d04d0d41469e2c1863ca2bf19942c74e41a2be39028d2d19b0561468e29282270a994676771919b0b153db67b68280a33717d42fe8280a3330764804519785660ad41748280868b09ac1a251958bf245dc305518b84d60a52067c4e9019e462c7704bff97fe17428c8c3a708e212228c7c3b5210146362fa85daa3170ed421d518789b215128c2d1671741460e6ca860ca29f02548a7518186a60d3c513517f869e290251cc549087528a651c8359145145f626c8a4aa2f713a46e55173a2e6181a8bcc2cd04f942f634390bd0379132e28284caa2e3035c8b85177859a0b442ed51758a423fa42fa8d2b0bb520ee2d6883aa073034c81c51739b2a2c828b8c0c505e936d60228db49f230bbc7c85151840a09fa61ec02f1879453e1bf8034a0cb129c8a74761820204fa1c6c2ef0569033e06783490c963b8427386870c6232ac0678ee101e2192c1a484e70d0e4544214808b008e0b0c20986350a9602b41da806908820e3483284f9014206bc1ee81d70ec23fda0dac1b5144945be2a8916d885a011a832c0570692192c3439065015a08aa832c34920ca45ae019802f0cee402406a9169a402011a067c0cf214e3b825efc4ef09e22f7a8b3c34f16d1457e255915ea2cb06b4343516388b20f4a8a5c5211952177c102914aa2c315841f0515f95f6129c5834af98cca450c31e4ae995d22be28abc34f15b545062788b609c7b00ec03c4e2b97060d3c5a646b3a2821aca6ecce3d1c56) (ReplayFast.packedGroup 6 0xd3c45e409980c20a2c04c80c90056093404980911c5e38542e4817f8682221c1a9886a82f7025404985de8133156c43e8359114101861458069012a023c0428093012223d452f8d91178a30d40308e071bee38247088e0d096a11341bd8419058612d41a0876b0ed20424825905b0d8235fc0bf8099001e1e6a030ca5f157636440e9855500d202540478085012602440308e551bfe387c71d844706820b0c3ae87592126413484c817b01be065c713815f1c091d7604a8e5506f6111c24a83c880c3155404a802d0032113424b878b00c20f241e3837707b639241dd8dbb0fe1018604880951c3604143ae8fbd00c11e2e2aa808f01221e2c3ac904d10422f046fc8341020a35fa410c78b0eba3ef424b80930122385c0828d7d06b220825e0c5550f16424c22681d300d2021404882c3178242640718e1c978b032c063850497830dec22384b51c6e1e2a55dc6610b2a19c252fc66112ef16548094897803200ac118809301220d3c45e8851112e203a47ac86512120064049802b012222b44158231112f088470983411c51208604980911c2e382471d878b112e35fa145c82111ea16543308671066e1554064802b048a38cc00c8977012638e4129828b21563b22145c0931c7208040488e19011e37f4145879a90432aec5e28bc11042166c06480c7005200ac1238e33066e053c40383151c15208606480190056297c4104bc59212166c41548f58196031c2828e4f09e223d25e0c5950ce2032c064802b107a198c301824d1ca615647194abb904a032400c802b14bf091c719825312ef08c4716495781960324310860284cb099418547878f0e44b24aac4e5076a37ba479c5e31b9d225626d84d912a9061e61c8187098d224626d896290e713644be486f8cf21fe62d2920e8feb136c26c89768ec3136c8434747812602544e943098a4a089c655412185fa048418446c58c9648b2080cc470202379a2ecc3f707fa0fb46dc913f1b890b9e1f38d40827f10842ec410187ce3732079c101244e224408f86810c960b9c6fd80f302d2332c6d7922901ee101c202847d1b4e368491085091a7210ec6d5822d015a04fa080c6490c4a1fd43fc88f281e7489c079836905b2079c44886490c9a04043628bc724422e141b187450e8e3fe489088948d8b040491380f306d20b640f388910c96192423e84a717c62e64503822106c61d1423dc78f04ef30a430c853e82031924326910681e71924326910701e62244080847b0c9619242538be3140e0884325864917c6188c31f8fcb220a2fa2080c64b0c4619243268bc71782488485685e3220a2f12079d227112203cc0f68ddb12ae129c9108f7481e72aec91381631bf61b1417380f30076364c03c869f20c6040420082770ec219344fa84010d02331c12a8433198215e48f441018d8a00ec6c980790d3e418c82382e702021d84284850519b1040636282e7244e371466a888d020201844398dd51bc633f442ac4c31f55143e340843a84ef11f43b08cce81e71a046158c3f01de03cc21d8c3f05ce304c6fd86c5080230dc60580411856489c448811f0c961a0c326863f0a1e1424621886f027e376c0fb84a7243627d45e0922105ba307c7e58a5f00be08c45e28275056103ce61f82e7182637ec3629227023e03cc62082b704ee100461b84411a9e305c0d3813f0a12215213bcc3f1122192c311864d0c7e102c619847d1782488460f850f00ae08c4019823304ee3f2c5e24d9381d2039c6c94abba44e058c36282e71122311c66e8d9b0076039c03c869f20c61d82362c6490c9a1b12470d1f70b150b9e324864d05ce1b161ed8ee085cf489c36281f702b2055c0ed806d0c9619346d38abb072211f42848dab1bf6102c22c88e12442036469c82e7045937ee324864d1dc12aee913815902ae30bc01d8da701d201e435486ed112237ea173c68305ce0daa362c64d0c923b841ed922702b2055c617803b03b622443258da701d201e435086a9216a1bb46fd847d15762f1c5e092210d8a07e485680f30bce16046364dfb9b4e19343248ee107b63fbc6d0844108c51b160c8922702b2055c617803b0d8a01e40088dfb0d4148be5e9822113fd35be32a8d6f1ff948a60b48d9f080e36ba913d227245219247535227a452489c2538ddaa44f047c914864b0c92129c5038be304423394913522d854e08b2915c619060d48a644892290c96192432689f5178e2f049098b4ea453193455d5227845a48966a485111a11488e1b7833aa443192c32689f51782088455d521f8c9601441188205045a1a0c07885cd056148762888da6a023404444651b1a01e1a3a89fc05f1b2d41f61fa83fb1b712ac6548893702ea2ac261dcd251a42142c2888de291bf192c32488df131121be0c88c0b10de41f461d486f81c621bc446507d8d061a0467c81be8ec3074c3b04fef9b5e10046cf4e2581d230426edc6491bb5377e324864d17562ae409289729bb72b2c324864d178e04944c14db780a61ed26cbc64b0c9a1ed25efc13902d1237e325864d094e25da448c64911be22442538a069123165408f86810c961a0c32484a7159623d45f188f3024a166c4c18be71b2e40ac303860f0bf644fc6db8d2511222f7c6f148df8c92193446f8bc69b8726ac092891c9b6f1a04341907c9b2f40ac30385fb03e5237e325864d1782)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20c177864b1c6a008c01486230c3e192432682e90c0e1dac2fd80d9028e1da43a1858f100e100c19d8d391b3e358429a825313f2284424e8a028e87051c017861f0c4e1ac4195816102c61d0c61d4769838615541ed80ff1bce1da466e830f027a1b548ac88070b0a37342208495078d201e31392188ed70bbc174802f0c3e189c123876b0ed20524198476b85de0ba401782470ed6012c405880f0c3e189c4038330901f192419d8da10ab63582405c60700621ff23b5c60700621dac3fec45b04651dae3258e350ed6350402586490c9a2f3c4038cbd092a1fc23b5c2e9005e091c02586490c9a201c3b587fd1acd201e0ad880382ae487468a476b8ed6192432687f1092a33043fec25313f6129c50947f197ce1694502478b8f1615642ad8dd08f1735d42ab8d668ed7192c324864d179d012e0258c3e865b12745d7404b85de006c3b58149182600c4017864b0c3e189c32682e90f16012c1dd87f10f7616d461b8247065a12540af80f3181d1fc63c580230052181c8dc85091885012e3c582ef0ed605246098065061e192c71a8c1f01fe008c014802f05d20a0c619804b0fe2311c30385352372310c0ea813d0d9a42d4368858118160a7c613808b03fe0054112837704a630dc8df8c228fe31dac0a4802f0c3e189c6fd85b5048e0cc23c5c51118351dae324833b185d1d0e01180290c4e18947d781e303c20472338d11308c517666e189e882030bc41ed81010ce217646f38db91b8a0fb410e8c3e8d3b35ac6ae82b28bb31dac3a1867102020f6c34086830c0e30fc6dc85d90d9e0acc34e84368ed704046f347698c920cec6d7475d8066007c6c64747a16a1d423a1c10107b60bc404180531b7219c608083f31bcd04061f783db0ce203c408086cf1b7e0ff461946cf80b2365a080c10107ca0ff461b46718c0e0f6c340864b0d06193417486710c5e10dc15985d506fe0eec00e82808d3b1754311861f06fa365c6d6801d233919c61fc8dbe8c5f1a04325864d00be10dc1bf83ba8b9317d48d4459d9a223a2400883c0899739448f5918c88934494722430b89b2136c48f429d8a0606dc06c417f86a6455a07ac9a9132a2792065d1770bf21822016c02d1fa613f2042c65921a100b630385f72056183c065802d02fe078406c80f519f202120bfc4fd09c2181c27e84270bee40ac307867502fe1f72145c337064d02166188502805b00640168747010a0eea10ec053010505fe26685050c5a18dc06086710bbe0ce414e40cba3aa2042010c21d00421b3c40740218042032c0bf85a90c5e00842d4821d02fe032c1a785c8843b1fdc065821d066605fc3a38019012600ac1158fe90996209448588611142086c185417f8042167c065859d0192204a065c0210d3a169440180210d3a1694049817f231a209c06587ff0b46112414584d3012a1d0c87c88168e4f024c2f185e71086463442040cb8196008434e85a50d9f0d3c405469d8032024c015823102fe4634482869d0fee20fc42f889f043a09ac1998f288d3b22f41a7889e8c5f222c7a588a08b9323047a588ae85170a2c01085c911ee032446885a91039172601085a51039171e0928726819700843fb80ca89db13941da91b2899700843ff85a50b3e20fc7f488408893008446985a5102505fe47d8020819722f42d2880e804321d401040c9812a023c1d584348043008406480cb005a23340bd40c9819205fc145c4e1036f032c06380950122132a0bfc9130196031c480850311ce13bc3228095012205fc3fe81b7115a05d478885c7223506de3fe808f0052006404980911e123a840cb81371d8505fe04a808f1205032601080cb005a188411940618c5e18e42c4402180c206dc010866312ed0086010880b00420a2c403834d101d021606580c71b7613fa010c0c70196141404a8091105e0a2c01080c7019602f406486cf04b213b404a80930122021477c8f45096a226c45c834d10ed02161458021018e032c05e80c90d9e09642768d91012230d40318095011e02140bf8eff1dfa3a0c765844907da037424b82c30d3a22320bfc28b02fd13b604980911e9205fc780428b8b2a208c2e441b7915a20ac0db891300c2097c130828b0fee211c2f2918b0e263f843568864836f024c3a389090b364634487409981ba2a6a030c4ed0b2a408c456809900c21d1c3b480c90eba243c0158247012206dc1a08f0c836f032c06485570ab6180c7ae409990561da403080c9121e168446e802b048e3c0c047809102c605840db87fd0132156c6c78eb30326065c749475d8ed2243c01580c9048e023c04980910eba1dac0b181611b0e06dc3fe476b9e86156c7b2476980c213b433285951fd236a43fb9013051622b2276c0610b2a13b42e480cb0192031c01080bd0d9e374c330888306a623223aece390ab638ba276c0610e8e032c85141959ff23ff204cce810329018603080991b3a02f400c859501063f8c41e89570c0d106673085351cd502662ca90231212024c2ca882b0b36243c8c68098861709ac7944099922622b404c828b869e232204cc091012622b400c8909011e00ac3fb822f108e179c42f886505f2183c16c826b23163bc474c87131fc20c2c08f819709da1ff2030c09900c21654145890f1142208c1a788c0851702642ca828b0b3620ac411889710150a2e484889f1046) (ReplayFast.packedGroup 6 0x8940b2864d009601540d4830f050607fc1378cb9031e338a137c0990c920bbc05d81af004a0a7c19d817d044a1da404c8073035e0594326804b00aa06a40e4802503fe0bbc32480bb06760c3c14185110ed6050c36690a90f3633f2112c30f02aa0c7c6478c9b192e03941608bee831f063c35b41af81761924177815902be0cec1878099053e0094178828302fa326c643876b03fe06bc0c881a719160d0468641af9b8e3b740e18c8b0286063e36690a90f3505f61298024817719340258099017605f414f8025050635ec0ff8ca3035e06440d38cf102061e6c0c78b14835f02ec17882ef035e076c0fc41af8c9a012c04c80bb02fa01cc0b4417d835e015205dcd1501ca009404c829f1af607fc03180bb04be09446d78d610c0a01bc6d38db1088a089434f91fb18220f6c1f3817d1b3d0896162808b0506435c39f826f0386072c2e581471b5611546d140bb9a2a03940128099053e35ec0ff803d050601dc35086a90da21bb411280bb1b3e10b46d18da7087e118c1ed83e702fb1b3c6d040bb8a6a36bc3028da71b620fc43d84099804a00f417780bb013203a403c869f20c60a24636817d04a6313a0bec64906760c3c0aa815f18a605f462d4289813203a405d858082fb1dac0e38142813302ec04c4101892a03ca05dc0250c96192414183db020218142e0855507f631e46f580bb1ada15e41f58dc4817709446e087470df100960be82a705120b9c074817d054e192c6c080bb05d210340128c6f18221aa43768463087a110c2208c7d183a34da012c17d054e0b9c20680e90c96193402f82310406318c0128c830c0e11143dd846318e61dcc2b0909321aa350c3b6402582fa0a9c325805f0462080c63182e70d0210dc01280e91b0202ec17882e90c0a115c6408a8b028e096462981c31d0d1036173828301d22a6a173c40d05cd16061418a9a881b0a9c0be828885cf05f404ccc7905060262153c17d0506317c06e8a9b02fa317c06e80870d060acc03186810c961924178828307b604042e086051a9235541f384451a8230742bc84371a5a1d4422982c90d5646b40e1873e82fb0a9c173840d02fa0f6c1f886cf1a7905f6055840d00e20b9c0be82a7053e34c404580bb00c61a04325864d05d216046a886050f7635542198445058a114c7fb81c318811606206807105ce05f4153808f0176012c2ca862f0c0e110c8dc8d4c881b0b9c0be82a700e6012c3268d4107ce16043028d510eba10343b885d91926015602a81368bb3192c3268ddf12e216942ec4771854e350405d817d05ce110414f8d3100c606440d381af19ce324c0818c008ebb0f9c22082a700b218be32680ad08c604dc3b98c9321aa38f22c0c2e7054e35041f3844102fa0a7c6988d550b0210b46a285cb06f618bc2314581854e0a7c6988d55058a0b9c6a083e7088205f4045808f01760ba469e803f06ee19ac6a2858100de458469645818b02115469b466ba3ca172c317c771242a106a2c0cd4d00c6075c80e42e7854e35220bec2a701d2352205dc2e905de02ec07280dd1a12229462d40bb817605f41ed8581054e34f46a486cf05cd16061ed8681051235241f384370bda3502144c3db0d0218bc21d417d85d20bbc141817d1a92229454d8c7882fb02ec025864d05060a242c0817d1a3231bc3c48191033637c4653417d8d020a0c21b817d1536316a0bec64b00be08c410181fb004a193414d875d00960a0c3c88df11536319c6318c4f058200ec03c869f0d52435c376826f0a1a118c33585c318fa02dc62b8fb1095a05f23c8c64b0c9a1a04341864905de0a0c0c881bd0f12319c631866b0ee6435486f807d04b2320463686050f760cec6418c73061e1e42335c50d08c631f421e81e1028d16063268d091a7a317c3c481910336324c1c7c05d026d0a2605d82a71a7a10b405d82a71a7a0164025864d1a8a042c03c803b192602b409b410b887e347205dc2e905de0a0c1c8803f02160a241538d4907e201e486a8773017647946a240bb854e01e434f80bb1a920a7c698804b0c9a14346a68cb3015604dc3358c9319ce0d041c7450f8ab634b2144c3910a1d042e01f8d091a4222941f88c5b021616020a3c64b0d060bc463a91ad011e360a085d1c30d5d012e3258e35028e0a240af9225028e0a240af804b101e1934325880b003600c41dd81470c920bbc144815f07b60cec187810b009603fc403480b80960bbc324828906760c3c0a3815f021a042c407880b19ea333c35b8fbd0d4a41f48fd480f81d20394690480b85de1924144833b061e051c0af810b009603fc1fa8807a3f61a7c831876b028232e43b4c51119a90a260a3810b021a33c43258e351a72012c01782e91996187c313832b048a358412881fd0511051e02582f105de0a0c03986490c9a3b841ed81470c9638d431386250ed204740ac88039a72094c65147699dba06440d38789189e317c129c76b01e5051e3258e350c921da43b591451a71012e3258e35003600bc17882e90096020c1ed81470c0a1d8c2da8c07048e201c4018252900f192c71a816102c6056c3d3c7690ed632f424a8d408ed71924326876b09321284561476b8c9619243268499094248ba3b4c0f3195e1444647474386620cea129c64b1a72367c6d88ccb1b4235841bb84950ac21e9c563822117c1051e178801b0096)) (q (ReplayFast.packedGroup 6 0x398401e90af048a47ac03b85550b0616140fd8e650d3e43548008e6d05860c7486b8c2d089a39bc739838b03c2170c3d68e5c86c337d407281c306c2398401e87b300ee397434f81e120c639cc248814286c3041473b8df501ca079473683ed027201f4739869f03c2418c3a342df820a39dc6fa80e50386034c73382bd06c2098416f830f0faa41e216fcdf504c20d8415e80e51d2e398401e82df05060a14732820b0d32171413d8e6d0aaa17546168e6e820b37d407281051cba07843ae45578f3a083e8f5808b1cc9079606985851aad04e60728497089a1dd473841058596070c6fa8089027239b42ab844f07da425c082825f0406398209cc1e7027205bc0f28089059603542f48df518a2313c4238033041e080c1058e610466097c2c3879d2002112c41f8e6e908f0b2c6fa8581020b041404481c301a6041a421c30f048915be35f873f000a380a27ac2c904b211642298e731ce239bc1fe80e909ea15ba420c0ed1ce120fe2ed838a907b16143fe482f8e7620ae4058e5e87ef0f6c1fb83d306fa39aa403c8071ccd20862aa86ef9ce20b4c732808b059e399c16b8e7700ca0adc06b80d301de1114360914d0dde41342f985cb0d1a39bc7398507095a130c72e8d17103b0d040c0481783a6019418a88172132433c86f800f0481205e004800b1bd1204e21f8441102339bc8f48e6c901f125c3b9422583aa072c72d8e5f02ae08946fa480b8a2239c2403c6051ce90f4603580f901b10c7604582c3213101fe03f831d06470564734407f9ce2056c0368441087e11147368e6f1cee02541c291e90bda19942c2807f07a10c7621e8c51189e37d40b6831f06460c74731880704b239c473a8441088a39b473b857121b9201e6fa830f016610f46288c4f02da0c8c18e8e7108820fec736807d21ba1a7c2aa904f1675200e11d902f00f91f361288e69063e398a3d8c3811a051eae734831f1cb51e9e2868e5e844b0f8c0348e6701de096c01e807b0d3e413c3d38e63057607f4317823b1cee0c3c22e84571ce639bc6a581d503a2089472d47a787c6399c077825b007a01ec353871f0d3e411c3d3855505c239dc22e84571ce639bc247888c85c3399c12d80ef057e35ac17082851cc91e9e0b88e6f08ae0b9c73b479181ee347c6fa83e304b600f43b84773829e396a2a7c50d1ce5106622d86068137080c00e8e610832026c0414419841e082c7328217018a03e473382af050a1dcc20284031cea153c20c825d133d1dce0198fc28ee303a403d44f38da2398c10180ef0f56424c36c844f00d20b9c2aa8d6b1cca35640e98e5b04920dde18f8e6885cf0f9c227876d02e20f1c1bb8e6f09e60b9c739475187b60f943a847699cee1d763468e728ea317b473647478d6e39723a1c4030439004e03386c10d7e0424009841c8e83022c768473b82c639a2390ce710da318bc355cdf51cd2058c34ec5111cbd0c462b0844f2126437c1e18013062118be07782c904aa17661f38ec68b57130c7e64581888a39c2267c0010016133a2b7c08d087e32622b4c1dd08b21412230c07d1be9105e8ee8e5a8707070c0e781d31cba396c261902685cf110417382bf088217cc2e1838306ea3ec4261840d839e39720e2c1c51cd10dde00682bf01de11040348ff685c735ac73242a7857e03bc220806907ca0a9c1bb8e0f04c237d473481631cbe07241718cf7001a3fda171c2a706ee383c1308df51cd2058c72f82571cc6072407782bf05c60a0c22080690ebe424c36c90991812022c2e186a31cc90dde1bb82611bea39a40b183611cbd0dde2ab83e508820ddc1c1c3c321260e0a1bbc3e508820ddc1c1c77321f50dde1bb8e6b0026001c15f80ef054e0b84141855707ca110486a90df0e8201ec11e85ab1bea398c298805308c239841428e650d46170c60482e78e761dbc87d42a787ca110439086ed21f50a26734826f82b60fac6fa4267888239c20e2c1591cbe0714112ccef1cb907fe0ad8e68835f15bc2b4418f880224f20bec34f139d059e1a78b52828f051c579816586b22ce20a3c353026f0d3c571410195ea0d4c1a78ae481334604514405585860af4793404b81d21f348f24025804a012c02a8c1b0132057c0ac8c0f182603cc24a8491186e310c038810081330094617805585de192402a833b009634540ab8ccb0132328c03580f3092a12446d08dab0203077408040558c3e189c02a816302b605f41984055809634540ab8054820311640a340bb997a35040808c928133012c0b0815d1a29012e177864900960c3c19d921c80ab187c313832a8097026405d80550096054c6fd807f02ca200a025c1e7013202ec02a804b0c9a059c0278137015a059434182f10d3a0acc3bc820b2336181a04cc025013201540f3817d82c20bbc324833b063e19243268ee100fe05943d3809b8136037e22d80de82cb192c2af40dfa37e1614019823280ab009430f86270c920bbc02a8c231ac21bdc19d409b880a181a02ac0bb00aa054c0ad8ca300aa0bbc0a9815b004a0ba40f386810d060b6414182531a72229414d81c118da35ec06f819b013601041c188df0d5e437c35c8d730b36099c46240bb804a02662888c3e80e70b2420b4055a43a189c30f864905de1d0a012c1af01320a7c0128d0f0a223612012c09900e6192417780bb035e009414f833b02fa) (q (ReplayFast.packedGroup 6 0x39b21e4c7fd04ce39b21e1c24b0716044c72e81cf0522398c0338089022e045405c8c51189e26e47388441087e39b4737838923d1092e125838b818e39c215bc5c305023992125ce77056e1d741bb8031140239b473482911cc6158403381131cba022405c81cf21324354849815b04de092c6fa4377889e112c40842b79cee155415b8e770d1a39cc905830580ea141215bc1131cba073c1488e6300ce02e401782811cca08041a082b70f3639a4141815b1bea16043a08251187a398215bc089017203fc38690a920b645340c0844f089612b47368fcd1cdd0a461bb838a820b15fc2c3863c81730adc0178105048a0b2c73b83c31cda0a4408280b901fe01d46288c4f061e0c0c1e485550ae617fc1828e75022e11dc72d85071ce61f6c36a915906c20f9473843c9820a0adc01782468787041401882cb107a39da1c5c02f048905160a28fbf11190e066128e5a85230adc017828105210c162be91a685c7141c73942df806608cc162c4590587142473942af8ab213d20fdc02f00ea1dcc22280c70aaa01940e981fb1cc6082c2bc8e651cea022c162911f0e7e1b643b785f30b9639bc3a8846283f7074c06381fb005601d416482af011602347328e6f059a08142298e6107a237d4128823d209e1a7c89842af8592019422280c703f6426486f831504810a461618e6483e7074c03280c703e60a1434f90d5208e418c09e80090022079473b80df1cda11043b6831d0aaa0b8a142c0c718a2313c6088e6b070201e41ed83e707fa39b473a857907a907ce0e98065018e00040038003007a04f473086d520e635748ac85550eda39b42c28e7703cb11141659098839339a40e1c1d31cb607240d1c1591cbd034612a80d08033116c03a82d107a2006401087631ce903b60458285216503ae74483c0816b304473540759ce201d42218e7303ba1a7203ace71018e03ac0768e5f00ea07cc72d407580ea398c0338e71018e02d40e182c72132437c18a8241001e41ba05ace71018e01d47318089016a39740ef81e11cb639cc248881681db39c406380751cc6070c0ed81d903ca396a063c0e901da031a075ce710d5603ac03a8105858e398a075c555034639b403a8e6301aa0a447358b811cea0964075800102090a4673880751cc6019c0e1803f1822041434f823920c61cfc04480091cba04f40ef8e5a851b1e9c739424b80f2001c1e141a39ce2068c72d81db1cbe07ce0f1854e83cb397468b82c7062a0b7a0d1ce71088201d473184951016397c39d81d91bea39740748290829b07fc6fa40eb80ea398c12c80eb1ce60ffc03e90d51a8d041603a8e6300ce070c82f80891cba077c20b40eb80ea398c0e181e31d0e396a066c0eb01ce031e72f873b1be9026e07391f480eb041403a8df506ee026a03ac0c7020a076c72f80e500c6078c7398075038601dc86a80cd23d6399418e84431ce103361bb8104818f041406980cd018e3144627803d007e39847358203048e09143328325029a1ec2082c82f020904e62bc8246820b396c0828e5f03ba39cc09c869902871a3473b41399cbe076472e807501aa034c06680c7189a080c1058e611cca0d040f981f11232272c26d81a30dd61ba433d8749051a264c7c482ae820b37d403a80e5027239dc34c820304163984732803d00ee1a9c38f8105060a201a09ccdf501ca01d40e1858103ca04e40008003007a41bc73082bf058a399c6958e64827301d40f280e5038604e403b80091ad104e6031807503860394165905e813701d4069824523d6026c7328e6d0272396c24a814303c239741a089d082871cec72f850b1ce504e673281df03c639747398341091e274203ac82f0386034c6fa80751aae35ac1258e610716399418787cd1cee022c1628e5b027239c472f881301d2076468b906e80eb1adc73a85731cee01d472d81e30eb901d635b8e750ae639dc2bc8e6d089e37d41e480751ce607740a143c98d6e39d406982450406398473483c90b660cea1e4cdf51cd2096c7338369028704e472f40759cda125c73b855503860c3c0a186d522b20d841e48075001a0044165906e8d6f37d40e180d318a2313c3a3825f04c239cc7308e691cce3a5c6ab831f06360c3c1908e5b020a397c0ec8d531cba345c14d86b7231a39943668341209a35fc0c0868d1cde12b46bc8e768e8f078c0ee8e5b020a397a34cc0d3048e15cc73a91bf1cda0914187855503860fa40a58e5b092a050c36a915904ce0f1a1c5ce6104be096c4034361892e0f1a0f2c30f23d63994162808b01a609141018e61003a092c0e180c103ca020c04d83db1cda113c24a88410b3907966fa81050f3a39d422785791cd904e60828e751bea03940e180d300c604e41878e9723d6092c7308e650af215cc7368e77089e0c7486a91fb07ce39c209cc1051cea37d407280d518a2313c09c8e6104b6399c73486051cee0794736857911d107960e182cb089e079424b8e7303c2397468b82df811241ba0f2ce8919d2022c0068e65079215546b54139820a39d46fa80e501a6080c6cc8d571cda15542b98e77089e0f846858e6a820b37d407280d3020a39dc16f836104be398474b8d5d03ca0c3c2aa8e6d07da04e473981e11cba1adc36a8fbd22b21a9403c80070eda39c21b0c2df020a39dc6fa80e503860354069806318a2313c1b0830f06aa) (ReplayFast.packedGroup 6 0x3fc68840b38166398c0098e5b039a022400c8e6d017203fc1c58e7108820c5483740b3805e02cc05a80cd1806399a05ac16f016602d4017814d020902d600c8e6d0026008c014802f00ea10f4227844d1cee39cc16b824d01b20c0c08e84771f8d02ce1c580b31cea15b42b980b5003239b473b844f020b004c72d8089039a03fc05c906e816b00647368e77089e004c72d81cd0112019405c80ff006200bc03a830f022e399c066824523d6453406b8e65209a0d040c084ad0bb647fc7378d7f05c502ce00c8e6d04ce004c00c816f0b2a02cc16b838b0afa396c0e680891cda019405c80ff0062006c0118029005e01d46288c4f13723ef408987db1ce61174283847715f20912059d1af00c2162431b811c803302cc0098e5b00320c547314019820a37d408c80b501660c3c0098e5b00ca00bc2bc86b123d639d47338e65019a09840e980191ab20d3438f82e4820b02d42aa80b3061e004c72d802f0e76397c0e38104823302dc05a855501660c3c0098e5b005e041618a8e630dde091205ac0310466004c72d80b901fe10f422c84531ce639bc73881d5011a031c68880131cb611642488e72816702cc22c8e730026396c21e81d51ce2031c07f80b908a639bc046906e816700c47e183db02323ef4352882f1bea02cc73180b51cce39c40668c1123fa39ac068cd271ce902d60178105059e0502059c82f1bea04647de86a50da640a41ed80b901a202d473380b3020902d61ed80b90236096473a8401016a39c208dc11b00f5034612a80d10237001411d41198026396c08c81d5060a39ca08cc0131cb603fc09e41158b0a1832082c0131cb6019405c8031020a0b3c1668e631cca074c045811507164262082c0131cb602e407f8031004600a403a8c51189e03641e880db01f639c46fa8e5f038e04f48378fbd011200043528e5d00f2046408d83db07fa1e8473a40198116004c72d80b901fe00bc0e981051cce006473182cf022e41bc0a0c5811cee16141234117859e044e01788428033044c0098e5b062a08040828e6703a6022c03280b9006200a408a870b213209cc2e185ef1cee0b4400c86031bea15c473a8463206504160098e5b03a6022c03280b90062045c73781051cc60c540898115213210fc7384105820a044e22c845b0ed104166278c510226397408c811b020a0f0a08bc1131cba046c08c803118a2313c22981170622398a08bc453022639740098e5b03a6022c03280b901fe00c41008315022a1c2c39e909904e608641ae85c305ba16ac35c8e730dfa13ec7de8140822b437c3e98d72822703fc0098e5b03a6044c0c080b9011612b408b81151cc60c541368e73006208cc2aa8d730dfa15a48c48c211cbd045e22c84531ce612d473741158172004c72d81d300ca09a408a8d590db200c408b8e77078615542bf8d1b1cde172c2f9414d861e092208ac031087a045408bc5850465045621e8e770896236473741138026396c0e9808b00ca02e482d89b90226398c21e8031046616142c08e7682271b7c0c5904b0db6437c10083150f3608ec16e86ba802700c40d18e7702260f9400981a31cee0b4473382d71cc6045406680b91cd2056c6fa826f02b201f419e8e5e822b09540a641138026068c73b82d71cc60b54732820105a2399c06680d70226397408b8115017231446278555071206bc7368e7504ae12c40bc823c83470a4400981131cba022408b81150172314462782891cce0b341678e651cc60adc37c81a30aaa3b240ff8df504b239d41bb85751cd90dde7318067089e0e2c8a641a3856e004c1448e67059e398c03381131cba0a4404480b906ee45340ff8e691bea03940d143c3806208ca15bc1131cba004c1448e67059a39941a082cf1cc6080414880d7017203fc01890a9209a09cc0c085c30b9612b48ff8e6e8513004c06b8117022a00c46288c4f0512398c15b8e6d0623041411942b78512398c06681ff1bea113c0178115022e0adc73481131cba0a4404480b9005e0c7c124855504de425a15bcc51189e098473a8e69063e09242bb91f88513004c061801b0512095439082571bea39b43b28e748513160403380cd0522044c72e80890172447c38f82891bea1cec3cb8e5e85130a4403381131cba022405c90990026035c01882b71cda0a2418842b784663f0c2aa83db19310a46089840c849739bc2aa91e880270a4473180670226397404480b901fe00bc0e7824b07160f0c82d8013087a116c22e84570d8239b47398e6f021212d46bf837b06820adc20e40138786416c125838b022639740e782911cc6022408b8115017200a4017807518a2313c1e48555071206bc7368e7508c612c473282810a0a170c2ea8e731cde113425a80128963073c05c80ff006208041a087411d92060422386f9095a39bc85491ff0b8609ca231c07504ae096473383d11be90f261e1905b04960e2c0898e5d039e0a4473180ff006200bc1e484b109ea39bc23182811f623994256881c89eb00c412584b10ffa39b41c581131cba022405c81cf0522398c03383c90d8204241bd860300ea170c2bd841c8963092c1c581131cba022405c81cf0522398c0338031022e0f2436081090786416c07f802f1ce612c473784b51afe0d0473282810b8610741bd83e48963397423191db23fd118e03385c30baa12c473243e58ffa)))) (q (q (ReplayFast.packedGroup 6 0x80c38f84b3045d04264178df50d3e411c17340c780f639b403082d9105e37d403a8d571cc200f412d81390d4e1c7c170824701da2bda03dc579021101864178df51cce018473a814100f6398c2bc810480f739c4733814100e201d40bc807b088a10fc73b8e6f05a2025406c407b9cce01ec0a18e65058239c4063882f1bea018c0e4808b2132437c6b9830f002601d40a6417982863994160882f1bea39c40638e67028201ec031843d08b2114c22d8e731cde39dc0eb85cb01160d9a0a1c82f1bea050c73482511cc239c4733814100e201d48d6817908b20da414641439ce2031c733814100e201ec03a818b235a050c21e845908a6116c7308e731cde39dc0fe808d0592075c35f418b9cd239c40638e67028201c403d80611cea20bc6fa806300ea399404582c11d92437c814818f0316036421e8459223e068e0eb8e728317399404a8825031639ba0c7ce650116031c4178df500c60b4473b81c303c9062e2b585710bc239dc2e58826828739c4733814100e2018473a882f1bea01d48d68d0708a639ac737803f00950506736807b105e37d473880c707ce11040a081431cdd060618781c51cb5053618a87728283053403a809523ee398c736882f1bea018473a86051cee39c4164814104a239846288c4f03021a1c1528a39045906064178df50882031c03d842b07c239aa0bcc2cd1bb90536736807b087a39c40a68e6f08aa0b0a0a6c82f1bea0f9c06381438eae05c20a0c82f1bea031c2ec413987ce1dc2025c3f1009501ee73880611cea181473b807b1cc61584736807100ea04e416291ac8273031c0308e750c0a39dc03d8e630ac239b42aa814119a239bc4178df51cca04e48068e6a8273112c09c414180c239d43028e77080239c473582c500ea01c48d68e650aaa47a47388445018e20bc6fa8e6f02730de42e5841b0ece4354608407b8aaa04e2030c82f1bea01842aa807b029904e641781051be901ee030802100ea15642ad8e771cda0b443e0406180c220bc6fa806f1cc60964036838b058e02ca030c021105e37d4009807518a2313c030825904be398c7308e6923ee0d541018321087a0c6c1c587b11cd601ec1f08e6c80f7114c21a4061827239dc4178df500ea01847318143235a39941c58ec9209e1a7c03e882f07fe37d2030c141027239dc010859500ea47dc0bc8e6d00c239c44178df507da00840098c51189e031c03d8e6106aa080c33287b11cd6046401f91590d521dc20bcc43d00260f3c7388179006e3ee412181fa82f320bc6fa8e7107fa031c68e8770828320bc6fa8141029b0414731407b905e37d41f6803d087a004c03a8c2d00f639bc34f8455208e39cc1e383610f56203a0a0c1391cee20bc6fa80750592050c8d68e6507163b24827869f029a39b42278140829b20bc6fa83f7105e11820a1c2c9105e37d421e838b02820abc736414187da1a6a09cc021105e37d403a82d11ce2036406383fd08b6115c7368e6f02e245643548141028630b401e8e611aba04e47314143905e37d412c825f1cc635747304141804239c44178df508ae39bc22d8e6d02e24564354845d1ce60ff406381391cc6160c03c882f1bea004c6288c4f000600fc01e8e6b1cc20d5410187b1061e0c941c04139905e37d412c807c823710142bc8cf307ad046622083dd0f8502c67368e63057601a4063843d0da239dc22b845d1cde39cc046837b07c602c484c9093091e0f02058c1cb1cbe1cec2478df501622232076c2d91cee11747398069018e10f4101820b1cc2399415c822501d9045e73380cd08b6114c73b8e6f048e080c1058e611cca097438d410985be04e2083c45904660fec063803306ea0e14737843f1ad62e8c732866b1ced04167288e71017339a4187831f06420c6c0f98e5a816b095406690d500f902ce72d81d3082d008e290855080330df40c74013803239b41338e710026045c72f401380460e2c00c8e6d0e760f8c6fa801301634564354807c8027006473683e3021239dc0588e7300461cec6fa80131cb602e403280b5020e0e2c08287df111a0e0c7374023821239dc0598e63016239cc0118029022e397c39d91b91bea09547334117820e042473b8105071602d40098e5b017203fc0e38d10821302d40098e5b0166398c1c580b9003204247364107816a02cc73180191cda004c72d80b90716041c73b81098ac2205a083c0b50166398c0098e5b017203fc16a8e6503a60c5434b40b5803239b400984951cb502ce0588e73016a0b4c73282d71cee022c05c82cf1cce03340098e5b00ca074c36081090166035c03a84fe816702cc72e80191cda12b426187931cdd02d605a882f1be902d60098e5b071602e407f802f016a074c083411388aa215205ac0b11ce602cc72e8075011a248c73740b18716006473680ff0026396c05a87db20e602c473181d5092e019405c90cf063a39941698105028502d60588e63061e004c72d81d5005e092441082448163006473681131cee15840098e5b092e02e405a80b1102d02d61c580b48227044c73380131cb6075400c8e6d092e02e407f82d107163444082c02f0116023473281051cdd044e0098e5b03aa00647368497017203fc06681171cee34440178112822f00643908e6c8227022c0468e651cde0b54082c5d5050102d60098e5b0172075400c8e6d092e) (ReplayFast.packedGroup 6 0x16bc411419d824a13740ce41c39ece3a941438f6a835f138421183a50871068e28d85eb0ac9063e29080cf03170eac65a418989ca120a073c9971436062451582f7023e20dc41c818b0e521c8c43f86fb0e5e063c2ca85b90b66296452d82210a2e08e432e826504c6438c2b38319057a039c22781d306a641b20c7d0c5031228ac1a98a488317286c0c49083145506260c08ff3149106061a78a3a82f31114799417389b624aa0b8c641220505361ac8a46808b01141cc86b50139051632386bd0cf61bd438b922b0a75050e009863723cd05060f18504827b0d6c2ef413988821dd208cc63906060c041d0411785f23b3208ac46f084e22fc244400f8a42004c0118881040a015c151800e821315cc85741078756154a082c3871f8503f60178033193a0eea076c43b09c247fc21a40db866635c2068c3472411033608681d90311031e7bd8aee817f00cc13c827f05aa245a03dc22100f60c3205ec52f002502e614c853a816f1e3c7fc88a90a7502d611082f9218102c627287dc80ff17e4570407d8bea401a03dc8490a7d01de316863b065501d6323834480e30bbc1b5406f87523ae2036c3af090e18dc65a40618bd21322025c6c7024d00fe10490b6807b3d2c0674013884e177a007c0af01863f4c13d400989b621ca003c4d9219500167ed82f4800744ec2748fdb114900064158001000a03ec15e8e66800300041338e6d016e001c72d800501b6031406180bd105e37d42c08e711cee10fc0018e6f1cc60e14743846311f239d2001c2671cda20bc6fa8443088a39cc73b8585020d00060038e5b000a036c062882f1bea018c0e980011cce39c40048e63062a3a1c12c8bef1cea000c7304009800e396c4178df5000a000473380fb1cbe00241aa8e610aae20bc6fa83551cc200f40028105000e396c73881d301b6018c12f86b123d639d41068e650aee0c7486a8284800300244178df50002096c12a803f1cc2080c7314001800a036c4178df5000e396c0e980011d0e398a000c009105e37d4000803d1cc2080c002800b81860912000c0071cb6074c4178df500c6001406d905f0012001c72d80050186022c000800b1cca003c7308205007e004c34f904f00963a5c731404b862a08ea01fc005018620bc6fa8255048a398a009c00501b620bc03b8df4801f00240038e5b105e37d412d800f1cc60c54402400f841e00260078e63009601847358e710026022c732820b011a39bc00280bf1d6a3984004830f000e396c0e980db105e37d401f8e67027a40c48fa406180960024000830f000e396c0e9800501b620bc6fa8e7107e235a403c404b800e396c0e9800501b6030c4178df500c61cfc84c869f212639c401f804b1cce39ac03d8c1904b639d47308d991aae39b42aa81188097001c72d81d3105e37d4031800501b61cfc34f80c5017e02f40098c51189e00fc73380fd1cd20c6c190804b1cc200f412d879102e639b41fe80d08097080c3d8403f905e02e46fa400f861e001c72d81d3000a036c062882f1bea018c7438bef04b209547308e751cce39c4001c03f0e7e4264837869f21be000c0078c1100f2090473583e70aaa2e04736403f800a39c40038e5b01b620bc6fa808b0012399409e8d071f7a39ac3528c10800f001c73840378942129c5c24007806e001c7334037800a03ec34e4007905e001416c832301f9001601b8e6d007e001422c81a2800b00fc00281d31cb5001673880371cda01840038e63057620bc6fa8255002601d40a7830f00da1a7c827823b047e00142aa91e90fae39bc0258e6a80db39c401b8e6d105e37d403080071cc60954066807b00fa39ac1ed88a2807f39c403680371cda01840038e63057620bc6fa8255019a01bc735803f07e205cc267808d049501be0588e65012601b401b8e6d00e201840038e63057620bc6fa8255019a018c03a837d00de42640468e6f08a6036416a8e7700fe155426780b387b617b203fc0371cda02347378453000e398c5c0887b0ab239d2037c0371cda01fc7e1807f006e39b42298e6f011a0f542aa806e816339c403680371cda01840038e63057620bc6fa8255019a018c04582010e82356484c85552096435403d8e6b06fa01fc6688dad1cde39dc2e5901f069e09ca03fc82f1bea01840038e6307b602d203dc03f07e21dc2037c06d00c2001c73182bb105e37d412a80cd00c615ba036c061000e398c15d80cd105e37d412a80b3002601d403f814e806f39c41de8061000e398c15d882f1bea095406680750c5e02c41f384411cee00dc732809305aa03640368e5b03a61f9c03189c0806f001c7318201011611044178df507ce018415d8255019a018c4e0882f1bea0f9c03080071cc60aec12a80cd1006074c0c0400780c2001c16b90ee800f39c4037806105b220bc6fa8075000e39d4010826107fa036401b81171cda0a9c73b80ed08ba115c1268e731cde0c3c0eb87ab092e0514446800322b21aa409c40379cea018416c8037022a39b201bc555105e37d41fe8061019a0a9c73b84571cde05c48ac86a923f9001e030882f1bea01d46288c4f00f639b422080c70aaa15cc2bb856d1cee0afc084800704b6398473484f31d2e0c7c2f9831b1cb6170c346863d03a639cc3cf8e6f08aa13048224007819a20bc6fa8139006e001c01f803d0eda39ac730875f0a92)) (q (ReplayFast.packedGroup 6 0x129c2508bc30b3e27d208cc33302960c9a040c57502320202194c0af2276460a08cc18b0c5616541d5810700420464208800b0651160e3fe86068b033c0c02b91e9086915fe1da8cdb241915f67ec860681db03b482a84348847154c1d284228af718b419845758102199c77083e5804216541d383b504063f441e5c5250511020604083e509420f2a1f2c4a107c912d61a4907487cb280c2cf8be08797199c2cb87f083df07bc1b6424b84960f9412584b513d9084e10985dc873f15d44e641ff88de137c45f41f3a11626c2060c0c1219904161a381fe8103041424580210b2a40142fd8081029607cc7ee8409238a0e7c90382430afa15e2040c105091640142fd85fd0042165406c8081075210420f9c3cb01be486431d81f3085515e63268417088d15de2fa860686531bdc194448b894e0cb42d28f82865b12844fa4105820a18ec802832d091606241be90b8820b40142fd832d0cca0414245c32d00421654245915f048614a627283b7090a120c1d18288876f139423883b7082d122e01084e50a510ede14483b7091514a62958528899b14140f084cc8adb07a44a9452f89ce18dc1128484820b19342f68047020914a631b8529051212121c0c2ad07020ac2196c56d0a5e169419645758b4627522b7c025207115b62d485a3095227e20c6c10d03190b9e26b82e6823b061408e456b8bce1c222b3c4d508d21dec888455f85e22d342acc359160d13ce33a8ff085e313cc1ac82f08aaf0d1c65b432d865a2ea22a7c63306e914be25389e88a0f0a0455744ff8bc63c72279cb0109e62b6a123c4ef048d13ee8f5907e89eb049471144f394fe0a044dd440d82fe2bac0bf8359166109fe2068c148423084413f44cf8c86362a264c34706e9130626d8170896b167c5dc44b38bc62efa258c391023e122a244c4db128911d626d895288e70be4131446188c226aa231cffd0fde085c08f845288c3088c4cb445399ca40646f042db86960b6a1c5c4a117610c9631b863b0649005e00b838a8127005c04943c3802e0f0a103c017040d0a2600b8288844b005c112420d802e083209ec0170279046600b811881fb005c07e444f802e36f203fc01700fd111e00b8af8888b005c63d429d802e0a72176c01705d910f600b914e8873005c89e442b802e450a211c0171939107600b8fde8837005c7d740d9802e036201ac0170069105e00b8472881b17b42c94401869243b21fec2210a2e0bdc8218f4087ef149c8da43f186920fb627491ca87cb16942cb89ee87c30d6c31e43d389be32c21adc01706b50186134806085e312845a142e987460622028c017015a378417482f109d233940df80512266108420f9197005e46621e8c24321d10f3e1278c228763137c65d431585ee0c521ccc51700f50e1e72b863719410cf619e838717ee169c5de43878b42166c5dd433d93e628442cc8a128463466c2e04203876a1394700411b894e2872075ccc90b9d013e027808280a30244776400b80a2080c1c38083018603146ab800b0236228c1d8400b80a2080c1c380830186355c00585cd046208ac078833d2349002e02883870106030c6ab820300160e6402883870106030c6ab8203233d00362ce800d01d50f26043808d1d150e2e2398488870f0e1c1c582030762080c1d043878b760e1a1e3c46d170d0f0e33b863d08ee11d401a43b180a208c428f91ec8743300c5d1860c8733080c6eb8230871b01045b2438b840601441d5823087130144118438780a2157a182c5bd06090e0e6f8838f0aa10e0602b823086ef14bc13a85da823b11dc08e409381263aea191c51704420c8a1bac64d0fa1002e005808286cf117430543619392129c4de435d84e6485c44640b98bce0b7410f80b886ab10dc4768432868b43fc53a85e517f10cf67f485ad054a183a192c1050b250c8e2cd853e8643483431b8caa863b17a4143431b83c240ea18ac6551c450c463208eb0860b0eac59e42f58ca2167c334419d82ea04940ce42e782ea43cc88842e594f625040928adc85c7017c2a487ba85c31a241a7835912850b7e1a9834f14f50b4e26d89608593277c1108b88858f0d3c44a42c585f20b0e110826c8583136444842bd97460cc215dcb8b0bd62e320cec6e503390ade0fe895f024a2d5a157c5d70c790a9e5b0835916390a665b18359163d0a465b4828d86b22c92144c12d026600d20d1c65703450a1e32c9048850b17948c542818b4a484a13dc4dd18d509ce2238df28073037401c41b985de06e20d2c3331f5103360d280cc84df021c74241df83be409a035c06b237909b62f1870084cf137466642638bca4392130c5e71d35097e1a3838c84bb138479e425989aa35da12bc3012139092e2d18fba848f13c45d642418bda10da11fc6410c8e2b42103c05b040d08f60e68600847716341e9422f845e0fac1f183df1c9508be11783f507de3932117cf7707f6391a112c135025e36f20fec1fd0be10866801862d1fc508562de83ab1fa2083e315866c841b0ed41d38fd10c6e149469f8c7f1f69082e6068330841316e441142058bce3edc72c41fd83fa2b220ffc2ef22ba0e320fec4a1093e2b5c8788ab683f70d2490440db8692036a0f9c1330762121a0f2c243042907661cf848283af135c0ba87ce8397190477341c98cc23ffa0e3c51721c501c61a38070838b) (q (ReplayFast.packedGroup 6 0x1dd4365877b0d9a42b23bdd12d0f7e1e3c49d858708de1e4c38d81148eeb179c3c887750ef635ba3c8c5e70f2228523cbc46f0f27395c65085e9226d1e463bd8d6f06b2285a3bdc53106b2290a3bac64f1322285405a8a26838f17a40e34751882620ca258c4ab02f10afe15f84b1062114de092830d0a6e3b62308c527088d0afe32082bf0c22362a37ec9af143e3964563431985ee1fbc18c811f17bd14ae28b8750838f166c0e341e58a560792238c64d0df90ba623882e887fb191c1fe40038d8a000a0fbc1f706e113fe62e85e909fd1dce8078e788ee3020489690770f7d0fde2f683f68b9f165c4d984811389150e4cf85971341046e65b81fc816f02dc08d84a70bfe44644cc40b78a8633842e7912d0f7e446405b847d14c9046e10f822102351a8e2f491e08aff2a541a78aa2825f18dc0978d3e896b17ac28d857e826b139c00d813522710c0627384b483cb0c040f243258cca1a8c13e895b0422035c192436786ce14123b7c4e30cee172a0b6c4ab218d05a60b6816903b6053a3b6cf13019d05f60be89de8ed345dc89147678b2a318419343e18cea0f823b2c4d913311d7e0ae840e84ff149c13f475d8b6a18323abcb5909322d823a8c65d0472166c8e68e588e93104c4e9474794ce12645364741843e1ba239fc11f002d197e7be8bd287a70f4c58e865b16590f4e32e865f17cd005e1e980168e7b2fa424c8bd889eb13d426b84dd13ed1cee0ba8ef68e5f0cb4503849913fd1c862ca8b3d064d1c7e26d898c8ddf1bbc5fc471b8a2a32121e3c3c708651c3613481428e171364599445f87524702210c42108bd1c0608880c7093a2ba2126c0d704991bf62728cb68df734bc30346f9893625f237bc16b11951bbe5b7826b14e91a6633b8fec8a5b14b405f8698818f031c1ac8f7b1669135626a8bcd09ae25f2088c111069e0d4c56e46e98c863f2235fc5730bb51a6e2788be88d3310942ef46558cfa481c21d465399a236b4654465180620eea27dc5f5240a13ec8c643f78bea0fda1f3ce311ea60f9c7ab40958bb6177404a835a8c5f17b429e450187ea0fac7b740eb81d6231227cc54b09f20f7428045fd9daa38fa2bfc26b18c9135626e84d513090c260ba8312802f255427683b509ca464421d8057002e0c2405780c523fe3f5a27ac92109aa247a244c62f1709118e328865317290d8633c88ef20d6104c895422b830a00d2080c1010456128458d422b86c2118c0808667091216a41158e4086c3118c33c81010cce122434b85fd0ff20d82244c4ab09a6136c27a894b19ae122227ad0e11efd118e23181010c05118e08084631efe16ec2bf446382020c9c25081cb0bc62c5a1a6c4d90d310406080834d03fa195419386690f7e3fe434d8a53216e279a15fc66922420afa1a6c65502020c9c27a81fd05ee388c35f86c308c604941a68b5688c7040423186bf0d86129c4bd44f5820207f423186bf0d860bdc32a832709ea25aa35fc10103fa0bdc2318655064e19a471187bf1ff21ba437781250d7d1bbe4c38655064e19a43df8ff90dbe07f2374c655064e07f417b8e23023e01bc372c6670956157a36fc6bd124913d627a8b8c8d3b03c415a447f8c2e11fa231c1010caa0c9c34e86690f7e1f247fc871d08c607f236dc955076a0c2411480168d3b04042508b968a73146429c869d11891b6628d85eb21c51b5611580ce8d77136450e422b8316041c2928ee90d7608aa369c0f1180e0ad235cc6550cd21efc7fc87ef023e1ae46b7410186a60402368c4d915251b3626d89148d8f136c49b46c389da0c241db920c878f47a420542ffa1a60f1a080cf81006e0c9c80183e508ca16d417f86c302011b06113855085ff0bdc17f469b8d8242dc34d46c1869a276235fcbd113fa1af61108ffc8d773e2c06746b9842e25521c6cffd071a1fba083c5bb020d04be09a812f08891ade01286868d6b265407a821f14311aae13585eb21d50bfe17f8a8e8d3b085c1c8869c8d4f179481f438d842e047c4aa433d8c8e473a028c34b00a1092e125833c8273038c1c640fd805603f2072c0e502710f4629583d08b33148c2cc43c981120f2215fc6430d2902d62d280b482f30afc0bc40fd803a03f208ac4e102291a9652a9148841b13b4106469d85b6445c897469b869a291204cc1470bce026234cc4db12f51a5e26c8b0c8d131364531466b94c213645e5826b0c7b134c5a8462f89ba25921e3c3c71709075e23684f703ad180e25384a11611180608f83b08bff129c81a45fd894e2a022f9c4d909b625e2144c1f11da5076624281d9051117c62cb81008bdf129c7f545e189b22e222ecc4ef203515f677490c90315122e24589d50b2e275a245c5a50b3e2daa1cfc4e5075243e421d91e921610c9e2ca839f09160c9c2be90f88b9f129c560432789160c9a194c0570651172e3258fda8b53136426d89468aeb15d451885e3146915d62f285e71651122e1cf8f4b073e165424583e5875243e466b8574873f16a41f2839e8b5f07fc66145a9810216a42538afb06b22d022d4c4a90b5202042d740758bca01d22d7c9bd0b570d644e7439f81020bc42d4839f06b202044dd85a3138516761da85528b330e947e8458d814a10da2c4c51f1ba60df485d458789b2136c49c458591de13ac8f745759f9a1022196c4a706591046290818a864f) (ReplayFast.packedGroup 6 0x8a45d7827f0bd217d45d983d1176a193c19383e10cd2085c3df87a321d609a40dc8b7907870d3c5a143a384522ebc1d18afd06a62de409881c917690e8e1d189ea8773020488c43a394ae2abc1148baf0bce1fe47c38bb4845316b4557839f0cca147c32588cf0746295c2a691a31fa208a41c8881907722e9c1e18bad1686159c08f812512de33940fa834f16f10e8e1cf828300bd09fe1d19205231a17b413f85ad20fe375c8f5427f84fe0e8c29392050bda3d1a1d1c3a313d50f865d985190bc60f821d1caaf07462ebc5d985190bc608841f083d117690f861938ee487a33e1c1cf43a3873e199428f85ad1fd2162c10b82350c1a3fec16c8bb5064e1c0a1cfcafd06b22d0a13fc9eb176a2ebc2838b4284af190c3238ab281ef03dc6024225a3562a7a0a6c14d146d07962dd81e50aa2301c30541e58b9a182a07ac48b01ea2a9c10d8a50823b298c8298abe814f1e7c05381e50cca04720f2c13102010476053864d03ca19dc23781fb1b7631fc080811d04ae111a08ec1e51b76029c0fd810108de31fc31c844f044a04720f2c55503ca145429784e723661fac1c8834b0e4e09fc2674257874642120f2c4e723be079463f80a70132095c1cf43778bee118212bc64d0066095c121804723fe3f342fd859283cb029c273864d0a6218cc31d8fa123be026420b8243064a43e40f243259af22d7a0f2cfa109ce477c20b86330c9a44cc192822d03c909fe27f91190ff21ffa053c0990a4e05ec2fa9205231a395c21283d1014e1a4c1bb85b504fd0dde3268c7f07c1029e293867506ee029a1e8d205084a149c2fa8e5702f619d42e483d1014f0d2c053857884ff18b413f479f810202623cdc3270395181e6d686068f031364589475b8c8e1d6a351c7bf0f7a1dfc7c286a28ef715c4697465180361942360c6630cdd04be1d7812f1fa1108e8d180350452108a292c5250d811d3633b84e11f4d16065de849b17ad0f2e278874c874f30f4222406b8b76192c7a583ab020e062c2cc8c3d0c6e18c4315844500d61602036c5bb23a601b41d383ca80070c841da800308751dce2708427030d162628d8c6480bf199484085ad1fd2162402f91e28e9b196483587e5208112d62f284b48e83148472b46bf8a4e1a4c35f470f89d242f21dcc3a5077210aa380c46d1f291b9603f86068dbf0be432c84db02ea11b469187250bd21e043c2874d0e32145462c46cb97ae04944c546b5a1ee0f1a308c4db124d17e626c8bd88b9319948c686930b910d562f383548bef088410f8a1a8be3134c88445cf869647422d7c22121b5169624c84a513d5168e26c817c8b1b07f4110858c8b2f13642d1821f0b2d168e3b282210d7507ce0f9908b043e28822cbc223135916360fe8223134515fe0ba8ad08427036403f8f2d042502a61d680a9110107be1a481ee8a87136456145338bce088c37445139d4e2b0a281c17516990a7627284328127328472b801323ce03040f08092823b052408e41839cae479c65085f70bf2060c060829c89ff134c42d44c78c8631da1aac22306a905ce26c81728963136c26984a112fd0d5632183548873136421c43f787ee4812245c5310d690f8633a8610876f03c421d438b89560e2a09ac217023e0142053c0a7026902de03f8c5c813304c404c81e9020219d429880b7015a0d2c6f0848b22b902de0128f9e81330edc29886e503d24384098853107c2026405b43e1826244b43df81010a4e17d472b81310a6202641f0448b89d202a4785443989a62e1a1f0c4ff14c2446455e413182620ede19385a50b2e168c29882f100fa122c1ac89c4873f0ba421c43558d2a427c37443019f5a4022098c35503d20d241ba8f9b008e04c4180842d090d0d5e20b83e0865b0cb43fc85fe86ab07a40fa8ed306a902de3278d29016d04fe28190fd027d0d5688091190bfd0c260198f2e85c3179c3a0425982ea096215fc347098d076627283b703b107a60f485a30a620bc4184810100fa0c242f881e986120e7c16f83550612193c89687bf0f7a1f1c3718f850e1e0afc89a82e109b60d3c0f48c4b1e620d4c1ab868d0a26219c25842bfa25a1efc32783090c861d8415f82e10a860c546b782f7023e14cc8db8465136d150e89687bf0efe2bc456c8725018d0b7e16f8a7c89eb12842bf439f8612040421385af06ab0c24333870086130c242ca91c906120c9c2d185950a620d54178807d073d0d5618484f506120c9c2ca842709c2183c179835489eb0c9c2d285950a6215dc2a184f50b9d0afe27282be898f13842138de50c4a188c2638c391cae07842c6807e8aeb24ec27fc6430d950c2689683090aea0d1c27f87c48d9b0d1c27fc2ef09fd0c2636681fd0dbe15d489687bf1ff20c2435e835913b10c261a384a7162203441ba8ae706122c8a36fc6cd129a07f489687bf1ff21b7a2bac6cd0ee644b43df86430ef640fc29883590ae91dee89687bf0c861dd452285e3207d1dd689687bf0c86179c81f47738d9a44b43df878f0a62245446281fd223224ba351ce790d4620ca366c6cd068e1dd433a8375225a1efc7fc877b0ee61af41ac89cf23b224623b9c2ef225a1ef47c287730f351e763de8f850ee51e6e2538b0a8ef70d1c3ba82ef225a1ef47c2877b0ee61e461ac8a968ef71dcc54247759bca189431187928d9b44b43df86430a62))))) (q (q (q (ReplayFast.packedGroup 6 0xa0c10d80bf045a05cc00381bf000e00240c7832682e704ec14180bf045a00241a484d107e21f740b991510cd63ba41d18428817f2af409d821b00120d2414184d1038a001c1f887dd0cd634cc05f827d01ae45a20e2cabd0276086c17390e70ece06fe7ba820082e716f43db413b82e60714003813b001206fc16a82e721cd071600481c5027606fc26881b706660d240f7836b05da107c89941c5837e04ec268822b038a06dc15f422b827600240df82d502e6001c09890e6838b05cc09d81c502621e041ac82b2838b04ec00481bf05aa05cc1608697064e07120e8c4d916a507160b9813b001206fc16a82c103ea339408f831509b22afa0dfca610cee00240b9822b027613443b286bb10de172c344417382e604ec3248009069207420b9c13b09a23e9c02382ef00e23c5c7968335003e48020b3c1bf04d23e4a09dc173230e05cc09d8167038a0b1a173c67905cd0b1e33c82e700120d2c2688677058e19e485685fe85cf2af43fc85f0858f085c35b8de082cf13640b342c189b22f4a0e2c1c5230d0ace26c8b58838b00242688327038a10e40568427086d07160408009035e02641a986968277071409d422b89b2299a113c18508ee479a0b3c009035e059c2f0420989b22bb20f6c3530e1505ce324800909a205cc0e888d70cee07b4100c4d90c7907b600484d111ae19dc1a7843883a3002434c8a6082e705cc004834b038b0d3c8be417380120d2c09dc4d91479002600485a906b22252039c4d10cf216148eb400992ea05cc3fa867709a201cc3ee80090276161a0b9c9750cee13440398dca827721bc1854073912a0d3c03940a18f2a1c5c85f830d05fa1c7482c84d9138d01ce05082c1068e01cc44a830b05f205cc2f990bf0e521c5c37a87c91cb20bd43fa82090011028616382c1068e01cc44a817301421fd40e2800901023dd410d830a8143225417c817312ea088c1dc86ad00121ca441186f506161654438826307223f4c1a640738692161a033c4d91541010e02185990cee19d482b8046808719f409d80430a923eca021c67502763b8c0d7867f0cee18c4141855107560e9436991f307b21054033916d079a14f40218f710142152c2ae81d100e504ee318867f027645bc159413b8cfa152421d81af227619f42a48631050610cc113813b03da19dc33a8fcd211e104c8f9842908a2152c31a9067082a11041008341039e0cba113c1af044d04ee09d800b0ab9089e89d900e83db062c07841af8c960d2c05681af1f3e1c3c06a8654835f449c05684e9069607b4774890323be08ac0df8051044e06bc22b8ffb0da908ae65983a509d2477c09582d7084506be18081af04550b5616a82d78b721b5216ac2d505de0eca16ad1271eda0b548e342bd869632da0cec30708264232009c01316e5066623787728027004c59f400389ca000a0b7c5bb2391050e067812f8b7604ba06dc34708e102f6383847e80272dcc00983591659004e06d81990cea262c5b98ad500260d1c05e8bf106ea2f5c3658469033a142c17340bd8026066448782be80272dcc56a82d717ee06644c58a77222a179c00982690d263cac0b7817517e2479c316863b1ec1004e0cc82f117e202f40a18013084e303431c862b057a1772178cb731316135c38442d78332262c5b98ad509b62f9c16b83ab076a160216bc98b0046003c10b8bf10d5a05d423687231e561df41348749097d06664c58ad517f606647af8a7683332dcc2f2826b0332086c50941998e123cac356819906a109c65748099028d093e2b982d71aad091625684fc83cb3cec7b5828f1d4903ae1168d510063480c0188ad321362892018ca1115a629d200fc01f074603ac02386770cea007c01880331f9a10f427c40eb81d6165400f83a30066091420a824f03ca0f0a127c01f074600cc0758595048a105433b86310c5219d412782710a7a1a2c2148fcd0c6a10341a0858f0ab60bbc189826b14b5093e81e80ea848b1ac464a824483cb16543188629046a18bc2c740eb85e2007c1d186770cea00c401981e50abe0e742d98249082a0f0c1e88b0113762c1458185e30bd6195c2ae86051aca3af4228900b0852093c1e28343098e03ac25b8afe87a3007c1d18033049210541ac83c395b6273411c8b48874703c404180c50ca9079633b83a3176e033c4b9850303c90e8e31485b90cd90bc633b8675003e199c1788327019e079455882f10cce033c33a832707862b6c4a983a3062a085c092832116810f0e33382f1019e0f0c0ba835912890f0e33b835915fd079676b86310cea47cc68281e5010616b46ca43a3a25a3dd43df819515b50e7e33090c284ff13c404242298eee3fe475b80b589ba14da042caaf13d602d452b83c316f202145d782291762086c5a186ad0e2e1f241ac8afd04120bd45da40b5968609fc5da80b5010a2ebc4f5822917620bd43df8ff90b3e25bc7ba8f792376085c08f8955174d09fe1e18b79010a2ebc2dc91c8816b02145d783c316f2033c104839e816317941358bff222102165a1834f168608a40428b7901622ed405a89ea816302c411089ea81630e8c5a182f9045202145d885170c8e1ab439487230dea187413f8a5713d6166c4628bb30cea1d340588bad08d22e9a13fc22904fe2ec21d1cb4304522ec41a38a5704461ab439486f504ff39644f542298746) (ReplayFast.packedGroup 6 0x4422c868d1eb1006e00880411eae00440048f55000a3b047a8804907de11f43a984ad0365004600880271ea604ec78c80091eaa00147608f5702ae38c41f3803b01d20082008cf571ea6009c09d8f190022055c71883eb000a3b0401d80a903b607e4246849300123d541bd8069011a357c6b1804501d23d4403c84a109321a7c3509047216a40b48f8804b029e33bc00d80ff1df61a4409481390a3a0bec74e861d236e10c483087230e623e9c18c8b131a0226da025cf53004e04ec78c801102ae38c41f580051d8200ec07480790d3e1a8485a872d008a3d4405481db03f205240258e9d00b201c4830404b82763c6401381db1ea600247aa80051d8204e477d8c8d04e500460c8804b00223a72025c00502763c647a9804b1c620fac760803b0322069c77d81031eae03a403c86a1205a1264093404b82763c640ab80279ea63b6c24a8edb00123d547a98027111a0f8c7ab4027800a009c760404580123d5471280e9021500e690a824519f500ae26684fc805317544ad400980ce002474e842d1eae3d4401480091d3a10b47a88f57000a3b040158f530fd21d3c82388e30a223b6c0ab8f188057002474e8039015602b40028ec1085a3d4423e80491eae0fbc75c802b1df6040c1c280451e42012c3ec896d0d92101436e8f5b0a6a0e6a025cf511eae0fbc04480051d82064c78c81571db601940e6804b080a1d8c49e8f4f02f23d72025c0051d823c847a8847d1d723d6c2a986730a6a2f4c5a9832702ea3f4c5e4404580123a7401c842f009d00e600280091d3a10b475c8f5101523b040158efb02063d5c01c80af027605ca01cc0051d8211f402483ef009a015c7188f211c4a1a8436b902d073640dc710402b9eae002474e802b1eb2130c18d81a7023900260028ec1001200e478c404181521d0a004c0051d823d5c00881971df6044c004403983360042010d01100f100467ab80e3000a3b0402080211ea20fbc23e8db5008a1abc008804a80433d5c0028ec1008202a4041837d00423d5421f809d07b60fec1fc8e311eb6014c3bc850922c63d62010c083016602a401c80051d82010401040839eae001476080411ea60f8c0a5405d8c1e17342a6404f9ac2358c46140398e8638c201ac5ff0a25008601c80dd0f5d00167ab85111e32054476d8f5700563d640108f51000a0f6c01a8f53092a013c2038e31019a31542568fbd047a3bec261835d1ea9013e01a80051eae14443af8f18806b3d5c2888f19005615a47ac402b8a123d5a010cf57001204ec78c815d00523d5a002c0051ea202a40108f57009e00a627e84ad1c62389434f872d19f63d5422a81eb02d61412010cf59000a3d4409e815d02a238c476d83f509220212002c0a900ba00147a980291eb2123c010402981ca3b840028f531eae0f8c04280bf092a3b6c0a886c10ded008604283eb0361001602e80e51ac2358c3da8005071e403428f810f0cc23b82002c0e500ba0df43da8005005600a40108db30b5a3d6a002c12b01ca01743da837d01223bec0548035010613a40d7810d01fa00647ae809b01fa3c840548d611ac6001406b82cd17023d0c1cf83410d4a2ab4832821b13b5026e7188f211e9e026c35486ed0f963d5a086c37d015235846b182e31eb6087471883ff021a11242d289e8821b001406b82d104750246072805d0f6a02440868445070613a40d4824081cb06dc7a980e506fa3d5c0c18509137e3d62072cf57036e3d4c66981b2819b31540728fbd1e3208f40668efa836f3d5c1f18183010a125476d81510239060e1d48cd31eae060c0d98f5283070ea47ab83bd081614440c141b38a22142478c8fcf1eb106c60418e308307057478c41739e3206c40d98d611ac61a1a0a5c441013b038c338809c827b3c642868f5681cb1254072413b8a223d5a08ec5111e3102fe24a81531db502a60608066814347947aa40679eae00262848f58800f00241ac8009000e07b2004c009017e0d3c004800704110026100800900ce408a004c00901020472004c13b0506002405080a3819e15f408340a18142047409d91190da20d3c0c140a1800e0712033c00900ce02e405080a303a2001c0b984d9069e2e32051c067001202e426881b702760a0c2968427044e48142e080a9186204f4215835b01461a4c72b807f0126052c2bd41d1800e04ec08e864f20d207162f0834f03a104760039186817316ec06740678b2a19242d985b9023a019c050c0070b45019e09d800700ce1c2c36881c503a2145c72c80a10171019e003813b001219e41a780670bc23da417c81170e52098c1c886f5067e396411581ee8403001c21c834f040108ae6f28881012e06ac38682608307019c003c00700120d2409d8283030608ac34c822d023a0ccc69c411d82760a0c2cb84d90239060e0c181310012001c33b834922f61a5c1ac81d084570024003867709a2172a0c1c1830456150a0c1c4d10012001c33b85cb03060b04115c009000e19dc200418389a200241a480070cee1f7409d82b304463e647cd81830b2a11cc04985f88307134400380091f363e640c184d100120d2400386770fba1a6409d8283056617e413582c70c1245e411542c782760a0c15985f904d6256c115c22d1a6107be26c8bd4838b13645aa41bf850a0d94389417389b22d5a05fc4d915b9001e2f88abd0276)) (q (ReplayFast.packedGroup 6 0x46c26986ab014e2b3a039c04d03f6039a026c0e70212052404c80810772030c3df87bd0f463e140b3885109a62a94026846f03fa01cc0538aa882cf1dc404c41498f3e193c33487bd1f0a1efc3d185e702e2446408480e709a6029c1a7884d152e2a64026846f06c207f2084c09503d20ee449a834f126503de1c880cc81cf199c01a80070772120430140d7922a052a04ac19103d202043ba40938afe2a7203dd15b0569019e28b859b05c101666518ca50d0d001619c8004803b13942a7848480130eec02c82b4800b001433985bf001216e400e8ac50a2e26bc7f98a83047202142ca866f0c5643d4038822d143e008437e80d70bce14ac3c6879503fa1bc438a90e30bd2176c13485c5052a0b641ef8dd901263c8a00ec6730b7e03dc33985bf0b7200240028595021a01c400e8517093e1b1c1708a1a803b127c07440098ce616e42df800901d201c400e849f1405007633985b9045a16fc00480e9003a086c24f8a68803b19cc2dc85bf001203a403d8005003a16547f9806705ee08e413283f51e69019e074849f162d0026337862d00f6025433985b90b7e001400e859521ea3fcc038822d00ce0d540048a2b093e28ba004c2210012039c75f406780ce04241ac89d0821316fc07bc49f01b5019e2ca807106aa2642004c22105ee08e4004826500ce140203dc673012616fc2dc807b01d243d407b407b800a145c1c8801d0ce6165403d90f50ce616fc04980db01ef40342fe4093980e03dc1b8406787aa0f5c019824c800b19cc2dc866f0c5a001404a8109003a43d43398ff300ce0a0c11685950c5618b41aa8be1164e283c278821b004e3cdc2f284fd01262fd204ac4d10906001a033d0f500ce01c44d04067a1ea3fcc03380711465019e0848149044200742c887e102ce126400290f5050e01c41168a65012a019a0b3d0f506b22d720a4d0f50ce62f8424f85bf01d1025666984fc800b19cc87a80050b7e0254535849f14b5025608486730b7243d42ca801d072216fc76780e9093e2f82002c3470cde18a487a86731fe619240b980950292059c0b4874d1f3e13f42ec838f1c6a00144fd8499140905a60b381490ce616fc3398347012a3fcc328816882cf16e433941498cde18a42644005800a3cdc1288e42821343d47f98a8906b22a6200ec01d21ea04240a48ac102ce19cc2df849b15690526084810d003a052487a835916aa04944ae4167803a047c87a816702d62f0a0b3d0f5003a2b1c092810d13010426337811f02cd025660380f706e50076337811f0c5a26dc0a4816d1fe619cc87a81770322007400482390b55007608485c5155609247288173003a00bc1b883470f7202540bc85eb03ca0d6451e417986b20ada0bbc16d0cde047c31690f50ce63fcc0868179021217141248e5102e60074017837102ee0d1c3dc8095090a24ac4bd85eb038505e6086816d029219bc08f862d001208e44db891e82e739441b5416d8932414425280848293047c3398ff30b7e05245418a7f02d6126c5404149823e19bc31689b7029105ae33781678c5a26da0a4c6730b72165487a8ff302ce2c3c58680070291059e33985bf0cde18a47f981250802252424d8944829305240388a2c803f007c8b4404b82ce012c88686671dc20eac7a5818b0b76102429185828097059c2f785e30659005e27282e9002e0ed40998cd30095059e0b3817302d5059e0b5811f02ce0c9c852816d0622178c8448321042e1e1a0b9d0030c66335c1d482e909ca43e41ba83e508be47fc2da83c717fa3cb20b5c4ab094201bc042416782ce12ac25084b1010a335c003416782a243840034151895603fa064c3e508be16d435a406b819201aa0a5c1fd064e23120a4c5170a6504f633085b68277145c35e82210b3621e209cc30907a902f6110830d00f602f4395412b868e010c1ba402b884e00ac65041298f1e088413b4127844615aa01fd12d1eea3de43df8217023e00fa08ec1dd03f104563fb82be82273c6c3b640bf89da02fa087c64f07a5036e4e680db021604341a789dc821b0d2480a40db81b627741a789cc81b7042c0e489ef067219cc2dc80e90a2e165448e84db0b4a27a406d86e900e2118206dc5e70bc6265c06d89f0821703fc4f941038bc614e207ec34f170503a65a380fd02063fcc0744103977603fe250808481fb0d3c5be40e986b22c02072c0070d29038e3248f9e81c316cc2bb40dd8cb6168478f40d78b36396466f86d8817302e43db80ce819b11bc1d88881022a06a48f34049844614642f282f904d61ab47958ced0e52012419f86ff04c20a142e885d301c2065c165844b039e4282061c081225902fe27286da816714848e940af875e1c82055c2e5061902a62f2879a814345d441d409d876a0ea42e0409ba0d61f940d14091950e269c4c882231385020e49f898d1312253c479892680f300c469c40678d1a3cda02bc0311e71013e23486a2809b11bc113879718fe0d6a025c43b015e3f0414e404580fa13ea020c6631fc500fe39a803b89d20d2c056816705b500e69088f24804f191c01f4021935e087c50f401b9c263bbc12a8ef28023030c16888e08013006c718801107b60014760803b1eae03a403c86a90dda002405040119eae00247aa80111ea2006c7188e250d3e1a84396803919f613bc7ac401180220df47e190b91eba) (q (ReplayFast.packedGroup 6 0xe445c287251fa62e1a073c0c30f7e3fe459986ad1541038e1108aa081af035c5c680e11666035c5c685f515422e3c0718b890b5a45d430640e38502277a06bcaa1000e170c59980d7171e0c9c3cd8f750bc6085c07140d7954216cc59980e701ae1ab2073caa1042e3fa416440e39fd22e2206bcff919222e12069c0c3197e1efa011c0231fa903460118ff6802b008c00a40bf8bce0512057c30d0cf21ca437a803a814f1bd401d8a0c812b02bc334408d8442278a045c6690f7e3fe4045873f0619022e33487bf1ff21ab44ac8b51024a1e1a044c5d50869021e0798ca280f701ec1c4406b85e607da024c1870c6e177a022c023009100ee2cd8fe68053047c01d40238052008c3df80c300d620141a9804480d700a401187bf05ea21ec04a807d01a5008e053806b0e6a1c4404a808701163b14011883104c2046c29081671955008e0358735012a022410b808d02360ed4011408d80d6022439a8ec501a1022639a8ec5005211e43bf8ff90f1e0254044808d061a0c1c7fe811f0c32186c30a8869017e020408d853f1f1a0e4433c80cd097e2262068c221101101ae39a814900d6035c04a8427014e44cc08440a781c60112035c06b014e034410b87350e220114043808b05260b744008ec502cd01ae0a7806a81a320b439a80e6814f1cd40538711008a021c04580d110a6455440a40d1808a0d3c04a8521022604244254095809600a2035c045069e2272022c09502820344014813100d644b42ca8327008a21ec2cf881e82830504035802905ea21ec84083ab01a5050601484a11035034e014864f018600a433482f50b2a0c9c27d887a81a301ac061802880d702543df814100d61cd406980d10236053e39a8711010e022c05382610bce3a5414b40d38e6a046c0698149911e3b1442940d3805204c439a87a31892034c040814911661894311879300510526014813102121fb426e9077066601c441641098e6a1b8c04480871d8a0422035c7bf0f461cd401480d702363124069806b0261046e42e8ec51139035e3bf87350112023406b81491d8a046a035c67512d211c401480810e6a1c44043808b068e029c13085e700d6072a0a4c77f0e6a223c76280d68283192c3df877f0dc602240468087029e212c0a4884b1ff21c4437180290cce0224043808b1062059c404821b052e0c342f2811f114e25540c7814082cf20c43bf8ff90e22022404680870116085c14b83070cf2179430d88a7097e452c2138898829f00a43df87351d8a128442b4149897a226406888b302830424447411b988a226206bc089011a035a05fc0bf111d042613d87f281cf3b1441840d790a6311442c40d383fa3b1445340a790623b1441640958112022c42780951e56221204ac217109e025445d82211019025601484a7064222c2035c85909ae1fb2014c0a7005201ac1a98094814f00a4035888506b202567fa8108805300a43fd806b118e312c3708733014e22aa014c029115601ac01488c710c6034c422808901163b1404a8f2b0e6a047c10b874508a5034e01480890116218c4558f2b043620a2014c06b01a600a419b8089011a021c6d28ea302ce3c3a069c0d301cd00a601480d701cf22141ac886c81c70d3c42540d78052034e1a780e68053038c0698693005211540a0828a81a7038c044808b01a620d408d888481a700a467c834f01ae022404581688053022c01480d302d6021c75081ad1b1205c208dc84f1e56086c406410990da0d3c43440d389e20522014c16b01c61924043910b0d2600a40b6827d0212034c0c284c50422198c330814f23d221ec0b9811b0d1a3aac73e8497018d05ce071810909c6442c0b8c1ab0fb905b62eb816b01c600a48ca860b04f200bc81c8387201105ae071816b0052038c0b5816d22f2182a0b6c16b01c6022404385d702da05c4747416d82d6175c0718089010e05b474681718ed2182a0b6c16b0bae038c04480870a1a182c8ca91231fca39fa0b5c08901163c24324826f19d602240458f070a1a1ea47754169866e3c120b3c64903564592071c0ad010e023407183c90b9e077c73d81671d5a12440a440e3815a05a4043808b18d2038a0b4c1670b9e02b40438f7102d6198c330887b23d217140b6811b03be05a20b5c5cf1ee219240b5816d1a2624b40848675055d05b60b380ad0112021c748416b8b9e3d341a583ec82d30524043868d1d56125c73e41678b9e13f20a4c8b5069e224a08dce9f1d5e158475441099e9a3e7480440e7910a035e1a98868814f3b14431406b80d6001443188ff0112023425e87850e32029a04ac7371d8901ae002867700d61fec2718863012a24444558ec50e721bfc62485cb120d025604a890710c6021c04588ab1d8a1ce419f8261022a211204ac06b0ede1fea035c86309b60224043864701ae2114035867b04ce1bac38a88e503420254300406b908a06442f285e71222241c035800f11b60ed425288e481af035c06888e481af0224043827b0dc21ccc053cec511550256043808b04c20ed448340738286001a026c073009a04c406187bf0f1e020407380950bce029c23780d7019a1c6c3c940d78262030c3df878f07720a0c29880d6814f013409883b900e6030c3df85e70ae901ce02681310102193c2f3817100e6013409883b901ce0d2427280c30f7e1e8c32684d3152e) (ReplayFast.packedGroup 6 0x4892015d10d0cbd0046008802b059e00ec30f8627225100461b4801100b2015c617405982ae10140ae8ccb1b421254043405783ea0da41ed86810c961a0c32680491a721b141168e351be231b41418ded00b21e240cb8cf08093192c324864d006a1cbc3b58221221a2f8a015c0251fc90046008807500ca004432586230c3e192403c805700560094116803100ce350402484cb0b1e0212015c0650055021632480132422143a02bc06500f21924012864b00ad01e603280110c9215bc015802522e22c848fb905d0f16004a015c0250055019603c808501020194025856f0dc90216326864b0132443203cc01100eb03e420740498d060ccc02482ed03e20db2032c3331b5d004600880670d0215dc8f487d708650046025864b0c9200440128057868a015c032864b004a1924326807517c62b2c5e3902114d901d632680070c92192c01283450c7e4362032c64d000e192431f90d91305015e3258649004a00c411682f305d607d413e8d310dde06d4024833300ae324c0dd80bf19de353465e869b00ca0534022914080af047c32680070c92192c1a2875a802300443258649004a01d4116805680eb03ec0608d24802310642b786230c3e0364008902480cf035406286e480c3192c324827080af00c46a440498c961924116807880770094324833b0c9608b469c80f506a60242015c64b0c9203aa011c0231fea015a011c05700460724206402380462c0c03a835316fd008e03a80230076015c00180e901b6166c112805701b6000c07485af0e09008e02b80050056008c59888af01b6085c02b800301d2145c32b867500c219247cf8e3506122a7c35687290e461bd419e832306b211941c88aeb0ee6198c5bd820708d2121c5bb402b81b6012403a8b3100ae000c074804900ce088403a85170cae1ab439487230dea0cf4191835908ca0e4457580cb09c20974015406780ea2a7a024c0db00ae000c074867500c219248d582211f3e09fc02b8049066e05fa024c35f1e6e030408e8f15069e15b2011c0db00ae000c71a8067042e015c00180e904ae0d7c32b806100761a141a582a505420214112834f12a6222402484f708da039c7fc81210045039e3f091b08047145c3c7877f045216448db83230972048c17d8379004501265a284270091019e23880e709320212030c057000600ec074806101b6019c0c040cb80ae0cdc27e82471e6d01860308075800a015a030c03b14920184074806701b5018600180568077015c002822500c219e402b800301d201d406580db00761e347c286f308ea015c26886790c92235c15e867716962d1425788ee8197015c00180e905f2036c33c803b0442235203ac057000603a433c8a3b05f2036c1bb88d50075018603080752356015c00180e901b639643c686f300ae000c07484d10c922a4454f86ab03fa32dc1a486c680eb015c00180e901b639643ca87171ed23fd456d406181b6015c030800301d1018633c813b00c1015e07f805680c30d645484057969a15640308a5d169a015c06b80fc80af018452e805701d201d44b9810f169901d655c8647169a2edc04281d70dbe12ca030cb4d1572015c5db80cb019e036c269897304363da40ba872300ea184c7958061177d032e55c8057176e03a42f3822300bb134c38440579572015c52e80cb01d2088c2f3805d169a1c2400381fb1c55032e067805d92e6017426d805714ba036c10d8b4d0d5a1c2439185e51f0a2efc3a0831d010901764b9805714ba03a48108bab08de137c26d854080af2d3402b82ef01f9015e02b805d169a2ae417c8bbf01d2032c307410f869e2e0c085c2ef1f45032e2ca82c30215017606b8e2a80af0454715401f845a015a004d0710011000e00285b9204616e410a810f00ba45c400f866d0c56046c06580030225046e087805d0b7218848b94113881a1294088410f8b72183a02ec05d0086083a02ec0d70086243410a805d0b32085433686610c0e1d5420640bf83c2106a021c113021e02fc2a4804305360a8c044860a8087043c02180bf0a8e192c2ed89d30c0a1a1c21782b0822702fc2a48685055610ea087c04b0b7216b400985bb0b2a043c5a68b7507962d82087c5ad0b72004c06b85bb0b2a0d3c5c18ba507962e62084ca8d047226d2073c34f168102fe19085bb017d038e25584a517990376078825e81af05bc8e4812b017f16e47704095812a038c5ca4095800a004c05f8be101ae037458c810f158e0e3438b87c9012a0e2a06ec0bf17c2004c199807114d6037456340d781ae004a05fc013158e026406187bf1ff2281411080be81c70d3c5ae40dd91e2199c06b814301ae0ed439080dd0d722c6206ec0d709ca0ed44c0864701861efc7fc86a71f1e2f94290800f0d462f7206bc4a7178502fe3568b5c8137088c05f402d805a00dc5c7402d93be00b45c480e301cd00b604d80d7171600b45c6851b0576277c83587e30e9608545bb80dd1709026e2788b84805b277c016890d15d900b6662821701ae2e2c01685a1042a2dda016c0e7171216e418780d71716277c9088239170a13c404d8f63171a0c1401640e78222039c5c685e30c86001c06b8b8b13be2a847db803a81cf190c00380d71716277c07382051495039e33a80e7171e19247cf896313be2a8406b8b8b0b36145c59986ad0e521c8c37a877d0a7e)))) (q (q (ReplayFast.packedGroup 6 0x6600088b28023000401e400d801a009400c91a0801b0034086801080330034002802513c600ec5ce802b154a008c006833700322e6c1108b9109fa13c41df8f7302723cda01dcf87001900ae00c800d21e200ec0158025154a0094578800d00223f8c31089e30c5a2e7463882ff07f900ee020800c8057009400690f1173500961a9800d1fea464a00cc003001b006401d801100560034080818f004a2e6a01dc02b01320036015803f009a00ec01f802b0022003402182d7041a001a021c04300320d3c5cd4043807600fc2f2802b0022034c44d807316c500fe0088043008a00fc0d78b62807f0044021802b01861efc7fc803f008a010c00881af159901160088043007600ac06187bf0f461e3c040864f0205010e5208019069e293a01dc0190076010c8bf8a4e808700ac0088043031e013402240438032010a022c01917360d3c5b1403b802200ec00c84f300872e7c1a78b66807700ec01584a716a100ee01d80110056030c3df8ff9007f1ab409a9110807700641a78aa48033000400883491f2e0064015803b0262030c3df87a30f1e02043278011020600fc5054019800200ac01d813100220d247cb8018807f07f41408b668033030c3df878f010214c40f988c50032052a01dc03b0172004201dcb63159a0004504802b00220d2401d8a6f09d2086c7ba8cb7064d00ee01d8001002200f61a48f96807700ac0088327007d00ae480801116d200ac5f6818f019e06bc097803d17e629cc5e680070026179413585eb0c8a1622015cb69051a00448c2802b021629ca015c001002213a48c28349196e2fcc5b488fd15a21464111804508e606fc88e80b0804f0e54011402586a62c7a008c0271fea00441a99193002300445528647004e000c5cd8761004a2e7c2f1867b0e2e3fd44f186bd15e10096013801100062e6c55280e1173a00ac578802513c61af41fe872908ca1bd40c4839106450096008802d00220092015cff5004f004411f803b154a2e840218027173600ac06187bf1ff22cdc04686ac804f004425380270059010e0088aa512ce129c0168101173e0c9c06187bf207e1a9c2f18a4f1736010c8c7859d08c6085c045403ba2ce0d3c2508b5a804f02cc0a8402589322e4200cca7107722faa008c02700220014012803b003229bc52082811339006600c8005004a0ee42508bda807728840268acc8023004401180050956009601280279ebe0062012c025002629cc11f8b692122009c25a8bf2804f240400c8b69004e2fb4012801314e62b442908a0d1ed21ca443f80110a5a008c32985a100760b641799153046a046409f841d00fe108201dc1a50a420ccc03591950425009e012801314e62b442f382230d5a029c394402594e62da45689091004a049c5f6402596d23fa4050821717e617943844019804a0064002823f004e00ec4c28b2517da13545e682f7009229cc07182f70046171c11485e30f322fcc03e8c5d141a071c0094049824a179c1118b708077009c01281e9094e2f22013c025004e00ae0f48298804f009400c8005164a2fb4013834717da08fc5069091005611c45f9402b8d7a3f842f18694804f00145398b252122179c0138a0c804b001414880d70022054200cc791150900462dd810703163d2c1d585990a420ca4076400d8b8602a2005c30f03d20d4c0b24001804a003400c800102c2056c0b1800b0c3e189c198803a800300440008053001a192c324864d0056012420284031aa236fc23e922f1585012600880f3023e0064006815b0ed602ea015c5950055004600c800d02c201246494001801a004434180570d3a000202bd21f0019000600680f1001a00640b080570046014c34086830c9219340e08059000201846848c5f03361be4079406180a6192c3248030800300446498c9f051e000202cc0230c9219348a340578032058c0064053803200340b18c3b0bd213ac029809e8077003400c815b00221a0c324803a80a7006400886830c920204911403b86de3b7a00cc0110032183c0068da700b2144468a4019803236bc01d877b1b4100ee6d3802300760f746cf403b801a1a04325864d00a60eec1bf80f1086d0066011801907d2368200cc02300320fcc6cf4019801a192c3268db6801b0034008860b08ba006430f86270d0607ac1b3836f03c60cc403040258022182a00cc02500320f6c00684eb00221a0c307860b0b2a16d412785e9062e35ac156803b183e352469a8d411a7634c469c806308820ae418f8cbd03a6034201dc64b0c92027c018402b8022183a012c0110c1e182c32586490c9a00ac06f830900ae1cba00cc025004600641f5803a8033008c008860f0c1630fc1f183ef186e006461940558ae21702015c45b11f10036008860b0c1e192432680651dc20f6c2da872f009200ac6a68d3500ae07542488d6b01be01546a4844301de00346a0402b80ca193432480110c1e3b8439785b5006a192c01585950c160c243fe840b1b920e4404a80f30731019603280110c16183c32586490c9a33546f18067195e03cc2478ee11b8a16d422d823304a60c246a4406782aa369a032c50919b236ac0ac8d2480af015c0328c1f04aa34b2032c25b079d015e0088c2b1a6a09446ad40258bda1a04012824080770fec6e240258d9e10ca008cdfb00221a048ef40118022192c012822d0092) (q (ReplayFast.packedGroup 6 0x126402d4021804200cc00d85e7011500860048021001200da019c033008700dc010c02100e500de24c8078806700cc00b85e50012022a019c4111dc10066036806704360062017c3db0781008e2d3802280570efc011400d884e0032007c02b00ee001c1da800f002e11bc656811f0cf2463c03e81ff0026104c47787a51fc24444040402b8036001c03b867900fa0214040800b0046169c11082c5022e03dc00b4009805600dc17780d7005e0074015834705de035c00480330702182c118860e806f0d1c06b803701b900be305860f00aa010a00ec0711da60d1c0af801c805700ac00b802f0512011a025c04f06b20172023c7f7016d00be177860b0056005c06b8cff014a012c044402b805e0bbc305845b1e5a0d1c06b8ed300e2011c0158163081610c4025c3ad020900be177860b00d6170c4a880d700360d1c7c882ef0c1e16542e180711da6079c36687290dce002c0dc82b1042e0c2404b9169005600bc27083330106012c043819e80d716d48e4406580160062029c00b00460d3c24f8072802f005c035834f00c9006e00d8052811f006c153408d80360422045c01b0e8d007e00d801e810f006c04940838036020a009c01b002500c600d8030810b006c3084081803641ea03fc01b0ead01f600d82d280f7006c1a240798036151203bc01b212101d600d8b1c80e7006c5b0406f803624c2036c01b158501ae00d8ba480cf006c533406580362dd2031c01b148d018600d8a3680bb006c4ed405b803629b202cc01b1449015e00d89a480a3006c4da404f8036272200cc01b13fd005e00d801716ea0d647af8b2e802f006c0fe8a79002e014c1118b75068a006400d871f0e11006600d81fd14f2005c0298223068a2dd400c805d001901360fd800c802f028c00d80170e7900ee0058782806f03c42e6807a803700ec01b801b2219012e7fe86ad015500de01b804a807b0ebc65a805b074d00ee0058150806f14840c58150805f134401d4021869e00a200dc151005e006c01e80210132030c3df8081006e11ec1c88fd3009a00343ce80c2809b0a7c00680c30f7a3e143df877f1ff239e418385e90c361d442ee40378036002c0108221009a0bbc01b404d8132006c01e808f014a00bc026860b034a01fa026c00b0042088401bc03702f900be026802f0016008404c80c30f7e3fe43c78081118a1ab415b8590809b00bc00580210132030c3df91210c82088402685e301c901364fe8229124900f600d80991ebe00f4010809901861efc3bf8ff901021a14270800d009a11ec1c8819d08690136017800b0042026406187c90e3a006c10b8221056a0b6401b891f202e00b201bc099018600bc0108221006d00f604c808101861efc010843b072204a4017800b02fa00de3df822912360d3c48c402f8042026406187bf0f1e020400d802f00a2085c659839104ed00be00d800b0042026406187bf015a0d2c3e4871d023e164410b8de105b200bc02b8000805f079c0fa8363006d008627a80991ebe006e026806300b204c406187bf1ff2006c0fe858d0d5a291200dc53100b204c406187bf1ff2190400d8a430022245401091bb044240dc017800d0dbe266a010c03d143a002c011801b09460082017c0810cce109c06681990f2e11bc902809d005e0c0c31591e70742082a01ec49d143d006e02c8531026208b406187bf0efe1e3c040866700c2285c00d86370a2a3e64293853f12520e4401e8a1d1fa60964006403d8016033424385c1001a063439d401b80b2018450b898f0cea14c4098822d0102199c027800b09ca1e5c4b48065001a063449481751dea3bdc01e81610b821afc00d404f80c2016409880c3143a019c1c88fd3009e0032033c0590262030c3df878f010214fc28b8a23095201f4011406580b2285c33a813101861efc3bf878f01021e5c4b4800d1252135c0ba8eb9072214fc30b84bb09ee287a030c0590262030c3df8ff90d5a0182031c64f00c6003402c81310186178c89086411655018e02c81310102030c3df878f118a178c29880190982245202cc04d00b201862508a3e80b3013402c834f1431016629880591ff21ab41a780f480b31efc061809880af19f433a919722d606f2029cbe309322f4c0058049893e008a01fc349007d010e117840b0045005600a8758805300a455189e100862e4a022c00b000d00a6001802902a22e62014c049173201145c9879f154644648968a4d0f7e3fe439a8b350d5a444410b802880932e640228b930f3e2a8c4b281e901861efc7fc8777001600b424480b5039501165cc88b700da00da021cb3505022e647fa80c6800300047cf403d80022db201dc0011f8900ae000868680170864870800b08be00f487b807d0055002e01d84e5075246cc0ec852521c2010c0228ae90132002a022c0010aad010e1d484e50866117c66b848305d247fc319837505523cb2005c00b09422c5a01fc001196d00ee00083a909ca429c037812d090604cc31686370c7600ec0bd835708be10cc01f85d504ea43dc84a875d078d00fe01d806f07521394241862d0c7646341e3816102a60caa01ec3a9214e1394064403b87521394241806f00760f1c0b0815300ed00ee00083a919a613948d98529090618ec31b86330c5a090c19290f880570ea427283c6802f1b0c00b4025876a008c7eb85ed045d) (ReplayFast.packedGroup 4 0x76002802c803700145794019800a272a00bc0050051004e00282de802300440028110802300440248041000d0046002802d069e2d3a007c027017900160028006801b001c0028049018d00262df80068007000c003c00900a6001a004c0090076001a004c009000e0074009918f0016006c2f3800d0cca0fdc00c8017003600c4010801e801b004c0048007231e006c2f38fa5004a005c902801108260034007808f09de1c02012c007003a00248c780310036002c00c804b0043008c86d4013800e0074004805900b6004c2d88fe90b5a017c10b8c91032a0182009c007003a0164323805b001213940058063002601ec9028011001a1b7c0374019800e003c269804c8027001c00e805905f2006c02b803100461c24136800f007e005a004c0090026001c1da80211b52006401e84e5076e0094003402180260c840034019800e004c4aa8007002600642a48eb88033004c10180068027006c009800708f200642cd80650495006600c8021000e007400d85e700c20d6403140218032001c00e800b0026006c28b80310a761e5438b822d0b82004c37d80391e7e02340158ffd00e9007e028870900b90066003801d0666002c2e0824b003d001e01a872f00860024003821b00660062003c00700421c2403f40378c8a119c32c861c8067))) (q (ReplayFast.packedGroup 3 0x166c11085910a2e0e64007830d07260e5c39187e10f32195c004868f0ac600942478014804b191c17e846b0c39008e11080ae802b1f843cc80090d1e158c2b2844d00d208dc00a802e800b00a4002401d8a2e004c00e846700590076004865d05ee191c8db83530fc20a1c00b40138052004a007c023001d002664480090019006600c830f002500661a9802500320ff418780048033009417b84650062007427284850906047c1c888eb06460d6400c403188ce005a012c003061e0092005c00b001900b61a98016801b00a40064007827a001a014cff5000d001600286b2804b00140a340219fc6001a00fc0051285) (q (ReplayFast.packedGroup 2 0x2c00840018006001400c8001005204da002c00300020064014801a8003002c00880290016004c0078125003a000400f834f05c9000600980050442007428b8001069e0be43568017006e1c8a000c59b15be002401080450c52026c0008a268013002432b859b0a2e009c0158129221d003e00980050046) (ReplayFast.packedGroup 0 0x680030932001c00080948007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35755 : (runProg 6 (evenMask 217) (s35755,get4 s35755 0) p35755).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h31 h44 h48 h63 h64 h76 h84 h90 h93 h102 h104 h107 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35755 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4127 u84 84) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R (R Z5157 u84 84) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1847,Z5898,Z1847,Z1847⟩,⟨Z2864,Z6741,Z2864,Z2864⟩⟩,⟨⟨(R u76 Z185 76),Z4356,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1075 u93 93),(R Z5317 u90 90),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2180,Z6094,Z2180,Z2180⟩,⟨(R u126 Z3205 126),Z6918,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4644,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),Z5448,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z6281,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3509,Z7329,Z3509,Z3509⟩⟩,⟨⟨Z625,(R Z5024 u107 107),Z625,Z625⟩,⟨(R u65 Z1694 65),Z5594,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2656,Z6468,Z2656,Z2656⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4168 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z879,(R Z5200 u90 90),Z879,Z879⟩,⟨(R u102 Z1900 102),Z5976,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u121 Z2950 121),Z6781,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z287,(R Z4404 u93 93),Z287,Z287⟩,⟨Z1107,(R Z5342 u90 90),Z1107,Z1107⟩,⟨(R u48 (R u44 Z2248 44) 48),Z6128,(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨Z3352,Z6979,Z3352,Z3352⟩⟩,⟨⟨Z446,(R Z4913 u84 84),Z446,Z446⟩,⟨Z1376,Z5483,Z1376,Z1376⟩,⟨(R u121 Z2538 121),(R Z6330 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3551,(R Z7491 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R Z677 u30 30),(R Z5068 u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1741,Z5630,Z1741,Z1741⟩,⟨Z2676,(R Z6542 u28 28),Z2676,Z2676⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4236,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z943,(R Z5227 u93 93),Z943,Z943⟩,⟨(R u7 Z1984 7),(R Z6012 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6843 u28 28) u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4452,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),(R Z5377 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2332,Z6182,Z2332,Z2332⟩,⟨Z3390,(R Z7097 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z517 u12 12),(R Z4952 u93 93),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u31 Z1461 31),(R Z5522 u93 93),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2585,Z6374,Z2585,Z2585⟩,⟨Z3611,Z7567,Z3611,Z3611⟩⟩,⟨⟨Z704,(R Z5094 u84 84),Z704,Z704⟩,⟨Z1787,(R Z5755 u107 107),Z1787,Z1787⟩,⟨(R Z2716 u84 84),Z6628,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3860⟩⟩,⟨⟨⟨Z88,(R Z4296 u90 90),Z88,Z88⟩,⟨Z989,Z5269,Z989,Z989⟩,⟨(R u48 Z2048 48),Z6048,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u121 Z3046 121),Z6887,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4556 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1205 u56 56),(R Z5423 u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6232,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3451,(R Z7254 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u76 Z586 76),(R Z4977 u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u31 Z1614 31),(R (R Z5557 u93 93) u107 107),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2632,(R Z6410 u28 28),Z2632,Z2632⟩,⟨Z3651,Z7615,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5118 u84 84) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1822,(R Z5802 u107 107),Z1822,Z1822⟩,⟨Z2771,Z6672,Z2771,Z2771⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4135 u84 84) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z847 65),(R Z5166 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5942,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z6752,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4373 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1080,(R Z5322 u90 90),Z1080,Z1080⟩,⟨Z2187,Z6104,Z2187,Z2187⟩,⟨(R u63 (R u31 Z3229 31) 63),Z6925,(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨(R u1 Z405 1),Z4688,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5464 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u48 (R u44 Z2459 44) 48),Z6294,(R u48 (R u44 Z2459 44) 48),(R u48 (R u44 Z2459 44) 48)⟩,⟨Z3519,Z7340,Z3519,Z3519⟩⟩,⟨⟨Z647,Z5045,Z647,Z647⟩,⟨(R u65 Z1701 65),Z5611,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2660,Z6484,Z2660,Z2660⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4183 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z909,Z5209,Z909,Z909⟩,⟨Z1923,Z5984,Z1923,Z1923⟩,⟨(R u121 Z2954 121),Z6794,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4408 u93 93),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1116,(R Z5347 u90 90),Z1116,Z1116⟩,⟨(R u44 Z2256 44),Z6140,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3359,Z7019,Z3359,Z3359⟩⟩,⟨⟨(R Z464 u12 12),(R Z4921 u90 90),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1389 u95 95),Z5495,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u121 Z2547 121),Z6344,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,(R Z7502 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z683,(R (R Z5075 u84 84) u90 90),Z683,Z683⟩,⟨(R u102 Z1749 102),Z5666,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2686,(R (R Z6552 u28 28) u104 104),Z2686,Z2686⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4256 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z967 u84 84),Z5235,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1992 7),Z6024,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6857,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4464,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R (R Z5386 u90 90) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2344,Z6192,Z2344,Z2344⟩,⟨Z3420,Z7174,Z3420,Z3420⟩⟩,⟨⟨(R u76 Z522 76),(R Z4957 u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u126 Z1542 126),(R Z5527 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2602,(R Z6382 u104 104),Z2602,Z2602⟩,⟨Z3618,Z7575,Z3618,Z3618⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z5100 u84 84),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1791,Z5762,Z1791,Z1791⟩,⟨Z2731,Z6642,Z2731,Z2731⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4315 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R Z5279 u107 107),Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z6056,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6891 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4590 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u120 Z1212 120),(R Z5429 u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6240,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3456,Z7294,Z3456,Z3456⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4985,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1649,(R Z5564 u93 93),Z1649,Z1649⟩,⟨Z2640,Z6424,Z2640,Z2640⟩,⟨Z3666,(R Z7695 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u48 Z774 48),(R Z5128 u84 84),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u44 Z1826 44),(R Z5812 u107 107),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2825,(R Z6684 u104 104),Z2825,Z2825⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4142 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R Z5181 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5960,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u57 Z2939 57),Z6761,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4386 u93 93) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1089,(R (R Z5328 u90 90) u93 93),Z1089,Z1089⟩,⟨(R u44 Z2196 44),Z6112,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3317,Z6931,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z422 65),Z4715,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u31 Z1352 31),Z5469,(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R u48 (R u44 Z2472 44) 48),Z6304,(R u48 (R u44 Z2472 44) 48),(R u48 (R u44 Z2472 44) 48)⟩,⟨Z3528,Z7385,Z3528,Z3528⟩⟩,⟨⟨Z652,(R Z5058 u84 84),Z652,Z652⟩,⟨Z1712,(R Z5617 u107 107),Z1712,Z1712⟩,⟨Z2664,Z6512,Z2664,Z2664⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4199 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5216,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1968 102),(R Z5992 u28 28),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u121 Z2958 121),(R Z6808 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4431,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1126 u118 118),(R Z5355 u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2304,(R Z6152 u104 104),Z2304,Z2304⟩,⟨Z3376,Z7037,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z479 76),Z4935,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1393 u95 95),(R Z5509 u93 93),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2560,Z6354,Z2560,Z2560⟩,⟨Z3574,(R Z7512 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z692,(R (R Z5080 u84 84) u90 90),Z692,Z692⟩,⟨Z1753,(R Z5675 u107 107),Z1753,Z1753⟩,⟨Z2695,(R Z6566 u28 28),Z2695,Z2695⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4264 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z973,Z5241,Z973,Z973⟩,⟨(R u7 Z1997 7),Z6032,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),Z6867,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4484,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R Z5395 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2348,Z6208,Z2348,Z2348⟩,⟨Z3427,Z7189,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z573 76),(R Z4966 u93 93),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u31 Z1558 31),(R Z5543 u93 93),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R Z2611 u118 118),Z6394,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3633,(R Z7589 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5106 u84 84) u93 93) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1813 u107 107),Z5775,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2741 u61 61),Z6650,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4332,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1047,Z5288,Z1047,Z1047⟩,⟨(R u121 Z2117 121),Z6072,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3121 u108 108),(R Z6896 u104 104),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4604 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1224 120),Z5435,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z6254 u28 28),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3471,Z7308,Z3471,Z3471⟩⟩,⟨⟨Z603,Z4996,Z603,Z603⟩,⟨(R (R Z1657 u95 95) u128 128),(R Z5577 u93 93),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,⟨Z2645,Z6440,Z2645,Z2645⟩,⟨Z3690,(R (R Z7749 u28 28) u104 104),Z3690,Z3690⟩⟩,⟨⟨(R u76 Z790 76),(R Z5134 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1831,Z5830,Z1831,Z1831⟩,⟨(R u63 Z2842 63),Z6708,(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4154 u84 84) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z866,(R Z5195 u90 90),Z866,Z866⟩,⟨(R Z1893 u38 38),Z5968,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2946 57),Z6772,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z261,(R Z4391 u93 93),Z261,Z261⟩,⟨(R Z1102 u30 30),(R (R Z5335 u90 90) u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u48 (R u44 Z2243 44) 48),Z6120,(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨Z3324,Z6947,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4907 u84 84) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),(R Z5476 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2512 57),Z6318,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3545,(R Z7413 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z661,(R Z5063 u84 84),Z661,Z661⟩,⟨(R Z1734 u38 38),(R Z5623 u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2669,Z6524,Z2669,Z2669⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4207,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,(R Z5222 u93 93),Z926,Z926⟩,⟨(R (R u102 Z1975 102) u118 118),Z6004,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u121 Z2962 121),Z6822,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4440,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),(R Z5361 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2316 u61 61),Z6174,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3384,Z7069,Z3384,Z3384⟩⟩,⟨⟨Z493,(R Z4942 u90 90),Z493,Z493⟩,⟨(R u76 Z1439 76),(R Z5515 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2581,(R Z6362 u28 28),Z2581,Z2581⟩,⟨Z3594,(R Z7529 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z700,(R Z5089 u84 84),Z700,Z700⟩,⟨(R u102 Z1757 102),Z5693,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u120 Z2703 120),(R Z6610 u104 104),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4283 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z980,Z5252,Z980,Z980⟩,⟨(R u71 Z2021 71),Z6040,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6876 u104 104),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z333 71),Z4506,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1182,(R Z5418 u93 93),Z1182,Z1182⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6222,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3443,Z7215,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z578 76),(R Z4971 u93 93),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z5549 u93 93),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2620,Z6404,Z2620,Z2620⟩,⟨Z3644,(R Z7594 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5111 u84 84) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1817 u107 107),Z5784,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2766 u118 118),Z6664,(R Z2766 u118 118),(R Z2766 u118 118)⟩,Z3878⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4348,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1070 u93 93),Z5308,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2136,(R Z6082 u104 104),Z2136,Z2136⟩,⟨(R u62 Z3191 62),Z6901,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4630,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),Z5441,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u63 Z2415 63),Z6268,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3500,Z7320,Z3500,Z3500⟩⟩,⟨⟨Z618,Z5016,Z618,Z618⟩,⟨(R u1 Z1666 1),(R Z5589 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2649,Z6452,Z2649,Z2649⟩,⟨Z3713,(R Z7824 u104 104),Z3713,Z3713⟩⟩,⟨⟨(R Z808 u112 112),(R Z5151 u84 84),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u44 Z1835 44),Z5858,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u120 Z2855 120),Z6715,(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4128 u84 84) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R (R Z5159 u84 84) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1848,Z5906,Z1848,Z1848⟩,⟨(R Z2877 u127 127),(R Z6743 u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R Z190 u84 84),Z4364,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1076,(R (R Z5318 u90 90) u107 107),Z1076,Z1076⟩,⟨(R Z2183 u108 108),Z6098,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3206 126),Z6919,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4676,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),Z5449,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6284,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3512,Z7332,Z3512,Z3512⟩⟩,⟨⟨Z629,(R Z5027 u107 107),Z629,Z629⟩,⟨(R u65 Z1695 65),Z5596,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2657,Z6472,Z2657,Z2657⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4170 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,(R Z5203 u90 90),Z882,Z882⟩,⟨(R u102 Z1902 102),Z5978,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2951 121),Z6786,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4405 u93 93),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1108,(R (R Z5343 u90 90) u107 107),Z1108,Z1108⟩,⟨(R u44 Z2250 44),(R Z6130 u28 28),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3353,(R Z6995 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z457,(R Z4915 u84 84),Z457,Z457⟩,⟨Z1377,Z5484,Z1377,Z1377⟩,⟨(R u121 Z2541 121),(R Z6332 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3563,Z7493,Z3563,Z3563⟩⟩,⟨⟨(R Z678 u30 30),(R Z5069 u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u102 Z1743 102),Z5645,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2680,(R Z6546 u28 28),Z2680,Z2680⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4240,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z958,(R Z5229 u93 93),Z958,Z958⟩,⟨(R u7 Z1986 7),Z6018,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6845 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4453,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z5380 u90 90),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2336,Z6184,Z2336,Z2336⟩,⟨Z3412,Z7115,Z3412,Z3412⟩⟩,⟨⟨(R Z518 u12 12),Z4953,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1464,(R (R Z5523 u93 93) u107 107),Z1464,Z1464⟩,⟨Z2586,Z6376,Z2586,Z2586⟩,⟨Z3613,(R Z7568 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z705,(R Z5096 u84 84),Z705,Z705⟩,⟨Z1788,(R Z5756 u107 107),Z1788,Z1788⟩,⟨Z2719,Z6632,Z2719,Z2719⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4307 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z992 u28 28),Z5271,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6050,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z3048 121),Z6888,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4582,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1206 u56 56),(R Z5425 u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u126 Z2384 126),Z6234,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3452,(R Z7273 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u76 Z589 76),Z4981,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5560 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2634,(R Z6412 u28 28),Z2634,Z2634⟩,⟨Z3661,Z7630,Z3661,Z3661⟩⟩,⟨⟨(R u71 Z749 71),(R Z5119 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u44 Z1823 44),(R Z5805 u107 107),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u62 Z2777 62),(R Z6678 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4136 u84 84) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R Z5168 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5954,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z6757,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4376 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z5323 u90 90),Z1082,Z1082⟩,⟨(R Z2188 u108 108),Z6106,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 (R u31 Z3230 31) 63),Z6926,(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4696,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1312 u28 28),Z5465,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u48 (R u44 Z2461 44) 48),Z6296,(R u48 (R u44 Z2461 44) 48),(R u48 (R u44 Z2461 44) 48)⟩,⟨Z3521,Z7341,Z3521,Z3521⟩⟩,⟨⟨(R Z649 u93 93),Z5049,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1703 65),Z5612,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2661,Z6488,Z2661,Z2661⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4184 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5210,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 Z1955 102),Z5986,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z2955 121),(R Z6796 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4415 u93 93),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1119,(R Z5348 u90 90),Z1119,Z1119⟩,⟨(R u48 (R u44 Z2259 44) 48),Z6144,(R u48 (R u44 Z2259 44) 48),(R u48 (R u44 Z2259 44) 48)⟩,⟨Z3372,Z7021,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z467 76),Z4927,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1390 u95 95),Z5499,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u121 Z2548 121),Z6348,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3569,Z7506,Z3569,Z3569⟩⟩,⟨⟨Z686,(R (R Z5076 u84 84) u90 90),Z686,Z686⟩,⟨(R u102 Z1750 102),Z5670,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2689 u56 56),(R Z6558 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4259 u90 90) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z968 u84 84),Z5237,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1993 7),Z6028,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6858 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4474,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R (R Z5388 u90 90) u107 107),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2345,(R Z6194 u28 28),Z2345,Z2345⟩,⟨Z3422,Z7175,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z525 76),Z4958,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u126 Z1546 126),(R Z5528 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2607 u118 118),(R Z6384 u104 104),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3619,Z7576,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5102 u84 84) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1794,Z5764,Z1794,Z1794⟩,⟨Z2735,Z6644,Z2735,Z2735⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4316 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,(R Z5280 u107 107),Z1032,Z1032⟩,⟨(R u57 Z2093 57),Z6060,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3106,Z6893,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z342 7),(R Z4592 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1217 120),Z5431,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2401,Z6244,Z2401,Z2401⟩,⟨Z3458,Z7295,Z3458,Z3458⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4987,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R (R Z1654 u95 95) u128 128),(R Z5572 u93 93),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨Z2642,Z6428,Z2642,Z2642⟩,⟨Z3668,(R Z7696 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5129 u84 84) u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u44 Z1827 44),Z5824,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u63 Z2836 63),(R Z6686 u104 104),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4144 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R Z5185 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,Z5962,Z1871,Z1871⟩,⟨(R u57 Z2940 57),Z6765,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4387 u93 93) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1097 u30 30),(R (R Z5330 u90 90) u93 93),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u44 Z2197 44),Z6114,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3318,Z6933,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z424 65),Z4716,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u31 Z1353 31),Z5471,(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨(R (R u48 Z2478 48) u64 64),Z6308,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3530,Z7399,Z3530,Z3530⟩⟩,⟨⟨Z653,(R (R Z5059 u84 84) u93 93),Z653,Z653⟩,⟨Z1720,(R Z5619 u107 107),Z1720,Z1720⟩,⟨Z2665,(R Z6514 u104 104),Z2665,Z2665⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4200 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5217,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z5998,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u121 Z2959 121),Z6811,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4434 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1127 u118 118),(R Z5357 u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2306,Z6160,Z2306,Z2306⟩,⟨Z3378,Z7055,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4938 u90 90) u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1426 76),(R Z5511 u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2567,Z6356,Z2567,Z2567⟩,⟨Z3589,(R Z7517 u104 104),Z3589,Z3589⟩⟩,⟨⟨Z693,(R (R Z5083 u84 84) u90 90),Z693,Z693⟩,⟨Z1754,(R Z5676 u107 107),Z1754,Z1754⟩,⟨(R u120 Z2697 120),(R Z6568 u28 28),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4275 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z974,Z5243,Z974,Z974⟩,⟨(R u71 Z2016 71),Z6034,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3021 57),Z6868,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4492,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R Z5406 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6212,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3428,Z7199,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z574 76),(R Z4967 u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z5545 u93 93),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R Z2612 u118 118),Z6396,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3635,(R Z7590 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R (R Z5107 u84 84) u93 93),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1814,Z5777,Z1814,Z1814⟩,⟨(R Z2744 u61 61),Z6652,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3875⟩⟩,⟨⟨⟨Z141,(R Z4334 u107 107),Z141,Z141⟩,⟨Z1049,Z5290,Z1049,Z1049⟩,⟨(R u121 Z2119 121),Z6074,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3123 u108 108) u128 128),Z6898,(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4614 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 Z1228 120),Z5437,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u48 Z2408 48),(R Z6256 u28 28),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3472,Z7309,Z3472,Z3472⟩⟩,⟨⟨Z606,Z5000,Z606,Z606⟩,⟨(R Z1658 u128 128),(R Z5579 u93 93),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2646,Z6444,Z2646,Z2646⟩,⟨Z3691,(R Z7751 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u76 Z795 76),(R Z5136 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u44 Z1832 44),Z5833,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2848 u56 56),Z6712,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4155 u84 84) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,(R Z5196 u90 90),Z875,Z875⟩,⟨(R Z1894 u38 38),Z5970,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2947 57),Z6773,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z268,(R Z4392 u93 93),Z268,Z268⟩,⟨Z1103,(R (R Z5336 u90 90) u93 93),Z1103,Z1103⟩,⟨(R u44 Z2244 44),Z6122,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3326,Z6959,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z431 65),(R Z4908 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1369,(R Z5477 u107 107),Z1369,Z1369⟩,⟨(R u57 Z2518 57),Z6320,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3546,Z7416,Z3546,Z3546⟩⟩,⟨⟨Z663,(R (R Z5064 u84 84) u107 107),Z663,Z663⟩,⟨(R Z1738 u38 38),Z5626,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2670,Z6526,Z2670,Z2670⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4216,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z938,(R Z5223 u93 93),Z938,Z938⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z6006,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u121 Z2963 121),Z6826,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4447,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R (R Z5373 u90 90) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2318 u61 61),Z6176,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3385,Z7070,Z3385,Z3385⟩⟩,⟨⟨Z509,(R Z4944 u90 90),Z509,Z509⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5516 u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2582,(R Z6364 u28 28),Z2582,Z2582⟩,⟨Z3596,(R Z7530 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z701,(R Z5090 u84 84),Z701,Z701⟩,⟨Z1762,Z5696,Z1762,Z1762⟩,⟨(R u120 Z2704 120),(R Z6612 u104 104),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4284 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z982,Z5253,Z982,Z982⟩,⟨(R u71 Z2022 71),Z6042,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),Z6884,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z334,Z4507,Z334,Z334⟩,⟨Z1187,(R Z5419 u93 93),Z1187,Z1187⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6224,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3445,(R Z7217 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z580 76),(R Z4973 u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u63 (R u31 Z1568 31) 63),(R (R Z5551 u93 93) u107 107),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨Z2623,Z6406,Z2623,Z2623⟩,⟨Z3645,(R Z7595 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5113 u84 84) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1818,(R Z5790 u107 107),Z1818,Z1818⟩,⟨(R Z2767 u118 118),Z6666,(R Z2767 u118 118),(R Z2767 u118 118)⟩,Z3879⟩⟩,⟨⟨⟨Z164,Z4351,Z164,Z164⟩,⟨Z1072,(R (R Z5313 u90 90) u93 93),Z1072,Z1072⟩,⟨(R u44 Z2149 44),(R Z6084 u104 104),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z6911,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4636,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1244 57),Z5444,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u63 Z2418 63),Z6272,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3501,(R Z7322 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z620,Z5017,Z620,Z620⟩,⟨(R u1 Z1672 1),Z5590,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,(R Z6454 u28 28),Z2651,Z2651⟩,⟨Z3715,(R Z7825 u104 104),Z3715,Z3715⟩⟩,⟨⟨Z811,(R Z5152 u84 84),Z811,Z811⟩,⟨(R u44 Z1836 44),Z5864,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u120 Z2857 120),Z6719,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4131 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R (R Z5160 u84 84) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1854,Z5910,Z1854,Z1854⟩,⟨(R u120 Z2911 120),Z6745,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z194,(R Z4371 u93 93),Z194,Z194⟩,⟨Z1077,(R Z5319 u90 90),Z1077,Z1077⟩,⟨(R Z2185 u108 108),Z6100,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3209 126),Z6920,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4680,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1296,Z5450,Z1296,Z1296⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6288,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3515,(R Z7333 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z632,Z5034,Z632,Z632⟩,⟨(R u65 Z1698 65),(R Z5608 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,(R Z6474 u104 104),Z2658,Z2658⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4172 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z887,(R Z5206 u90 90),Z887,Z887⟩,⟨(R u102 Z1903 102),Z5980,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2952 121),(R Z6788 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4406 u93 93),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1113,(R Z5344 u90 90),Z1113,Z1113⟩,⟨(R u48 (R u44 Z2253 44) 48),(R Z6132 u28 28),(R u48 (R u44 Z2253 44) 48),(R u48 (R u44 Z2253 44) 48)⟩,⟨Z3355,(R Z7000 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z459,(R Z4917 u84 84),Z459,Z459⟩,⟨Z1381,Z5486,Z1381,Z1381⟩,⟨(R u121 Z2542 121),Z6338,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3564,Z7499,Z3564,Z3564⟩⟩,⟨⟨Z679,(R Z5071 u84 84),Z679,Z679⟩,⟨(R u102 Z1744 102),Z5648,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2681,(R Z6548 u28 28),Z2681,Z2681⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4247,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z964 u84 84),(R Z5231 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1987 7),Z6020,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6846 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4462,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),(R (R Z5384 u90 90) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2339,Z6188,Z2339,Z2339⟩,⟨Z3413,(R Z7153 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z519,Z4954,Z519,Z519⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5524 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2589,Z6378,Z2589,Z2589⟩,⟨Z3615,Z7572,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z707 7),(R Z5097 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1789,(R Z5757 u107 107),Z1789,Z1789⟩,⟨Z2722,(R Z6634 u104 104),Z2722,Z2722⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4308 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z994 u28 28),Z5272,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2083,Z6052,Z2083,Z2083⟩,⟨(R u121 Z3059 121),Z6889,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4583,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1207 u56 56),(R Z5426 u93 93),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6236,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3454,Z7275,Z3454,Z3454⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z4982 u107 107),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1643,(R Z5561 u93 93),Z1643,Z1643⟩,⟨Z2635,Z6420,Z2635,Z2635⟩,⟨Z3663,(R Z7645 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R Z754 u95 95),(R Z5121 u84 84),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1824,(R Z5807 u107 107),Z1824,Z1824⟩,⟨(R u62 Z2781 62),(R Z6680 u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4139 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),(R Z5170 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1867 u104 104),Z5956,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),Z6758,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4382 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1083,(R Z5325 u90 90),Z1083,Z1083⟩,⟨(R u44 Z2191 44),Z6108,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z6927 u104 104),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4703,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5467,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u48 Z2463 48),Z6300,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3522,(R Z7355 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R Z650 u93 93),Z5052,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1704 65),Z5613,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2662,Z6492,Z2662,Z2662⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4191 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5212,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u102 Z1957 102),Z5988,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2956 121),Z6799,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4416 u93 93),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1124 u118 118),(R Z5353 u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2295,Z6148,Z2295,Z2295⟩,⟨Z3373,Z7024,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z470 76),Z4931,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1391,Z5501,Z1391,Z1391⟩,⟨(R u121 Z2550 121),Z6350,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3570,Z7510,Z3570,Z3570⟩⟩,⟨⟨Z687,(R (R Z5078 u84 84) u90 90),Z687,Z687⟩,⟨(R u102 Z1751 102),(R Z5672 u107 107),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u120 Z2693 120),(R Z6560 u28 28),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4260 u90 90) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,(R Z5238 u107 107),Z969,Z969⟩,⟨(R u7 Z1995 7),Z6029,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6864 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4478 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),(R Z5391 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2346,(R Z6196 u28 28),Z2346,Z2346⟩,⟨Z3424,Z7176,Z3424,Z3424⟩⟩,⟨⟨Z531,Z4962,Z531,Z531⟩,⟨(R u31 Z1554 31),(R Z5530 u93 93),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R Z2608 u118 118),Z6390,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3620,Z7577,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5103 u84 84) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1797,Z5766,Z1797,Z1797⟩,⟨Z2738,Z6646,Z2738,Z2738⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4319,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,(R Z5283 u107 107),Z1044,Z1044⟩,⟨(R u57 Z2095 57),(R Z6062 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3118 u108 108) u128 128),Z6894,(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4602 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1222,Z5433,Z1222,Z1222⟩,⟨(R u48 Z2402 48),Z6248,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3469,Z7300,Z3469,Z3469⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4992,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R (R Z1655 u95 95) u128 128),(R Z5573 u93 93),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,⟨Z2643,(R Z6430 u104 104),Z2643,Z2643⟩,⟨Z3670,(R Z7713 u104 104),Z3670,Z3670⟩⟩,⟨⟨(R u76 Z785 76),(R Z5132 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1828,Z5826,Z1828,Z1828⟩,⟨Z2837,(R Z6688 u104 104),Z2837,Z2837⟩,(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4151 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z859,(R Z5193 u90 90),Z859,Z859⟩,⟨Z1885,Z5964,Z1885,Z1885⟩,⟨(R u57 Z2941 57),Z6766,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4388 u93 93) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1098 u30 30),(R (R (R Z5331 u90 90) u93 93) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u44 Z2198 44),Z6116,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3319,Z6934,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z427 65),(R Z4904 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u31 Z1358 31),(R Z5473 u107 107),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2507,(R Z6310 u28 28),Z2507,Z2507⟩,⟨Z3531,(R Z7401 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z654,(R Z5060 u84 84),Z654,Z654⟩,⟨Z1726,(R Z5620 u107 107),Z1726,Z1726⟩,⟨Z2666,(R Z6516 u104 104),Z2666,Z2666⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4203,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,Z5218,Z917,Z917⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6000,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u121 Z2960 121),(R Z6813 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4435 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1128 u118 118),(R Z5358 u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2310,Z6168,Z2310,Z2310⟩,⟨Z3380,Z7056,Z3380,Z3380⟩⟩,⟨⟨Z484,(R Z4939 u90 90),Z484,Z484⟩,⟨Z1427,(R (R Z5512 u93 93) u107 107),Z1427,Z1427⟩,⟨Z2576,Z6358,Z2576,Z2576⟩,⟨Z3591,(R Z7523 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z695,(R (R Z5086 u84 84) u90 90),Z695,Z695⟩,⟨(R u102 Z1755 102),(R Z5678 u107 107),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u120 Z2698 120),Z6602,(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4278 u90 90) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z976,Z5248,Z976,Z976⟩,⟨(R u71 Z2018 71),Z6036,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),Z6871,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4494,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),(R Z5410 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 Z2354 62),(R Z6214 u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3430,Z7203,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z575 76),(R Z4969 u93 93),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u63 (R u31 Z1562 31) 63),(R Z5546 u93 93),(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨Z2613,Z6398,Z2613,Z2613⟩,⟨Z3641,(R Z7591 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5109 u84 84) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1815 u107 107),Z5779,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2761,(R Z6654 u104 104),Z2761,Z2761⟩,Z3876⟩⟩,⟨⟨⟨Z160,(R Z4336 u107 107),Z160,Z160⟩,⟨Z1056,Z5301,Z1056,Z1056⟩,⟨(R u121 Z2126 121),Z6076,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6899,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4616 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1229 u84 84),Z5438,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6262,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3489,(R Z7310 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z609,Z5013,Z609,Z609⟩,⟨Z1659,(R Z5582 u93 93),Z1659,Z1659⟩,⟨Z2647,Z6446,Z2647,Z2647⟩,⟨Z3696,(R Z7767 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5148 u84 84) u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u44 Z1833 44),Z5853,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u120 Z2852 120),Z6713,(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4160 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z876,(R Z5198 u90 90),Z876,Z876⟩,⟨Z1897,Z5972,Z1897,Z1897⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6774 u104 104),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4399 u93 93),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1104,(R (R Z5338 u90 90) u93 93),Z1104,Z1104⟩,⟨(R u44 Z2245 44),Z6124,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3328,(R Z6961 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z436,(R Z4909 u84 84),Z436,Z436⟩,⟨Z1370,(R Z5479 u107 107),Z1370,Z1370⟩,⟨(R u57 Z2522 57),Z6324,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3547,Z7471,Z3547,Z3547⟩⟩,⟨⟨(R Z675 u30 30),(R Z5065 u84 84),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u102 Z1739 102),Z5627,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2674,Z6528,Z2674,Z2674⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4220 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z940,(R Z5225 u93 93),Z940,Z940⟩,⟨Z1977,Z6008,Z1977,Z1977⟩,⟨(R u121 Z2964 121),(R Z6829 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4448,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5374 u90 90),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R Z2319 u61 61),Z6178,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3386,Z7075,Z3386,Z3386⟩⟩,⟨⟨(R Z514 u12 12),(R Z4946 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u31 Z1458 31),(R Z5517 u93 93),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨Z2583,Z6370,Z2583,Z2583⟩,⟨Z3609,(R Z7547 u104 104),Z3609,Z3609⟩⟩,⟨⟨Z702,(R Z5092 u84 84),Z702,Z702⟩,⟨Z1765,Z5700,Z1765,Z1765⟩,⟨Z2706,Z6620,Z2706,Z2706⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4291 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z983,Z5256,Z983,Z983⟩,⟨(R u71 Z2023 71),Z6044,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),Z6885,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4508,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1193,(R Z5421 u93 93),Z1193,Z1193⟩,⟨(R u62 Z2367 62),Z6226,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3446,Z7224,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z583 76),(R Z4974 u93 93),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u31 Z1574 31),(R (R Z5554 u93 93) u107 107),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2626,Z6408,Z2626,Z2626⟩,⟨Z3647,(R Z7596 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z740 71),(R Z5115 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1819,(R Z5791 u107 107),Z1819,Z1819⟩,⟨(R Z2769 u118 118),Z6668,(R Z2769 u118 118),(R Z2769 u118 118)⟩,Z3880⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4352,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1073 u93 93),(R Z5314 u90 90),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u44 Z2151 44),Z6090,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 Z3198 126),Z6916,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z386 u104 104),Z4641,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u57 Z1245 57),(R Z5445 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z6274 u104 104),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3503,Z7325,Z3503,Z3503⟩⟩,⟨⟨Z621,Z5019,Z621,Z621⟩,⟨(R u65 Z1689 65),Z5592,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2652,(R Z6456 u28 28),Z2652,Z2652⟩,Z3733⟩,⟨⟨(R u1 Z814 1),(R Z5153 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1837,Z5874,Z1837,Z1837⟩,⟨(R u120 Z2858 120),Z6724,(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4132 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R (R Z5163 u84 84) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1860,Z5922,Z1860,Z1860⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z6748,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4372 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R Z5321 u90 90),Z1079,Z1079⟩,⟨(R Z2186 u108 108),Z6102,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6921,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u1 Z404 1),Z4687,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5452,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6292,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3517,(R Z7338 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R Z646 u93 93),Z5043,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1700 65),Z5609,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,(R Z6476 u104 104),Z2659,Z2659⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4176 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,(R Z5208 u93 93),Z897,Z897⟩,⟨(R u102 Z1905 102),Z5982,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2953 121),Z6790,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z290,(R Z4407 u93 93),Z290,Z290⟩,⟨Z1114,(R Z5346 u90 90),Z1114,Z1114⟩,⟨(R u48 (R u44 Z2254 44) 48),Z6138,(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,⟨Z3357,(R Z7017 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R Z462 u12 12),(R Z4919 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1388 u95 95),Z5494,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u121 Z2544 121),Z6340,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3566,Z7501,Z3566,Z3566⟩⟩,⟨⟨Z680,(R (R Z5073 u84 84) u90 90),Z680,Z680⟩,⟨Z1746,(R Z5663 u107 107),Z1746,Z1746⟩,⟨Z2682,(R (R Z6550 u28 28) u104 104),Z2682,Z2682⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4248,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z966 u84 84),(R Z5233 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1990 7),Z6022,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6856,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4463,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R (R Z5385 u90 90) u107 107),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2342,Z6190,Z2342,Z2342⟩,⟨Z3415,Z7173,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z520 76),Z4956,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u126 Z1541 126),(R Z5526 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2590,Z6380,Z2590,Z2590⟩,⟨Z3616,(R Z7573 u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z710 7),(R Z5098 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1790,(R Z5759 u107 107),Z1790,Z1790⟩,⟨Z2729,(R Z6636 u104 104),Z2729,Z2729⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4313 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z996 u28 28),Z5275,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u57 Z2086 57),Z6054,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3071,Z6890,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z340 7),Z4584,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1210,(R Z5427 u93 93),Z1210,Z1210⟩,⟨(R u126 Z2393 126),Z6238,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3455,Z7290,Z3455,Z3455⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4983,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1644,(R Z5562 u93 93),Z1644,Z1644⟩,⟨Z2637,Z6422,Z2637,Z2637⟩,⟨Z3665,(R Z7651 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z758,(R Z5123 u84 84),Z758,Z758⟩,⟨Z1825,(R Z5809 u107 107),Z1825,Z1825⟩,⟨(R u62 Z2790 62),(R Z6682 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4140 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R Z5178 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5958,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z6759 u104 104),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4383 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,(R (R Z5327 u90 90) u93 93),Z1088,Z1088⟩,⟨(R u44 Z2194 44),Z6110,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6929,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4704,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,Z5468,Z1341,Z1341⟩,⟨(R u48 (R u44 Z2465 44) 48),Z6302,(R u48 (R u44 Z2465 44) 48),(R u48 (R u44 Z2465 44) 48)⟩,⟨Z3524,(R Z7356 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z5057 u84 84) u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1706,Z5615,Z1706,Z1706⟩,⟨Z2663,Z6508,Z2663,Z2663⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4196,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z913 u84 84),(R Z5213 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u102 Z1959 102),(R Z5990 u28 28),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u121 Z2957 121),Z6806,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z294,Z4424,Z294,Z294⟩,⟨(R Z1125 u118 118),(R (R Z5354 u90 90) u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2297,(R Z6150 u104 104),Z2297,Z2297⟩,⟨Z3375,Z7035,Z3375,Z3375⟩⟩,⟨⟨Z473,Z4933,Z473,Z473⟩,⟨(R Z1392 u95 95),Z5504,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u121 Z2551 121),Z6352,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3572,Z7511,Z3572,Z3572⟩⟩,⟨⟨Z689,(R (R (R Z5079 u84 84) u90 90) u107 107),Z689,Z689⟩,⟨Z1752,(R Z5674 u107 107),Z1752,Z1752⟩,⟨Z2694,(R Z6562 u28 28),Z2694,Z2694⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4263 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z971,Z5239,Z971,Z971⟩,⟨(R u7 Z1996 7),Z6030,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6866,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4480 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),(R Z5392 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2347,Z6202,Z2347,Z2347⟩,⟨Z3425,Z7185,Z3425,Z3425⟩⟩,⟨⟨(R Z545 u107 107),Z4964,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R (R Z5542 u93 93) u107 107),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2610,Z6392,Z2610,Z2610⟩,⟨Z3632,(R Z7578 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R (R Z5105 u84 84) u93 93),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1803,Z5774,Z1803,Z1803⟩,⟨(R Z2740 u61 61),Z6648,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4322,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,Z5286,Z1046,Z1046⟩,⟨(R u121 Z2115 121),Z6070,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3120 u108 108) u128 128),Z6895,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4603 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u120 Z1223 120),(R Z5434 u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6252,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3470,Z7307,Z3470,Z3470⟩⟩,⟨⟨Z599,(R Z4993 u107 107),Z599,Z599⟩,⟨(R (R Z1656 u95 95) u128 128),(R Z5575 u93 93),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,⟨Z2644,(R Z6432 u104 104),Z2644,Z2644⟩,⟨Z3689,(R Z7741 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z787,(R Z5133 u84 84),Z787,Z787⟩,⟨(R u44 Z1829 44),Z5828,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u63 Z2839 63),Z6704,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4152 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,(R (R Z5194 u90 90) u93 93),Z864,Z864⟩,⟨Z1888,Z5966,Z1888,Z1888⟩,⟨(R u57 Z2945 57),Z6767,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z247,(R Z4390 u93 93),Z247,Z247⟩,⟨(R Z1101 u30 30),(R (R Z5332 u90 90) u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2207,Z6118,Z2207,Z2207⟩,⟨Z3322,Z6939,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4905 u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u31 Z1359 31),(R Z5475 u107 107),(R u31 Z1359 31),(R u31 Z1359 31)⟩,⟨(R u57 Z2509 57),(R Z6312 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3534,Z7411,Z3534,Z3534⟩⟩,⟨⟨Z657,(R Z5061 u84 84),Z657,Z657⟩,⟨Z1732,(R Z5621 u107 107),Z1732,Z1732⟩,⟨Z2668,Z6522,Z2668,Z2668⟩,Z3784⟩⟩,⟨⟨⟨Z35,Z4205,Z35,Z35⟩,⟨Z921,Z5220,Z921,Z921⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6002,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u121 Z2961 121),Z6818,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4436 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1129,(R Z5359 u90 90),Z1129,Z1129⟩,⟨Z2313,Z6172,Z2313,Z2313⟩,⟨Z3382,Z7061,Z3382,Z3382⟩⟩,⟨⟨(R Z491 u90 90),(R Z4940 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u76 Z1430 76),(R Z5513 u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2579,Z6360,Z2579,Z2579⟩,⟨Z3593,(R Z7528 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z699,(R (R Z5088 u84 84) u93 93),Z699,Z699⟩,⟨(R u102 Z1756 102),Z5685,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2700,Z6606,Z2700,Z2700⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4279 u90 90) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z977,(R Z5249 u107 107),Z977,Z977⟩,⟨(R u71 Z2019 71),Z6038,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6875 u104 104),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z332 71),Z4495,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R Z5413 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 Z2358 62),(R Z6216 u104 104),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3441,Z7208,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4970 u93 93) u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u63 (R u31 Z1563 31) 63),(R Z5547 u93 93),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨Z2619,Z6400,Z2619,Z2619⟩,⟨Z3642,(R (R Z7592 u28 28) u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R (R Z5110 u84 84) u93 93),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R Z1816 u107 107),Z5781,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2764,(R Z6656 u104 104),Z2764,Z2764⟩,Z3877⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4340,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1062,Z5305,Z1062,Z1062⟩,⟨(R u121 Z2128 121),Z6080,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6900,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4628,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1239 57),Z5439,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u63 Z2413 63),Z6264,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3498,Z7318,Z3498,Z3498⟩⟩,⟨⟨Z615,Z5015,Z615,Z615⟩,⟨(R u1 Z1663 1),Z5588,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2648,Z6448,Z2648,Z2648⟩,⟨Z3708,(R Z7798 u104 104),Z3708,Z3708⟩⟩,⟨⟨(R u76 Z801 76),(R Z5149 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1834,Z5855,Z1834,Z1834⟩,⟨(R u120 Z2854 120),Z6714,(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4167 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z877,(R (R Z5199 u90 90) u107 107),Z877,Z877⟩,⟨(R u102 Z1899 102),Z5974,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2949 121),Z6776,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4400 u93 93),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1105,(R Z5340 u90 90),Z1105,Z1105⟩,⟨(R u48 (R u44 Z2247 44) 48),Z6126,(R u48 (R u44 Z2247 44) 48),(R u48 (R u44 Z2247 44) 48)⟩,⟨Z3351,Z6968,Z3351,Z3351⟩⟩,⟨⟨Z440,(R Z4911 u84 84),Z440,Z440⟩,⟨Z1375,Z5482,Z1375,Z1375⟩,⟨(R u121 Z2535 121),Z6328,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3550,Z7489,Z3550,Z3550⟩⟩,⟨⟨(R Z676 u30 30),(R Z5067 u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1740,Z5628,Z1740,Z1740⟩,⟨Z2675,(R Z6538 u28 28),Z2675,Z2675⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4232,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z942,(R (R Z5226 u93 93) u107 107),Z942,Z942⟩,⟨(R u7 Z1981 7),(R Z6010 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2965,(R Z6841 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u71 Z319 71),Z4451,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),(R Z5376 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2320 u61 61),Z6180,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3388,(R Z7085 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z515 u12 12),(R Z4950 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u31 Z1459 31),(R Z5519 u93 93),(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨Z2584,Z6372,Z2584,Z2584⟩,⟨Z3610,Z7550,Z3610,Z3610⟩⟩,⟨⟨Z703,(R (R Z5093 u84 84) u107 107),Z703,Z703⟩,⟨Z1773,Z5703,Z1773,Z1773⟩,⟨(R u120 Z2709 120),Z6622,(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4292 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z986,(R Z5268 u107 107),Z986,Z986⟩,⟨(R Z2024 u104 104),Z6046,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3034 57),Z6886,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4554 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1203,(R (R Z5422 u93 93) u107 107),Z1203,Z1203⟩,⟨(R u126 Z2380 126),Z6228,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3447,(R Z7250 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u76 Z584 76),(R Z4975 u93 93),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1606,(R (R Z5555 u93 93) u107 107),Z1606,Z1606⟩,⟨Z2631,(R Z6409 u28 28),Z2631,Z2631⟩,⟨Z3649,(R Z7613 u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z742 71),(R Z5117 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u44 Z1820 44),(R Z5794 u107 107),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2770 u118 118),Z6670,(R Z2770 u118 118),(R Z2770 u118 118)⟩,Z3881⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4354,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1074 u93 93),(R Z5315 u90 90),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2161,Z6092,Z2161,Z2161⟩,⟨(R u126 Z3199 126),Z6917,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z387,Z4643,Z387,Z387⟩,⟨(R u57 Z1248 57),Z5446,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6276 u104 104),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3505,Z7326,Z3505,Z3505⟩⟩,⟨⟨Z623,(R Z5021 u107 107),Z623,Z623⟩,⟨(R u65 Z1692 65),Z5593,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2655,Z6464,Z2655,Z2655⟩,Z3735⟩,⟨⟨(R u1 Z817 1),(R Z5155 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u44 Z1838 44),Z5890,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2863,Z6728,Z2863,Z2863⟩,(R Z4124 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35755 ok35755)
