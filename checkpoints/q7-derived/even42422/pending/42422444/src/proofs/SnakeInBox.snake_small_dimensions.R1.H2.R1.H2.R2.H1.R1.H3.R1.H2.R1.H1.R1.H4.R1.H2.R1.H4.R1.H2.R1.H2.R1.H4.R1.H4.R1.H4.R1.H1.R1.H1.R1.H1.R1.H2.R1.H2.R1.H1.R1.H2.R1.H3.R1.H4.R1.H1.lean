import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s37894 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359079) (lf 57349) (lf 57349)) (node (lf 2885984291) (lf 918828887084204072) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745223) (lf 8486511196778003169364) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108016365787996326) (lf 1044936278552674324) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 42334217805837) (lf 100059182333959) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460059277) (lf 7527091331768779194412) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040714443) (lf 720658412878430230) (lf 16040714443) (lf 16040714443)) (node (lf 8523800679) (lf 828759099465662500) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013723795) (lf 981890277923356683) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 918834384642572342) (lf 65424633159703) (lf 65424633159703)) (node (lf 14161600663) (lf 104465953783870) (lf 14161600663) (lf 14161600663)) (lf 3162383)) (node (node (lf 103914386186389) (lf 1035913683047612444) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926222913568) (lf 1008911876090298432) (lf 175926222913568) (lf 175926222913568)) (node (lf 12913288357932669026334) (lf 828750301761896460) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3473723))) (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 100064014286888) (lf 1368103) (lf 1368103)) (node (lf 14698520779) (lf 82472499896342) (lf 14698520779) (lf 14698520779)) (node (lf 16644907238) (lf 7969714098252183502870) (lf 16644907238) (lf 16644907238))) (node (node (lf 139275) (lf 136348502523944) (lf 139275) (lf 139275)) (node (lf 4228243495) (lf 7822284272944942678060) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556881) (lf 891797397742075930) (lf 123709085556881) (lf 123709085556881)) (node (lf 136905775456473) (lf 7969885243834116915238) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 116558702747794) (lf 126453166161992) (lf 116558702747794) (lf 116558702747794)) (node (lf 7010591510958326464662) (lf 954863185017077814) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901717) (lf 891820487486259268) (lf 8120901717) (lf 8120901717)) (lf 3195163)) (node (node (lf 1302559) (lf 8264961085922410414108) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595545776) (lf 9150566950839874437184) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1585320401457315920) (lf 972878683977744396) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3227973))) (node (node (node (lf 11074084997) (lf 3408255) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128485) (lf 105561572507688) (lf 57727649128485) (lf 57727649128485)) (node (lf 12249124496039062568972) (lf 675616919046504460) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449976937) (lf 7674611231267590848538) (lf 7449976937) (lf 7449976937))) (node (node (lf 1695879) (lf 100059450884103) (lf 1695879) (lf 1695879)) (node (lf 4362477615) (lf 9150503889449974857772) (lf 4362477615) (lf 4362477615)) (node (lf 14698569923) (lf 1044923083607834656) (lf 14698569923) (lf 14698569923)) (node (lf 2105565) (lf 8560145030894435418160) (lf 2105565) (lf 2105565))) (node (node (lf 153937533730836) (lf 1035944471588290644) (lf 153937533730836) (lf 153937533730836)) (node (lf 11585104751532957909018) (lf 1116998268757737530) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12765696388194831515674) (lf 1071975467697684568) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3211559)) (node (node (lf 14966579355) (lf 8486367050803601473564) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 1035944469373550664) (lf 14161633475) (lf 14161633475)) (node (lf 141302345441489) (lf 6051252713483388846100) (lf 141302345441489) (lf 141302345441489)) (lf 3375437))) (node (node (node (lf 79174032212100) (lf 85770967253020) (lf 79174032212100) (lf 79174032212100)) (node (lf 59926672416811) (lf 1035944469373550632) (lf 59926672416811) (lf 59926672416811)) (node (lf 1695823) (lf 720657313366802452) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 7674638256163890004000) (lf 974931) (lf 974931))) (node (node (lf 10805715081) (lf 112159246352442) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 100060390441014) (lf 1466419) (lf 1466419)) (node (lf 990910679573217476) (lf 999890385868931110) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3293443) (lf 1044949475108126800) (lf 3293443) (lf 3293443))) (node (node (lf 981870491076804746) (lf 123153758814219) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 96111964126363120197550110) (lf 1035944469373550650) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853149) (lf 8191020978444014092300) (lf 14832853149) (lf 14832853149)) (lf 3178801)) (node (node (lf 6510092321) (lf 8486457122796149047324) (lf 6510092321) (lf 6510092321)) (node (lf 56629748359235) (lf 9150539935839179931724) (lf 56629748359235) (lf 56629748359235)) (node (lf 1892455) (lf 7305658332095684329492) (lf 1892455) (lf 1892455)) (lf 3359067)))) (node (node (node (node (lf 286731) (lf 3285391) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 1035922479140667432) (lf 11476967587) (lf 11476967587)) (node (lf 57730333810761) (lf 1035944470984310868) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908841) (lf 7674728321559367811092) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017453136398098442) (lf 9060286504) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 846773498580123812) (lf 9150404810258172526636) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1712209) (lf 792716006916489238) (lf 1712209) (lf 1712209)) (node (lf 2040055) (lf 828755801064947750) (lf 2040055) (lf 2040055))) (node (node (lf 7748434236364146507923) (lf 1116998268757737479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091763) (lf 1035927976699035702) (lf 105015777091763) (lf 105015777091763)) (node (lf 1108007568621060294) (lf 114361558433872) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3293455)) (node (node (lf 103914654638229) (lf 7527046286976412385308) (lf 103914654638229) (lf 103914654638229)) (node (lf 141300197744825) (lf 7822338327135587500096) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025195727) (lf 828752500785184780) (lf 123710025195727) (lf 123710025195727)) (lf 3244351))) (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 116553870164008) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8043708269824413548682) (lf 792714906532446228) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15973564586) (lf 7305703369191469744150) (lf 15973564586) (lf 15973564586))) (node (node (lf 647179) (lf 9329164328) (lf 647179) (lf 647179)) (node (lf 11879702695) (lf 9150449846254446313516) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322190992) (lf 999883788799164442) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303956185273) (lf 828759099868315690) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1237015) (lf 954875276826345483) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 8486511180285328752694) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901705) (lf 1044942874817134660) (lf 8120901705) (lf 8120901705)) (lf 3391773)) (node (node (lf 6375612447) (lf 85766739279900) (lf 6375612447) (lf 6375612447)) (node (lf 9445602263833815416992) (lf 1008911878103760960) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 123710025212121) (lf 7674755338759085572108) (lf 123710025212121) (lf 123710025212121)) (lf 3260743))) (node (node (node (lf 13221601413) (lf 94567060045835) (lf 13221601413) (lf 13221601413)) (node (lf 1333122667527872548) (lf 123151745351720) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 114912724082829) (lf 747674513084563468) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449944113) (lf 7674701303260138422298) (lf 7449944113) (lf 7449944113))) (node (node (lf 7600842271574581133446) (lf 100064618414134) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288702993) (lf 8486457131592242069548) (lf 3288702993) (lf 3288702993)) (node (lf 1531272257522516036) (lf 101166076723236) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 69826438225983) (lf 8781623053369664536624) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 50031738724379) (lf 116557293273172) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559197) (lf 119852807815226) (lf 12953559197) (lf 12953559197)) (node (lf 122610245066955) (lf 5903624713299868942348) (lf 122610245066955) (lf 122610245066955)) (lf 3326247)) (node (node (lf 8191210140627843104918) (lf 954848888547246108) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 42336097181701) (lf 1035947767908483144) (lf 42336097181701) (lf 42336097181701)) (node (lf 9445746397716005191888) (lf 7674566191972782178324) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3490125))) (node (node (node (lf 9664798854) (lf 954848888546885643) (lf 9664798854) (lf 9664798854)) (node (lf 59926672416805) (lf 1035947767908483112) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302214727) (lf 792714907404861460) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 936849888300892192) (lf 811091) (lf 811091))) (node (node (lf 14027071633) (lf 119852807700487) (lf 14027071633) (lf 14027071633)) (node (lf 417811) (lf 1008906378532044854) (lf 417811) (lf 417811)) (node (lf 990910679573102740) (lf 891806193835098154) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3416479) (lf 7969930293024530235454) (lf 3416479) (lf 3416479))) (node (node (lf 18143888236557) (lf 1117019160754192486) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691372703) (lf 1035947767908483130) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832804045) (lf 7453160222693544607756) (lf 14832804045) (lf 14832804045)) (lf 3391797)) (node (node (lf 123708011454623) (lf 8486484144393913319452) (lf 123708011454623) (lf 123708011454623)) (node (lf 12027736542807803314182) (lf 9150566957436944203852) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108203214782563847118798886) (lf 8560036929110215540756) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490139)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 864791188308672552) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 1008926171754922074) (lf 1663051) (lf 1663051)) (node (lf 66527500755017) (lf 7969903248337021779988) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 95118293049477) (lf 116553870016523) (lf 95118293049477) (lf 95118293049477)) (node (lf 846773498580074636) (lf 918828887084318764) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 53331750395977) (lf 891795198718820374) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023607) (lf 891813892429758502) (lf 2023607) (lf 2023607))) (node (node (lf 5704491029) (lf 112159246352456) (lf 5704491029) (lf 5704491029)) (node (lf 101717107859607) (lf 8043699250522946633782) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568620961942) (lf 130854232850542) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3277079)) (node (node (lf 103914386137229) (lf 9150359765465805717532) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557171377) (lf 918839885556187200) (lf 106115557171377) (lf 106115557171377)) (node (lf 14967070927) (lf 7453232280287582666764) (lf 14967070927) (lf 14967070927)) (lf 3375425))) (node (node (node (lf 1409392645) (lf 3391869) (lf 1409392645) (lf 1409392645)) (node (lf 819750800901554310) (lf 8456192040) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928551710789) (lf 792723702625468452) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315497005) (lf 936849887629803542) (lf 7315497005) (lf 7315497005))) (node (node (lf 1302673) (lf 918828891043889196) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 981879282807144492) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 101165808287776) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410315186360) (lf 882806693846089776) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 819742003734659206) (lf 1035940071326973963) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136352328261814) (lf 1035927978309894198) (lf 136352328261814) (lf 136352328261814)) (node (lf 136904298930389) (lf 1044943974328762438) (lf 136904298930389) (lf 136904298930389)) (lf 3522845)) (node (node (lf 6375596055) (lf 1008892084880883740) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 954875276826345544) (lf 5033746499) (lf 5033746499)) (node (lf 141302345490649) (lf 7969930265536739541004) (lf 141302345490649) (lf 141302345490649)) (lf 3424585))) (node (node (node (lf 1105927) (lf 123154362793995) (lf 1105927) (lf 1105927)) (node (lf 10994520702000933650442) (lf 954875276826345512) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912724033677) (lf 882782501905924108) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315529777) (lf 8781587012478017601562) (lf 7315529777) (lf 7315529777))) (node (node (lf 5435957261) (lf 1008906381149601846) (lf 5435957261) (lf 5435957261)) (node (lf 91880723694654925561987088) (lf 9150566939844758159404) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1531272257522401300) (lf 1044925282631090212) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 14093884496544365527102) (lf 1071961177267748926) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 85232590957989897410068490) (lf 1117012562409111563) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244535) (lf 8456306746) (lf 35738356244535) (lf 35738356244535)) (node (lf 999920078253867210) (lf 6493920523659648335884) (lf 999920078253867210) (lf 999920078253867210)) (lf 3522857)) (node (node (lf 4362346527) (lf 1116978477548503068) (lf 4362346527) (lf 4362346527)) (node (lf 13758931139) (lf 1117015860944044104) (lf 13758931139) (lf 13758931139)) (node (lf 9445746397715736690848) (lf 6125057704176870785044) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3260753))) (node (node (node (lf 221195) (lf 1008892084880637963) (lf 221195) (lf 221195)) (node (lf 11068532859376786292748) (lf 1117015860944044072) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449731143) (lf 891794099207192596) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 7969849211738563002400) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 136348502523962) (lf 1543675923) (lf 1543675923)) (node (lf 100067571941522) (lf 864791188845625398) (lf 100067571941522) (lf 100067571941522)) (node (lf 14967054535) (lf 101166882029616) (lf 14967054535) (lf 14967054535)) (node (lf 3547567) (lf 8191327254005001420868) (lf 3547567) (lf 3547567))) (node (node (lf 1279039888305635348) (lf 819740897712603164) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105565935485086) (lf 1117015860944044090) (lf 105565935485086) (lf 105565935485086)) (node (lf 1826911) (lf 7010456379322219577356) (lf 1826911) (lf 1826911)) (lf 3522869)) (node (node (lf 864779649745649808) (lf 9150593952646429409308) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15503777987) (lf 1008918475173527628) (lf 15503777987) (lf 15503777987)) (node (lf 131407277777063) (lf 7969786154746709934100) (lf 131407277777063) (lf 131407277777063)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 1335429) (lf 1335429)) (node (lf 10773096719422698307588) (lf 981884780365135912) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 120410416455883) (lf 9150621011627589025888) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121032745) (lf 8781587009179482718228) (lf 8121032745) (lf 8121032745))) (node (node (lf 7526974222789667537028) (lf 123151745089547) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228259887) (lf 1116987273641410604) (lf 4228259887) (lf 4228259887)) (node (lf 6510223433) (lf 999881589775908886) (lf 6510223433) (lf 6510223433)) (node (lf 206716307161176) (lf 999900283486847014) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 117108525670547) (lf 123151745351687) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642841239) (lf 8043735279319965663286) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769429) (lf 972881982244192318) (lf 66526963769429) (lf 66526963769429)) (lf 3424537)) (node (node (lf 8117414157133615939732) (lf 819740898920677404) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 141300197695665) (lf 9150539929242110165056) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332690018385) (lf 7453277316283856453644) (lf 53332690018385) (lf 53332690018385)) (lf 3506497))) (node (node (node (lf 4630683653) (lf 3506557) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 981890277923356712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162573) (lf 118759604838488) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523735087) (lf 828750302701420570) (lf 8523735087) (lf 8523735087))) (node (node (lf 1433739) (lf 1008900880973791243) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 94566456295468) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 909815094786474016) (lf 14295916691) (lf 14295916691)) (node (lf 1007707) (lf 999900284157935664) (lf 1007707) (lf 1007707))) (node (node (lf 5972959253) (lf 112158642372619) (lf 5972959253) (lf 5972959253)) (node (lf 16644571321) (lf 954868679756480570) (lf 16644571321) (lf 16644571321)) (node (lf 52232909840411) (lf 1044949471886901328) (lf 52232909840411) (lf 52232909840411)) (lf 3178789)) (node (node (lf 12819112095) (lf 7527136358968959959068) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 1117004865827602504) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490593) (lf 5903651739295679725588) (lf 141302345490593) (lf 141302345490593)) (lf 3195211))) (node (node (node (lf 1122439) (lf 85765799510023) (lf 1122439) (lf 1122439)) (node (lf 783720904639398026) (lf 1117004865827602472) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 936861435992506508) (lf 972854494453497868) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1657385143260282928) (lf 828759099197227040) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 9731940489) (lf 100064014286859) (lf 9731940489) (lf 9731940489)) (node (lf 105564995961004) (lf 1008900882987483180) (lf 105564995961004) (lf 105564995961004)) (node (lf 121510599237829) (lf 882796795557085222) (lf 121510599237829) (lf 121510599237829)) (node (lf 141303889002688) (lf 1044943977549987910) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 120407194820755) (lf 1035951066443415563) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823350956079) (lf 1117004865827602490) (lf 69823350956079) (lf 69823350956079)) (node (lf 999919527894007962) (lf 7305577262904345001996) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309867)) (node (node (lf 6509830173) (lf 9150503880653881835548) (lf 6509830173) (lf 6509830173)) (node (lf 13758931077) (lf 136347898544200) (lf 13758931077) (lf 13758931077)) (node (lf 1900708) (lf 6494001592850987663380) (lf 1900708) (lf 1900708)) (lf 3424597))) (node (node (node (lf 1269899) (lf 1116978477548142603) (lf 1269899) (lf 1269899)) (node (lf 103915728511147) (lf 136347898544168) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966989007) (lf 999880490264281108) (lf 14966989007) (lf 14966989007)) (node (lf 2023543) (lf 7969903254934091546656) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 105562444988480) (lf 10403094675) (lf 10403094675)) (node (lf 20669825044) (lf 8265006136212335362102) (lf 20669825044) (lf 20669825044)) (node (lf 14564253847) (lf 936845488643768368) (lf 14564253847) (lf 14564253847)) (node (lf 3244301) (lf 8781623070961850581072) (lf 3244301) (lf 3244301))) (node (node (lf 88521223397525) (lf 918820090991149084) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356162593) (lf 136347898544186) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825498701855) (lf 7969687071156861091852) (lf 69825498701855) (lf 69825498701855)) (lf 3522871)) (node (node (lf 1008911880453079184) (lf 1116978477951549468) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 48933166964805) (lf 8265123246295321624660) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805726941351) (lf 891813891221798932) (lf 135805726941351) (lf 135805726941351)) (lf 3440993))))) (node (node (node (node (node (lf 155653) (lf 3408231) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 954857684640038952) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852101) (lf 9150593983432754987092) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071984270166769830) (lf 1071957876316946452) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 80999653353768227677749252) (lf 100059182333963) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 7822239236948668891180) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 738672811387944982) (lf 14966972615) (lf 14966972615)) (node (lf 8523800631) (lf 7674638258362913259556) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161207443) (lf 981890281211904064) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 954863182198407222) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577716423) (lf 107764488667204) (lf 16577716423) (lf 16577716423)) (lf 3211535)) (node (node (lf 121506572230805) (lf 1116978477548240924) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115691421881) (lf 1035933474257174592) (lf 106115691421881) (lf 106115691421881)) (node (lf 105785658228184424664121374) (lf 7010483400919983849484) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3506491))) (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 56628540153895) (lf 105557411708968) (lf 56628540153895) (lf 56628540153895)) (node (lf 13893198019) (lf 12349145211) (lf 13893198019) (lf 13893198019)) (node (lf 16040681643) (lf 828753600967917590) (lf 16040681643) (lf 16040681643))) (node (node (lf 90119) (lf 136347495235595) (lf 90119) (lf 90119)) (node (lf 7449468967) (lf 8043645201829859950636) (lf 7449468967) (lf 7449468967)) (node (lf 123159329751244) (lf 909811796251590682) (lf 123159329751244) (lf 123159329751244)) (node (lf 136905775456441) (lf 7969930279830390702118) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 116558232961156) (lf 136348502523976) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651925158) (lf 8265123229802647207990) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769417) (lf 936856483760046148) (lf 66526963769417) (lf 66526963769417)) (lf 3244315)) (node (node (lf 2214846491) (lf 9150404801462079504412) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933595545760) (lf 981890280339488832) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1585320401457315872) (lf 1071957875780075532) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3342661))) (node (node (node (lf 13221568645) (lf 3441023) (lf 13221568645) (lf 13221568645)) (node (lf 10920940892388331929636) (lf 112155286896680) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12249124497688531337228) (lf 693631317556019212) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7449976913) (lf 7674638252865355120666) (lf 7449976913) (lf 7449976913))) (node (node (lf 1433759) (lf 100059450884107) (lf 1433759) (lf 1433759)) (node (lf 35737416605737) (lf 918828890439909420) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569875) (lf 747687707224096804) (lf 14698569875) (lf 14698569875)) (node (lf 2105533) (lf 7969903263730184568880) (lf 2105533) (lf 2105533))) (node (node (lf 1269787) (lf 1035944469373550603) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957843482) (lf 105561572507706) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122610379350219) (lf 1044957168468295774) (lf 122610379350219) (lf 122610379350219)) (lf 3227943)) (node (node (lf 12819095703) (lf 9150449837458353291292) (lf 12819095703) (lf 12819095703)) (node (lf 945866985711370435) (lf 1117009263874179144) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 123709622460577) (lf 6493974571253223391252) (lf 123709622460577) (lf 123709622460577)) (lf 3391821))) (node (node (node (lf 79174032212100) (lf 918820090991050763) (lf 79174032212100) (lf 79174032212100)) (node (lf 24741897609229) (lf 1117009263874179112) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 738671711876317204) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 7969786161343779700768) (lf 974899) (lf 974899))) (node (node (lf 11879456905) (lf 112155286781963) (lf 11879456905) (lf 11879456905)) (node (lf 450611) (lf 918834384642457654) (lf 450611) (lf 450611)) (node (lf 990910679573217428) (lf 1044926382142717990) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3318163) (lf 999917876880851032) (lf 3318163) (lf 3318163))) (node (node (lf 981871590588432522) (lf 123154631475296) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 96114251527134608588390430) (lf 1117009263874179130) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101305045) (lf 8559955859918876213260) (lf 15101305045) (lf 15101305045)) (lf 3211569)) (node (node (lf 87046201075363972919820304) (lf 9150539909450900865052) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 56630151028807) (lf 954875279644983372) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029942616135) (lf 7453232284685629177876) (lf 61029942616135) (lf 61029942616135)) (lf 3391835)))) (node (node (node (node (lf 286739) (lf 3375473) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 1116987273641295912) (lf 12013838499) (lf 12013838499)) (node (lf 99135754527527676485877828) (lf 1117009264277127252) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8121032807) (lf 7969876226739257507860) (lf 8121032807) (lf 8121032807))) (node (node (lf 95118293082253) (lf 4832165899) (lf 95118293082253) (lf 95118293082253)) (node (lf 792728653582860428) (lf 819749698637578284) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465229) (lf 101165137199126) (lf 5436465229) (lf 5436465229)) (node (lf 16712130743) (lf 828759099599880230) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 1116998268757737483) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 1116992771199664182) (lf 101717107957927) (lf 101717107957927)) (node (lf 999917878626533526) (lf 118759604944984) (lf 999917878626533526) (lf 999917878626533526)) (lf 3326223)) (node (node (lf 121506840682645) (lf 7822194192156302082076) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115691323553) (lf 8043699256020504772672) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025195679) (lf 7674584201973245181964) (lf 123710025195679) (lf 123710025195679)) (lf 3277119))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 100617059360931) (lf 119852807700520) (lf 100617059360931) (lf 100617059360931)) (node (lf 1679437) (lf 101165002874900) (lf 1679437) (lf 1679437)) (node (lf 1654954) (lf 7674638250666331865110) (lf 1654954) (lf 1654954))) (node (node (lf 81605370723245044590002182) (lf 94561892663307) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 864785694911365164) (lf 12819243183) (lf 12819243183)) (node (lf 123159329751184) (lf 738678308946083872) (lf 123159329751184) (lf 123159329751184)) (node (lf 141303956054201) (lf 7969903260431649685546) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10256632915856606773254) (lf 981896874993221643) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 9150593966940080570422) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272277) (lf 936857583271673926) (lf 15101272277) (lf 15101272277)) (lf 3440925)) (node (node (lf 2080595991) (lf 918820090991296540) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 9150620994035402981440) (lf 1597507) (lf 1597507)) (node (lf 123710025212113) (lf 7969903243938975268876) (lf 123710025212113) (lf 123710025212113)) (lf 3293511))) (node (node (node (lf 11074183301) (lf 105562176487435) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 126450682888232) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 765688911594078220) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449747505) (lf 7969849208440028119066) (lf 7449747505) (lf 7449747505))) (node (node (lf 1187857) (lf 100060390408203) (lf 1187857) (lf 1187857)) (node (lf 4362477609) (lf 9150539918246993887276) (lf 4362477609) (lf 4362477609)) (node (lf 1531272257522515988) (lf 891802895300214820) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 14093884496544902529118) (lf 891817192172601406) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 50031738740763) (lf 116556688949259) (lf 50031738740763) (lf 50031738740763)) (node (lf 12684992669) (lf 123151745351738) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066907) (lf 6051198665889813790732) (lf 122610245066907) (lf 122610245066907)) (lf 3408169)) (node (node (lf 1318945) (lf 981870486714122268) (lf 1318945) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 1117012562409111624) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8302034753247350751392) (lf 7969714097152671875092) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3178833))) (node (node (node (lf 9664798852) (lf 954848892238331932) (lf 9664798852) (lf 9664798852)) (node (lf 59926403915789) (lf 1117012562409111592) (lf 59926403915789) (lf 59926403915789)) (node (lf 6375989323) (lf 101165002981396) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 972878685319921696) (lf 811059) (lf 811059))) (node (node (lf 14027202705) (lf 119852807700491) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 1035927976698921014) (lf 3959873587) (lf 3959873587)) (node (lf 14967054547) (lf 936842190108885034) (lf 14967054547) (lf 14967054547)) (node (lf 3449251) (lf 7969903274725300846660) (lf 3449251) (lf 3449251))) (node (node (lf 15944730714125) (lf 126452293746699) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144030826654) (lf 1117012562409111610) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832803997) (lf 6125012663782550487052) (lf 14832803997) (lf 14832803997)) (lf 3424565)) (node (node (lf 106113677893777) (lf 9150566931048665137180) (lf 106113677893777) (lf 106113677893777)) (node (lf 12027736546106405347334) (lf 981896877409255500) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 108203214755541699262988326) (lf 7969759133148945661972) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3539291)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 801734203301724323) (lf 100060390408232) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 99739700883462732043010058) (lf 9150621008329054142554) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500754985) (lf 7969930269934786052116) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 112710479093893) (lf 116557561364520) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433647) (lf 954857684640153644) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 909809597228335126) (lf 5436448841) (lf 5436448841)) (node (lf 2039929) (lf 909828290939273254) (lf 2039929) (lf 2039929))) (node (node (lf 696341) (lf 112155286896651) (lf 696341) (lf 696341)) (node (lf 135802102669479) (lf 8265060179407863906358) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568218308758) (lf 882809989696618558) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3293463)) (node (node (lf 121506572181645) (lf 774704906270769180) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557171361) (lf 8043735284817523802176) (lf 106115557171361) (lf 106115557171361)) (node (lf 14967070879) (lf 828755799320117260) (lf 14967070879) (lf 14967070879)) (lf 3408193))) (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583015338118) (lf 105557948629032) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 101166881923120) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 1044936278686892054) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 954857684640038923) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 1008900880974020652) (lf 16040452267) (lf 16040452267)) (node (lf 1745107) (lf 855771899257929760) (lf 1745107) (lf 1745107)) (node (lf 1153058410315055288) (lf 891813893100847152) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 2214780949) (lf 1117004866834595916) (lf 2214780949) (lf 2214780949)) (node (lf 136352328261814) (lf 1116992771602710582) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354476007636) (lf 936859782294929482) (lf 136354476007636) (lf 136354476007636)) (lf 3178785)) (node (node (lf 6375858207) (lf 1116978477548388380) (lf 6375858207) (lf 6375858207)) (node (lf 5570617411) (lf 981896874993221704) (lf 5570617411) (lf 5570617411)) (node (lf 123710025179297) (lf 6051207677487115059220) (lf 123710025179297) (lf 123710025179297)) (lf 3457353))) (node (node (node (lf 188423) (lf 136348502523915) (lf 188423) (lf 188423)) (node (lf 11745468587) (lf 981896874993221672) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301325) (lf 891789701160681484) (lf 121510062301325) (lf 121510062301325)) (node (lf 7047094321) (lf 7969732118148251156512) (lf 7047094321) (lf 7047094321))) (node (node (lf 3288604689) (lf 1008906378532012043) (lf 3288604689) (lf 3288604689)) (node (lf 106114751783085) (lf 981879285223211052) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311307530437) (lf 792724803009511462) (lf 119311307530437) (lf 119311307530437)) (node (lf 17249018081) (lf 909834889216999492) (lf 17249018081) (lf 17249018081))) (node (node (lf 87421711769747) (lf 119855223881739) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356244527) (lf 954875276826345530) (lf 35738356244527) (lf 35738356244527)) (node (lf 999920078253867162) (lf 828743704692031500) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195179)) (node (node (lf 6509830175) (lf 85770363273244) (lf 6509830175) (lf 6509830175)) (node (lf 14295802051) (lf 123153758814280) (lf 14295802051) (lf 14295802051)) (node (lf 9445746396616225063072) (lf 828752501322055700) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3342673))) (node (node (node (lf 352267) (lf 1008892087766876188) (lf 352267) (lf 352267)) (node (lf 11068532857727317475340) (lf 123153758814248) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449862223) (lf 909808497716707348) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 7674728328156437577760) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 136347495383051) (lf 1812111379) (lf 1812111379)) (node (lf 20669939748) (lf 7527136373262611120182) (lf 20669939748) (lf 20669939748)) (node (lf 16577716441) (lf 855780695350951984) (lf 16577716441) (lf 16577716441)) (node (lf 3383707) (lf 7969930299621600002122) (lf 3383707) (lf 3383707))) (node (node (lf 1279039888305635340) (lf 85765799608348) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 864796144030826654) (lf 123153758814266) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690034767) (lf 7305604284502109274124) (lf 53332690034767) (lf 53332690034767)) (lf 3359031)) (node (node (lf 1008894837821505680) (lf 1008892086894460956) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15503843527) (lf 9150621000632472748108) (lf 15503843527) (lf 15503843527)) (node (lf 135805324288199) (lf 8781442893991406600212) (lf 135805324288199) (lf 135805324288199)) (lf 3342687)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 11611185315) (lf 1008906378532012072) (lf 11611185315) (lf 11611185315)) (node (lf 13893214411) (lf 1117015861346893920) (lf 13893214411) (lf 13893214411)) (node (lf 7047028777) (lf 8191327227616722354196) (lf 7047028777) (lf 7047028777))) (node (node (lf 7527046280383705464964) (lf 123154631229480) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 94566456180780) (lf 7449485359) (lf 7449485359)) (node (lf 5436416017) (lf 1044917586049695766) (lf 5436416017) (lf 5436416017)) (node (lf 206716307046488) (lf 1044936279760633894) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 117108525670533) (lf 123154362794056) (lf 117108525670533) (lf 117108525670533)) (node (lf 100617327796375) (lf 8265096208204882935862) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288981) (lf 999903580008464446) (lf 6510288981) (lf 6510288981)) (lf 3490073)) (node (node (lf 8117414157133615939724) (lf 7527091322972686172188) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 141300197695649) (lf 954868682575216704) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332690018337) (lf 882806691430170636) (lf 53332690018337) (lf 53332690018337)) (lf 3522881))) (node (node (node (lf 4630814725) (lf 3539325) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663461) (lf 1008911876090232872) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249124497688531386436) (lf 972891876976427088) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040911055) (lf 7010483408616565243930) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695883) (lf 1035922479140667403) (lf 1695883) (lf 1695883)) (node (lf 8781505959783715651750) (lf 7822338316140471222316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1794259) (lf 936836692550746144) (lf 1794259) (lf 1794259)) (node (lf 1007675) (lf 1044936280431722544) (lf 1007675) (lf 1007675))) (node (node (lf 153933775552532) (lf 981901273039798283) (lf 153933775552532) (lf 153933775552532)) (node (lf 34638576115755) (lf 981890277923356730) (lf 34638576115755) (lf 34638576115755)) (node (lf 12765696389844703002698) (lf 1071971069651173456) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3195173)) (node (node (lf 14966595743) (lf 7822284264148849655836) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 112158642372680) (lf 14161584323) (lf 14161584323)) (node (lf 123709890961617) (lf 828747003763834900) (lf 123709890961617) (lf 123709890961617)) (lf 3244363))) (node (node (node (lf 1237127) (lf 85765799510027) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 112158642372648) (lf 1417261) (lf 1417261)) (node (lf 990906280989769868) (lf 1044912088491556876) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1657385142991847472) (lf 7010555469509138186272) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10805715085) (lf 105557411708939) (lf 10805715085) (lf 10805715085)) (node (lf 97318457409680) (lf 9150620983040286703660) (lf 97318457409680) (lf 97318457409680)) (node (lf 121510599237781) (lf 891803994811842598) (lf 121510599237781) (lf 121510599237781)) (node (lf 3162371) (lf 936859785516154954) (lf 3162371) (lf 3162371))) (node (node (lf 711654513434574986) (lf 1117015861950873696) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 69823350956063) (lf 112158642372666) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305051) (lf 7453151215494289850380) (lf 15101305051) (lf 15101305051)) (lf 3391789)) (node (node (lf 53328528777233) (lf 918820094346887196) (lf 53328528777233) (lf 53328528777233)) (node (lf 14295801989) (lf 8043735291414593568844) (lf 14295801989) (lf 14295801989)) (node (lf 15570862244) (lf 828753600833699860) (lf 15570862244) (lf 15570862244)) (lf 3473749))) (node (node (node (lf 1400971) (lf 1116978478823964700) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 819749694074175532) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 1044916486538067988) (lf 16040730831) (lf 16040730831)) (node (lf 8523817079) (lf 8560226086891635212320) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013707411) (lf 918839882200645643) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 8486367065097252634678) (lf 1499191) (lf 1499191)) (node (lf 16577667223) (lf 972874285662797872) (lf 16577667223) (lf 16577667223)) (node (lf 3260685) (lf 8781695132953935151192) (lf 3260685) (lf 3260685))) (node (node (lf 88521223397517) (lf 954848888546983964) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926223028272) (lf 918839882200711232) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825364451407) (lf 8191048000041778364428) (lf 69825364451407) (lf 69825364451407)) (lf 3359035)) (node (node (lf 1008911880453062800) (lf 94561892663336) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 57729259987013) (lf 8486484175180238897236) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143297191) (lf 936849887495585812) (lf 131407143297191) (lf 131407143297191)) (lf 3490145))))) (node (node (node (node (node (lf 548869) (lf 3424615) (lf 548869) (lf 548869)) (node (lf 3422904355) (lf 981879282806915112) (lf 3422904355) (lf 3422904355)) (node (lf 57729796874309) (lf 1008922873220038740) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108013067185733798) (lf 7305766418486741418004) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 81000833945388945089052676) (lf 3892641803) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915728511117) (lf 8043600165833586163756) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714439) (lf 747680010642702358) (lf 16040714439) (lf 16040714439)) (node (lf 7986798647) (lf 936849888569327652) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 1008911876090232843) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 981884780365283382) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14966907031) (lf 108864000294982) (lf 14966907031) (lf 14966907031)) (lf 3244303)) (node (node (lf 103914386186381) (lf 85770363011100) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691389105) (lf 1116998268757803072) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913288357932668928030) (lf 7453205258689818394636) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3522875))) (node (node (node (lf 1335435) (lf 3473785) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 4832313384) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698537163) (lf 909804098797781004) (lf 14698537163) (lf 14698537163)) (node (lf 1949898) (lf 828759098526138390) (lf 1949898) (lf 1949898))) (node (node (lf 253963) (lf 9060728872) (lf 253963) (lf 253963)) (node (lf 7449600047) (lf 8265006130714777223212) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322190992) (lf 936833394015862810) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 136905775325369) (lf 8560226090190170095654) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 954848892909928580) (lf 9060728904) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 9150566945342316298294) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288969) (lf 972885280779075652) (lf 6510288969) (lf 6510288969)) (lf 3277083)) (node (node (lf 2214846487) (lf 819740902544556060) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933595480224) (lf 8486511185782886891584) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1585320401457250336) (lf 7453340366678639755276) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3211591))) (node (node (node (lf 10000375941) (lf 3506559) (lf 10000375941) (lf 10000375941)) (node (lf 1333122667058085924) (lf 116553870278696) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 114912724082885) (lf 720652915320291340) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976881) (lf 936849887898239002) (lf 7449976881) (lf 7449976881))) (node (node (lf 1695903) (lf 864791188308672523) (lf 1695903) (lf 1695903)) (node (lf 3288703017) (lf 8043735273822407524396) (lf 3288703017) (lf 3288703017)) (node (lf 1744981) (lf 765702105733611556) (lf 1744981) (lf 1744981)) (node (lf 1810621) (lf 7969930285327948841008) (lf 1810621) (lf 1810621))) (node (node (lf 32437673631771) (lf 1117009264881107028) (lf 32437673631771) (lf 32437673631771)) (node (lf 11585104749883086422042) (lf 112155286896698) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610379350171) (lf 5534689831825006821388) (lf 122610379350171) (lf 122610379350171)) (lf 3260711)) (node (node (lf 14966579351) (lf 864776898818342940) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 116556688949320) (lf 1613893) (lf 1613893)) (node (lf 141302345441441) (lf 828750302298767380) (lf 141302345441441) (lf 141302345441441)) (lf 3440973))) (node (node (node (lf 79174032212100) (lf 954848888546885639) (lf 79174032212100) (lf 79174032212100)) (node (lf 59926403964965) (lf 116556688949288) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465223) (lf 747678911131074580) (lf 5436465223) (lf 5436465223)) (node (lf 1007699) (lf 8560081971703559094304) (lf 1007699) (lf 1007699))) (node (node (lf 14026940553) (lf 116557292929082) (lf 14026940553) (lf 14026940553)) (node (lf 483379) (lf 954863182198292534) (lf 483379) (lf 483379)) (node (lf 972894631594852500) (lf 792727002032767018) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3326211) (lf 1044953873154637912) (lf 3326211) (lf 3326211))) (node (node (lf 1286173) (lf 1117019160485757030) (lf 1286173) (lf 1286173)) (node (lf 96114251522628260181950494) (lf 116556688949306) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101305037) (lf 8781316788803793485836) (lf 15101305037) (lf 15101305037)) (lf 3244337)) (node (node (lf 106113677910173) (lf 954848891365916700) (lf 106113677910173) (lf 106113677910173)) (node (lf 12027628456416746422278) (lf 8265123241897275113548) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 57731273252903) (lf 7674593213570546450452) (lf 57731273252903) (lf 57731273252903)) (lf 3440987)))) (node (node (node (node (lf 548883) (lf 3408241) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 94566456066088) (lf 11476983971) (lf 11476983971)) (node (lf 12101532535098593321030) (lf 8486511200076538052698) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 7047274569) (lf 7674737328758622568468) (lf 7047274569) (lf 7047274569))) (node (node (lf 112710479126669) (lf 9328721960) (lf 112710479126669) (lf 112710479126669)) (node (lf 846773498580123788) (lf 864785690750566444) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5436465225) (lf 855766401699790870) (lf 5436465225) (lf 5436465225)) (node (lf 2023655) (lf 855785095410728998) (lf 2023655) (lf 2023655))) (node (node (lf 1946329107) (lf 105561572507659) (lf 1946329107) (lf 1946329107)) (node (lf 101717107957911) (lf 100064014434358) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568621060246) (lf 122058139828318) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3211543)) (node (node (lf 103914654638221) (lf 8043555121041219354652) (lf 103914654638221) (lf 103914654638221)) (node (lf 141300197744817) (lf 8265060184905422045248) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101321423) (lf 828753600296828940) (lf 15101321423) (lf 15101321423)) (lf 3309887))) (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 123151745237032) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 936830094608564244) (lf 44535388921925) (lf 44535388921925)) (node (lf 893005) (lf 7969786155846221561878) (lf 893005) (lf 893005))) (node (node (lf 1187979) (lf 864785690750451723) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 918828887084433452) (lf 16040468655) (lf 16040468655)) (node (lf 123159329734800) (lf 747685508200841248) (lf 123159329734800) (lf 123159329734800)) (node (lf 136904835801273) (lf 8560262121186212380714) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12282159251) (lf 1008918475777507404) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184567) (lf 1008906380545622070) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711885013) (lf 972886380290703430) (lf 16711885013) (lf 16711885013)) (lf 3473693)) (node (node (lf 4228112411) (lf 954848888547131420) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 1035933475868033088) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212065) (lf 8191264172823892541452) (lf 123710025212065) (lf 123710025212065)) (lf 3342663))) (node (node (node (lf 13221666949) (lf 9060286475) (lf 13221666949) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 136347495497768) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 792710509358350348) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315726417) (lf 7674755346455666966554) (lf 7315726417) (lf 7315726417))) (node (node (lf 2214731789) (lf 100064886849590) (lf 2214731789) (lf 2214731789)) (node (lf 3288670225) (lf 954857687458938924) (lf 3288670225) (lf 3288670225)) (node (lf 12544182333624451366932) (lf 936838891574001700) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 14093884496544902529086) (lf 936853188446388286) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 85231410240267290920763402) (lf 1008926169741606923) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105565801250972) (lf 126450682888250) (lf 105565801250972) (lf 105565801250972)) (node (lf 122610245001371) (lf 6124985642184786214924) (lf 122610245001371) (lf 122610245001371)) (lf 3424553)) (node (node (lf 2214846493) (lf 1008892084880998428) (lf 2214846493) (lf 2214846493)) (node (lf 11953832472922519257092) (lf 119855223881800) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9445746397716005191840) (lf 8191075026037589147668) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3211601))) (node (node (node (lf 1138699) (lf 981870486713761803) (lf 1138699) (lf 1138699)) (node (lf 11068532859376786292772) (lf 119855223881768) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449731147) (lf 855765302188163092) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 1044936279357980704) (lf 679987) (lf 679987))) (node (node (lf 7674638256168252833928) (lf 123154631229498) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388643) (lf 1116992771199549494) (lf 12282388643) (lf 12282388643)) (node (lf 14564352199) (lf 972870987127914538) (lf 14564352199) (lf 14564352199)) (node (lf 3482023) (lf 7969930296323065118788) (lf 3482023) (lf 3482023))) (node (node (lf 18143888187405) (lf 136348502573176) (lf 18143888187405) (lf 18143888187405)) (node (lf 105565935550638) (lf 119855223881786) (lf 105565935550638) (lf 105565935550638)) (node (lf 14832738461) (lf 6272586616372495335436) (lf 14832738461) (lf 14832738461)) (lf 3473717)) (node (node (lf 123705863938193) (lf 981870489130188828) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736546106338197510) (lf 8486511192379956658252) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805726957799) (lf 828759098391920660) (lf 135805726957799) (lf 135805726957799)) (lf 3162463)))) (node (node (node (node (lf 1138821) (lf 3506545) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 918834384642424872) (lf 1351717) (lf 1351717)) (node (lf 12175202411205714526218) (lf 1035947769519194202) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 57731273269289) (lf 8191291198819703324692) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 112711552966797) (lf 119852807553035) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719403) (lf 981879282807029804) (lf 3288719403) (lf 3288719403)) (node (lf 6510223437) (lf 936831194992607254) (lf 6510223437) (lf 6510223437)) (node (lf 1693419988264484952) (lf 936849888703545382) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5704491029) (lf 116557292929096) (lf 5704491029) (lf 5704491029)) (node (lf 135802102669463) (lf 9150503894947532996662) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 891817188951375934) (lf 1777753) (lf 1777753)) (lf 3326231)) (node (node (lf 6936696433977169445004) (lf 819740897981153308) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115557105825) (lf 8265096213702441074752) (lf 106115557105825) (lf 106115557105825)) (node (lf 1008928926708908190) (lf 7453250294686092181516) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3440961))) (node (node (node (lf 4630618117) (lf 3441021) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981061849222) (lf 918839882200645672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551710733) (lf 104465953677374) (lf 59928551710733) (lf 59928551710733)) (node (lf 8523735143) (lf 8560262110191096102934) (lf 8523735143) (lf 8523735143))) (node (node (lf 1695889) (lf 981879286095626284) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 1035922479140896812) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 882793497022201888) (lf 14698586323) (lf 14698586323)) (node (lf 1121531562716496056) (lf 936849889374634032) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 5972877333) (lf 1117004865827602443) (lf 5972877333) (lf 5972877333)) (node (lf 16644513974) (lf 105557948629050) (lf 16644513974) (lf 16644513974)) (node (lf 1794139) (lf 972891877848842320) (lf 1794139) (lf 1794139)) (lf 3277089)) (node (node (lf 10805829787) (lf 85770363158556) (lf 10805829787) (lf 10805829787)) (node (lf 6644359235) (lf 1008918473160097864) (lf 6644359235) (lf 6644359235)) (node (lf 141302345490641) (lf 828744804740546580) (lf 141302345490641) (lf 141302345490641)) (lf 3490121))) (node (node (node (lf 319495) (lf 9060728843) (lf 319495) (lf 319495)) (node (lf 11611234467) (lf 1008918473160097832) (lf 11611234467) (lf 11611234467)) (node (lf 121509793800333) (lf 909804099670196236) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657385143260479568) (lf 828753601639006240) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 5436088337) (lf 1035927978913873974) (lf 5436088337) (lf 5436088337)) (node (lf 106114751766673) (lf 8486511174787770613804) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307530389) (lf 101166210940966) (lf 119311307530389) (lf 119311307530389)) (node (lf 17249018049) (lf 936857586492899398) (lf 17249018049) (lf 17249018049))) (node (node (lf 120407194837147) (lf 119856096591962) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823350956091) (lf 981896874993221690) (lf 69823350956091) (lf 69823350956091)) (node (lf 999920078253801626) (lf 7010429357724455305228) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244331)) (node (node (lf 2214830097) (lf 7822338307344378200092) (lf 2214830097) (lf 2214830097)) (node (lf 14295867589) (lf 1117019159478976584) (lf 14295867589) (lf 14295867589)) (node (lf 15637979301) (lf 7674584206371291693076) (lf 15637979301) (lf 15637979301)) (lf 3375445))) (node (node (node (lf 614411) (lf 1035913683047514123) (lf 614411) (lf 614411)) (node (lf 11068532859376786243596) (lf 1117019159478976552) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027448523) (lf 936830095480979476) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 7969876233336327274528) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 8456192011) (lf 1812127763) (lf 1812127763)) (node (lf 20669939732) (lf 7822284278442500816950) (lf 20669939732) (lf 20669939732)) (node (lf 14967054487) (lf 882802293115224112) (lf 14967054487) (lf 14967054487)) (node (lf 3178765) (lf 8191327260602071187536) (lf 3178765) (lf 3178765))) (node (node (lf 1279038238836817932) (lf 864776894657396764) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015575691422) (lf 1117019159478976570) (lf 105015575691422) (lf 105015575691422)) (node (lf 69825498701915) (lf 7453178237092054122508) (lf 69825498701915) (lf 69825498701915)) (lf 3408183)) (node (node (lf 1008911880453079196) (lf 9150620974244193681436) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1035941177349128326) (lf 1035940072937799756) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608413863) (lf 855785094202769428) (lf 128108608413863) (lf 128108608413863)) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 11611185285) (lf 1035927976698888232) (lf 11611185285) (lf 11611185285)) (node (lf 120410282221763) (lf 1117019159881777254) (lf 120410282221763) (lf 120410282221763)) (node (lf 66527500509225) (lf 8781623037976501747732) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7527046286980976582794) (lf 126452897726504) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3154468903) (lf 864785691287486508) (lf 3154468903) (lf 3154468903)) (node (lf 101553310987325458780586000) (lf 720660611901685786) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141303956300009) (lf 1071957877524906022) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 85771907383428) (lf 126452897726536) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015642742935) (lf 8486457137089800208438) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865737) (lf 1044939576282251326) (lf 66526426865737) (lf 66526426865737)) (lf 3522841)) (node (node (lf 8117414155484147122316) (lf 7822239228152575868956) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197630113) (lf 8265123235300205346880) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332689952801) (lf 909828289194442764) (lf 53332689952801) (lf 53332689952801)) (lf 3547567))) (node (node (node (lf 9463472261) (lf 3359103) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241189) (lf 1035933474257109032) (lf 57727112241189) (lf 57727112241189)) (node (lf 12248998395249496195084) (lf 1044949471014486096) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16040911023) (lf 7969714100451206758426) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302663) (lf 1116987273641295883) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 8043699245025388494892) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 972865489569775648) (lf 1728707) (lf 1728707)) (node (lf 1007725) (lf 7674701315354766327856) (lf 1007725) (lf 1007725))) (node (node (lf 1261056276323024916) (lf 1008922873824018516) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 34638576050203) (lf 1008911876090232890) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696389844703002650) (lf 999917873659625560) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3227941)) (node (node (lf 10671579287) (lf 8043645193033766928412) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 981901273039798344) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961569) (lf 7010456383720266088468) (lf 123709890961569) (lf 123709890961569)) (lf 3260747))) (node (node (node (lf 1368199) (lf 864776894657298443) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 981901273039798312) (lf 26941055131685) (lf 26941055131685)) (node (lf 990904631520952460) (lf 675621317093015572) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1657384043480219696) (lf 7231916398394055458848) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 11879456909) (lf 9060286522) (lf 11879456909) (lf 11879456909)) (node (lf 105564995960976) (lf 1116987274044571692) (lf 105564995960976) (lf 105564995960976)) (node (lf 119311307415701) (lf 936839991085629478) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195139) (lf 972891881070067792) (lf 3195139) (lf 3195139))) (node (node (lf 8043492070650799079562) (lf 1117015860944044043) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823216705591) (lf 981901273039798330) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832853205) (lf 7674512144379207122956) (lf 14832853205) (lf 14832853205)) (lf 3440941)) (node (node (lf 53330676293661) (lf 8043735265026314502172) (lf 53330676293661) (lf 53330676293661)) (node (lf 954875284410613892) (lf 8265096220299510841420) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1605796) (lf 7010510426915794632724) (lf 1605796) (lf 1605796)) (lf 3490133))) (node (node (node (lf 1663115) (lf 85770362912779) (lf 1663115) (lf 1663115)) (node (lf 103915460059301) (lf 7084369473998944649260) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893198023) (lf 1071938084302340116) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 828753601907441700) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 954868679756480523) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 9150449851752004452406) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967005383) (lf 1044931879700856880) (lf 14967005383) (lf 14967005383)) (lf 3293453)) (node (node (lf 103914654638235) (lf 981870486713860124) (lf 103914654638235) (lf 103914654638235)) (node (lf 175926223028256) (lf 954868679756546112) (lf 175926223028256) (lf 175926223028256)) (node (lf 69825364451359) (lf 8781343810401557757964) (lf 69825364451359) (lf 69825364451359)) (lf 3391803)) (node (node (lf 1335331) (lf 864785690750451752) (lf 1335331) (lf 1335331)) (node (lf 48933703852103) (lf 9150566961834990714964) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805189808295) (lf 972878684514615316) (lf 135805189808295) (lf 135805189808295)) (lf 3514795))))) (node (node (node (node (node (lf 155659) (lf 3457383) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 1008900880973791272) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745221) (lf 9150621005030519259220) (lf 57730333745221) (lf 57730333745221)) (node (lf 1108016365720617126) (lf 7969849205141493235732) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 81000834017446539126980612) (lf 105557411561483) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 8264961094718503436332) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845519) (lf 765694409152217110) (lf 16040845519) (lf 16040845519)) (node (lf 16712130791) (lf 972878685588357156) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 1035933474257109003) (lf 14161240211) (lf 14161240211)) (node (lf 11437512780695877238806) (lf 1008906378532159542) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16577716375) (lf 111063023550538) (lf 16577716375) (lf 16577716375)) (lf 3260687)) (node (node (lf 121506572230797) (lf 774704902646890524) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691389089) (lf 105561572573248) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321435) (lf 7969714092754625363980) (lf 15101321435) (lf 15101321435)) (lf 3162431))) (node (node (node (lf 1597579) (lf 3506553) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 112155286781992) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698504387) (lf 720657312494387220) (lf 14698504387) (lf 14698504387)) (node (lf 1949866) (lf 7231916392896497319958) (lf 1949866) (lf 1949866))) (node (node (lf 385035) (lf 8456044555) (lf 385035) (lf 385035)) (node (lf 11879702699) (lf 8486367059599694495788) (lf 11879702699) (lf 11879702699)) (node (lf 114912791199888) (lf 972862191034892314) (lf 114912791199888) (lf 114912791199888)) (node (lf 141303956185305) (lf 8560262118987189125158) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 116558702747780) (lf 8456306699) (lf 116558702747780) (lf 116558702747780)) (node (lf 9076626847213796245654) (lf 981884782781349942) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120967257) (lf 999906878543347780) (lf 8120967257) (lf 8120967257)) (lf 3375389)) (node (node (lf 4228128799) (lf 864776894657544220) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933327044768) (lf 9150593972437638709312) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1585320401054597152) (lf 7969876222341210996748) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3227975))) (node (node (node (lf 11074117765) (lf 3539327) (lf 11074117765) (lf 11074117765)) (node (lf 1333122667527872550) (lf 119852807815208) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 121510062301387) (lf 738667313829806092) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449944145) (lf 972878684917268506) (lf 7449944145) (lf 7449944145))) (node (node (lf 1695919) (lf 100060390408199) (lf 1695919) (lf 1695919)) (node (lf 4362477613) (lf 8265096202707324796972) (lf 4362477613) (lf 4362477613)) (node (lf 48933972254741) (lf 792723703497883684) (lf 48933972254741) (lf 48933972254741)) (node (lf 17181671612) (lf 8560226095687728234544) (lf 17181671612) (lf 17181671612))) (node (node (lf 32437539397651) (lf 1117009263874179083) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953559213) (lf 116553870278714) (lf 12953559213) (lf 12953559213)) (node (lf 121510733439131) (lf 5682263784414951669772) (lf 121510733439131) (lf 121510733439131)) (lf 3309863)) (node (node (lf 14966841503) (lf 918820090991411228) (lf 14966841503) (lf 14966841503)) (node (lf 46734412161093) (lf 1008926169741606984) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345375905) (lf 7010483405318030360596) (lf 141302345375905) (lf 141302345375905)) (lf 3457357))) (node (node (node (lf 9195012228) (lf 954848891969896476) (lf 9195012228) (lf 9195012228)) (node (lf 26941055082509) (lf 1008926169741606952) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 765693309640589332) (lf 6376005711) (lf 6376005711)) (node (lf 1007667) (lf 855785095008075808) (lf 1007667) (lf 1007667))) (node (node (lf 11879587985) (lf 116553870163979) (lf 11879587985) (lf 11879587985)) (node (lf 417827) (lf 981884780365168694) (lf 417827) (lf 417827)) (node (lf 990909030104334484) (lf 101166479376426) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3350935) (lf 1071975470918910040) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236565) (lf 1117019159478976523) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691372719) (lf 1008926169741606970) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101304989) (lf 6493929530858903093260) (lf 15101304989) (lf 15101304989)) (lf 3375413)) (node (node (lf 123705863954589) (lf 8265123215508996046876) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217785703672605851654) (lf 8486484170782192386124) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808136231) (lf 7969741118750436147220) (lf 61029808136231) (lf 61029808136231)) (lf 3473755)))) (node (node (node (node (lf 548899) (lf 3441009) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 100059450884136) (lf 12013854883) (lf 12013854883)) (node (lf 12101532535098593321028) (lf 9150593986731289870426) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 7047274537) (lf 7969885233938512265236) (lf 7047274537) (lf 7047274537))) (node (node (lf 112711552868493) (lf 116557292929064) (lf 112711552868493) (lf 112711552868493)) (node (lf 846771849111306380) (lf 94562832302124) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510223439) (lf 882787999464062998) (lf 6510223439) (lf 6510223439)) (node (lf 16577781943) (lf 882806693175001126) (lf 16577781943) (lf 16577781943))) (node (node (lf 237589) (lf 105562445430848) (lf 237589) (lf 237589)) (node (lf 105015777091735) (lf 7822338321638029361206) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108004269683425430) (lf 127555697967208) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3227927)) (node (node (lf 121506840682637) (lf 8264916049926136627228) (lf 121506840682637) (lf 121506840682637)) (node (lf 141300197744801) (lf 9150503900445091135552) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101321375) (lf 7010510422517748121612) (lf 15101321375) (lf 15101321375)) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 136347495383080) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921869) (lf 972858891627593748) (lf 44535388921869) (lf 44535388921869)) (node (lf 892973) (lf 855785094336987158) (lf 892973) (lf 892973))) (node (node (lf 1187975) (lf 94567060275244) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 954857684640268332) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 792721504474628128) (lf 1728595) (lf 1728595)) (node (lf 1153058410315186392) (lf 855785096081817648) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12282224791) (lf 1008918473160097803) (lf 12282224791) (lf 12282224791)) (node (lf 12886417590) (lf 9150620988537844842550) (lf 12886417590) (lf 12886417590)) (node (lf 16711950553) (lf 999907978054975558) (lf 16711950553) (lf 16711950553)) (lf 3490077)) (node (node (lf 4228112407) (lf 981870486714007580) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 1116998269160849472) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179345) (lf 8781559983183671934988) (lf 123710025179345) (lf 123710025179345)) (lf 3408201))) (node (node (node (lf 13221798021) (lf 112159246352395) (lf 13221798021) (lf 13221798021)) (node (lf 10994466657705893576714) (lf 8456306728) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121510062301381) (lf 101164466110476) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315726385) (lf 8560226083593100328986) (lf 7315726385) (lf 7315726385))) (node (node (lf 3288473613) (lf 954863185621057590) (lf 3288473613) (lf 3288473613)) (node (lf 4362477585) (lf 8265123224305089069100) (lf 4362477585) (lf 4362477585)) (node (lf 1531270608053633044) (lf 972867688593031204) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 14093884496544902398014) (lf 972881985465417790) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 85232590831888008332066826) (lf 1035947767908483083) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 136347495497786) (lf 1564735) (lf 1564735)) (node (lf 120410684874907) (lf 6272559594774731063308) (lf 120410684874907) (lf 120410684874907)) (lf 3457321)) (node (node (lf 53328528793629) (lf 1035913683047874588) (lf 53328528793629) (lf 53328528793629)) (node (lf 117111747289283) (lf 1035951066443415624) (lf 117111747289283) (lf 117111747289283)) (node (lf 9445746397716005126304) (lf 8560009907512451268628) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3244369))) (node (node (node (lf 106507) (lf 1008892087498440732) (lf 106507) (lf 106507)) (node (lf 90673421184014633310388236) (lf 1035951066443415592) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6375989319) (lf 882786899952435220) (lf 6375989319) (lf 6375989319)) (node (lf 13651140118577370775602) (lf 7674701306558673305632) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1204243) (lf 126450682773515) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 100064014319670) (lf 12282388627) (lf 12282388627)) (node (lf 14564352151) (lf 1044928581165973546) (lf 14564352151) (lf 14564352151)) (node (lf 3514795) (lf 8191291225207982391364) (lf 3514795) (lf 3514795))) (node (node (lf 10477894764999764770828) (lf 136347898544139) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 105565935550622) (lf 1035951066443415610) (lf 105565935550622) (lf 105565935550622)) (node (lf 8265136760400524181660) (lf 828747003226963980) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3506485)) (node (node (lf 123708011454621) (lf 8486511165991677591580) (lf 123708011454621) (lf 123708011454621)) (node (lf 13893165251) (lf 9150593979034708475980) (lf 13893165251) (lf 13893165251)) (node (lf 131407277777095) (lf 7674638249566820237332) (lf 131407277777095) (lf 131407277777095)) (lf 3277151)))) (node (node (node (node (lf 1204357) (lf 3539313) (lf 1204357) (lf 1204357)) (node (lf 3020234789) (lf 954863182198259752) (lf 3020234789) (lf 3020234789)) (node (lf 12175256455500754599946) (lf 1117012562812010586) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121032777) (lf 8560226080294565445652) (lf 8121032777) (lf 8121032777))) (node (node (lf 6346382602072256233604) (lf 123154362794024) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 1008900880973905964) (lf 3288719399) (lf 3288719399)) (node (lf 5436448785) (lf 972859992011636758) (lf 5436448785) (lf 5436448785)) (node (lf 206716307161192) (lf 972878685722574886) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5704425477) (lf 119855827861576) (lf 5704425477) (lf 5704425477)) (node (lf 105015642841255) (lf 918834387998048310) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287332425) (lf 936853185225162814) (lf 53332287332425) (lf 53332287332425)) (lf 3408153)) (node (node (lf 8117288054694580748428) (lf 7084369465202851627036) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115288670369) (lf 8486457142587358347328) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843297) (lf 828759097855049740) (lf 1843297) (lf 1843297)) (lf 3473729))) (node (node (node (lf 2483200005) (lf 3473789) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981531652230) (lf 954868679756480552) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388872717) (lf 114361558327376) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735119) (lf 6493974574551758274586) (lf 8523735119) (lf 8523735119))) (node (node (lf 1302667) (lf 1008900883591462956) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 1116987273641525292) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 891800696276959264) (lf 14295916739) (lf 14295916739)) (node (lf 1040507) (lf 972878686393663536) (lf 1040507) (lf 1040507))) (node (node (lf 5972959255) (lf 112159246762060) (lf 5972959255) (lf 5972959255)) (node (lf 136352328261814) (lf 918839882200645690) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909905995) (lf 999913475613114448) (lf 52232909905995) (lf 52232909905995)) (lf 3326241)) (node (node (lf 10805829783) (lf 864776895194464284) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 1035940071326974024) (lf 13356277955) (lf 13356277955)) (node (lf 123710025113761) (lf 7969669061156398088212) (lf 123710025113761) (lf 123710025113761)) (lf 3162443))) (node (node (node (lf 581639) (lf 774704900767711243) (lf 581639) (lf 581639)) (node (lf 11745452195) (lf 1035940071326973992) (lf 11745452195) (lf 11745452195)) (node (lf 990906280989769924) (lf 936825697434468364) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1657385143260479536) (lf 7969741125347505913888) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 5436219409) (lf 1116992772206690358) (lf 5436219409) (lf 5436219409)) (node (lf 864788446912544912) (lf 9150593961442522431532) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 117112149942421) (lf 855775197792813094) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248821441) (lf 972886383511928902) (lf 17248821441) (lf 17248821441))) (node (node (lf 120407060603027) (lf 1035951068658057312) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956087) (lf 1008918473160097850) (lf 69823350956087) (lf 69823350956087)) (node (lf 990912328639266970) (lf 7231790286609372577804) (lf 990912328639266970) (lf 990912328639266970)) (lf 3260715)) (node (node (lf 4362346525) (lf 8043699236229295472668) (lf 4362346525) (lf 4362346525)) (node (lf 117111747289221) (lf 126452293746760) (lf 117111747289221) (lf 117111747289221)) (node (lf 1900740) (lf 7969732111551181389844) (lf 1900740) (lf 1900740)) (lf 3391829))) (node (node (node (lf 1155211) (lf 1116978478555529244) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 126452293746728) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448519) (lf 972858892500008980) (lf 14027448519) (lf 14027448519)) (node (lf 16510501042) (lf 8191237162221244547104) (lf 16510501042) (lf 16510501042))) (node (node (lf 10134659219) (lf 105562176553024) (lf 10134659219) (lf 10134659219)) (node (lf 169328146415636) (lf 8043645207327418089526) (lf 169328146415636) (lf 169328146415636)) (node (lf 16577667271) (lf 891809492369981488) (lf 16577667271) (lf 16577667271)) (node (lf 3195149) (lf 8560262142076933308496) (lf 3195149) (lf 3195149))) (node (node (lf 1279039888305586188) (lf 85766739132444) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1581121) (lf 126452293746746) (lf 1581121) (lf 1581121)) (node (lf 69825498701903) (lf 7674539165976971395084) (lf 69825498701903) (lf 69825498701903)) (lf 3424567)) (node (node (lf 8265006124671624773776) (lf 1035913684658733084) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 44535120453701) (lf 1117004866230616140) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726941383) (lf 882806691967041556) (lf 135805726941383) (lf 135805726941383)) (lf 3408225)))) (node (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (node (lf 94569074278532) (lf 1116992771199516712) (lf 94569074278532) (lf 94569074278532)) (node (lf 13758980291) (lf 81372988268564) (lf 13758980291) (lf 13758980291)) (node (lf 16712016103) (lf 7969687076654419230742) (lf 16712016103) (lf 16712016103))) (node (node (lf 7527046286980775231620) (lf 126450682626059) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228243499) (lf 7527136367765052981292) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573325) (lf 101165405634586) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303956299961) (lf 7674737338654227218470) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 954848892909928580) (lf 126450682888203) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505322647) (lf 9150539923744552026166) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973385289) (lf 1071961174046523454) (lf 5973385289) (lf 5973385289)) (lf 3162395)) (node (node (lf 8117414157133615890572) (lf 8043600157037493141532) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7121298999747529801888) (lf 8486484164185122619456) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 53332287299617) (lf 936849886958714892) (lf 53332287299617) (lf 53332287299617)) (lf 3195205))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128487) (lf 1116998268757737512) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249124497688531386380) (lf 666609719791747084) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 131407076245678) (lf 828753601236353050) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433735) (lf 94566456066059) (lf 1433735) (lf 1433735)) (node (lf 35737416622125) (lf 8265060173910305767468) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728659) (lf 999887087334047776) (lf 1728659) (lf 1728659)) (node (lf 25502367852) (lf 7969849220534656024624) (lf 25502367852) (lf 25502367852))) (node (node (lf 153937533648916) (lf 1008922874092453972) (lf 153937533648916) (lf 153937533648916)) (node (lf 11585104751532957909034) (lf 1035933474257109050) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12765696389844702937114) (lf 1044953869933412440) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3162407)) (node (node (lf 12819095707) (lf 8265006121918684200988) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 1008922871206674504) (lf 14161600707) (lf 14161600707)) (node (lf 123709890896033) (lf 7969687075554907602964) (lf 123709890896033) (lf 123709890896033)) (lf 3342667))) (node (node (node (lf 1630343) (lf 864776899690758172) (lf 1630343) (lf 1630343)) (node (lf 26941055131661) (lf 1008922871206674472) (lf 26941055131661) (lf 26941055131661)) (node (lf 990906280989720716) (lf 693635715602530324) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1007735) (lf 7305703374689027883040) (lf 1007735) (lf 1007735))) (node (node (lf 14026940557) (lf 4832313355) (lf 14026940557) (lf 14026940557)) (node (lf 105564995944592) (lf 864791188308705334) (lf 105564995944592) (lf 105564995944592)) (node (lf 121510330671253) (lf 972868788104658982) (lf 121510330671253) (lf 121510330671253)) (node (lf 3252619) (lf 999913478834339920) (lf 3252619) (lf 3252619))) (node (node (lf 981871590655615114) (lf 123154363039840) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 69823216705583) (lf 1008922871206674490) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832853197) (lf 7969660049559096819724) (lf 14832853197) (lf 14832853197)) (lf 3457325)) (node (node (lf 4362346513) (lf 8265096193911231774748) (lf 4362346513) (lf 4362346513)) (node (lf 1630279) (lf 8486457149184428113996) (lf 1630279) (lf 1630279)) (node (lf 15570862244) (lf 7231871355800711905300) (lf 15570862244) (lf 15570862244)) (lf 3539285))) (node (node (node (lf 1155085) (lf 94560953106443) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 819749695013699628) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 693636815114158102) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 828755800930730020) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 954868683447631936) (lf 10403111059) (lf 10403111059)) (node (lf 65425170161687) (lf 864791192469504054) (lf 65425170161687) (lf 65425170161687)) (node (lf 14967005335) (lf 1071953477465129008) (lf 14967005335) (lf 14967005335)) (lf 3326221)) (node (node (lf 86322065875085) (lf 1008892084880736284) (lf 86322065875085) (lf 86322065875085)) (node (lf 1441187619047604256) (lf 981890277923422272) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12913153249393756454942) (lf 6493974566855176880140) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3440955)) (node (node (lf 2617548835) (lf 94562832187432) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874311) (lf 981901275455766612) (lf 57729796874311) (lf 57729796874311)) (node (lf 1108016365787996358) (lf 999900282278887444) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p37894 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4437087468aff0a3c06e82dc815702ac38388090fde15fa032c04100c9421638380aa9fc700f402c8fe2a10703ac23c80c880c3007c00c80609fef3fdc0435081932a0d5c4d3406b808601aa83fc2ad05b927ee4fe89fb06aa283283ec8170f3a1e6c1c0507b81ea06ac36f4fdb853a3f6a83cc7a50f7320b43dc507780f60a9c064507581ce07ca18ec31d06e941c60d6807120e141ce05a80c705b541c607a82fd0dbd41be05a82dc8e171c2c055506d89ba14ca835c0b101860b6a834c3d10bb91c0638080aaa0cf3f74113506586aa283a3c5c8090f15418e05880c305b9418638787229fcb00440558fe50db91d663f88758a0bf031c25547a190361e8282ec2090519416e07b8fde8f5b1e3c3d65059870a0b727fbcff70155415e023827f20ab082410f47038e0602aa829c33d0e4302ac390814ca0a340ec1c0504f81ba0b5a126c073049941361618380a0970d541bd504990821df6419877ca08f20243ab50458c3e1ac27f6c0591fd9410e3568338a083039c16e503f8fa61e3c37f46fd8eb21fc437e503d85520b72800c07701ba0a0c800503b90421e52370c7f10dc140e634b90378d7e207c4198830a06b1db43a7c8130e9d3f0625885211f811bbe37787dc895b12b42d150338c1240c610a85d8a05f19ec34b47e390661f8a816c61f0bb140ae33f8697060608fc1bd502985960dea410c82310411c2638480aa8faf20cc3eb502785ca0bd27f6c0e31fd9409629584e29f530dec3bdcfa90ef5408e17282f2a04306fc1ba501f85d60d741a0483d907e20f47db501d85ca0d043bd883f103a1a5a80dc47b0191406624385949feb03647fa4fdf80b6070c7ef500f85ca403a80bc24f01563f943a950158082019a809c81b0e85404617d86df80a61b7a807c2f31f2a0d02806c83f0ef5402e07485c303f1402617990079f621a5a802c03f1e851bde41686f68d9f3f2436750039f923eda379c6f3107a3e62800c047012d3ffe3a08ffd905a1d4a7fdc1ef07513fce02a8ff29ff3068c0b480ab010a3fde380882b0de93fd603b803d012d1b9e3d680ab0dce1c2a382c70501551e9e40d87a69fe7080c1134ff187620fb27f7c0411e791d8e41687629fdb00fc0304feb80fa11d4064470f90361c3a36fc0ab0e0a1b7c387812a9fd320243924fe7856a0c9a39fc82b0e7d1c863908fe5905a1c0a3dec72510121ef20afc07902bd3f8e06c80609fc303dc09847118e2220243a246e38dc61d1a7efc30f02613f763a380ab0dc61c220b1c07902c53f6e101822482c703fc0b1476185a202ac3b0882b0e013f6605880b306e93f5e26e81229023195c376c6ed10213f5633d86cd1fa73c3434a4fd180363f3e016821e9f9b010c0314fcb8d9a3f2641e86f3105f20bc35f4fc780f2058a7e2c3df0a1d3c3e33d8f0e86df14bc2e6436d86de030c1b64779818a0dc2378c6f10ef13e567ca877a9f8714b4359420f841e19da7bfc3490ada3dfa7e0c4cb1f7f1f7434c86ef8dde209a7dec1d90b453eee046845e9f7305240b84fb78cf63e627dac5711f6712642d04f899f121dea7d8c81f0ed320cc3b446eb90421bac3ca837a9f371afc2d28f9b10613ebe34586d5065a1aca7d6c7fb0dde1e641be4fab9ea600ba7d4c6f30f213e9e34186ce9f4b07841be4fa386fa0c147d0c7910ee720fc3b94f9f8b423e763eb8f9b90661fda7ccc6b70d9d1dae3b5837d0dd61e527cbc83d1f2b20fc3b34f7185ea3d5635f8f550ed51ba637488311ee13e4e39587d990461f623f0c7e1107e1c9a7c8c1050ced1c6e377871a9f1f1fa43fe87829f1b20fc3f04f8b8fc23e2641f881c9f0f07bc2e94f858dd61ddc1824f838e563e06411876a9eff07ac046819a9efb0d243634f7b856209627bcc55f0842115a7bbc6b70d96195441e883f10153dd62d084ad9042208c3fc44a3894602d42564f738d060d5c1814f718c5a1afa7b7c01700560f727b6c20904fa0962033c05900cd3dae07d811c9e6f0ef479b4f6981ee04727b3cf671a6a0ffc6964f679eba34e42008d2a9ecb02c405a85949ec71a2435a478790561e1a7b0c3470d8d3d7e05a80c503e53d7620483fd1a613d6e02f868d07e93d6640487108be70fd42f986769eaf02ec060802e9eab208c41a4f53841619da285c68d0a16017c23e83f49ea31a243574f4f8d5a14ca7a6c0e1036e07c27a5c48701913d262b2845a9e8f1a1c35a4f45836e07ca7a1c0e11e791fb641587ec83f7159422f41f583f602c40fa4f418b6e3cfe23c84aa80cb016407180649e7b01640324f3b81ce0e5c16e4f39855a18fa79bc07d08fa10a2288c5110ce2142a2dac5c70b7e1b1a2d5c5b50b561b1a79ac1bb03e207cc36b85ad0d8d3cce286850b0d1a3cc2794c07d07723ca2798c4771e5f017c1db83f49e5b06ec2db84790b293cae02c847707e9018e02c80e500c53ca6222847508513c9e35f837b106220cc3c94f258cfe149c34c4f238ada3c861a586c69e3f0d2478ec56d0d8d3c6e29d86bf0fc220fc4174f19841a096278bc26d1e2b1afc3af8813106d3c4e2b286c69e2319ec35b86050c0e18243198f0f8d2e1b34786c81d1e1720fc41e4f098a461a6a783c67f0d3112e625b84b9005d3c1631782c70cb93c0e35d82eb06a20cfa11cc20d055e08e2780c62d08753bfe163862f04d93bf6249849917dd) (ReplayFast.packedGroup 6 0x45be21090fca2db161c2a9516b821623bc8b4d15f22cf1dfc7c09026a2cb19b417a5163a01a44628b0c5710aa5457e0388073222d45760f783a2a2b7157c2108550a2b31cbc41a51578fee1682323c6470d9545562ba853ea2a701c403a902122a312c48a7c7e5229b1f64265514b8cda0d128a4c67b0d31451e1588370a28b208426586610d31450e0f085a6a283125489fc62d087d44f617a86630d3144ee25a8550a27312ec2a9511980e201cc88c5137a0760df20f3c1ed03ce032289ac06f00e60d241a58907117644ce1638270a2631e0c43a912f8e5e44b608a8174a257186444f512780e201d42ad8563224d44a603880750ad61584893c94f2042250a892c62f1175448e35f865f0d3144863af8273042e227a88fc82f05ca40341a2511da06e1a5288dcf8d20414466477911785ca0d12889c07500de444a88ad0370d31444e24a843ea22301c403781dd02e5443e4108698a21b1b5c3635021896215023d5c2b120411b8e02a87ab0f4e1b8c3828009044d442e03b80db0191442600b821ea20f1b1422b4d1f8abe155a67fc049013107de07481f6854b347c67982a519fd347e14d82991a3d44162b3819ea207164425d85508ba306f407f815a8b97174436085caa203038c03550ff837a04c287ec4bb0ab6161c2a850fb81f206d40bc815aa1f3034401a8437010d43de0ad815f020e154287ac2db018e129a879c18d0d8d43c60dc81f8a1df03ac16d431f86320c7c27745f78bee19da277c4ef0ced43b60c7818d213943ae2b586c6a1d31b4c3634315861a0c541dfc3bf0ced414e039829f20a5439e80e83dca1cb0e741cac3950d8d438e23b83f4a1c3048c2b5819aa1bf12c429d50dd81d60b7286dc4670e01436640990d78052047286ac3910d8d434e0e281309f433e841bd50d1855a0b6a867c0c303e107de2db81f6a19b0a1436350cb8ad21b1a39dc73b043143260e38f4aa18f167c24e50c5875a0f92861c04f07b9430624390a2a17f0c7c18c86769e970ae47a546fd84c61bf285ec6890ced42ee172833ea17310dc04250b785e61da43c9837aa16b036c0f850b3850e1b1a844c10302024222858c5e10c4142be806882ea15b0edc1ee50ab87121b1a854c00507c9429e3a487ad07d142960b28124a1470ae431f4329835603d419450a1803e087a84fc2fb06d542762e286c6a13712147975099875a0f9a84bc79b0d7d425615c8370a127011c06d82872123063404b507181be114404d46fd8066080404186fd049d1c1e1008707049d419e35f901f8f360df280ec3bb0ced403e3b98766a0073f24365418b83161b1a7fcc03f1e793fde41a8ff18ff616827eac0e909493d663e488348e8b1d147ac812a9f4f1ab43104f678d220c8a194c70f02550c86190867306513c3e07a812a8eaf1d5c3c583608e2706cc3894f0180de3fda41fc05520cd1b3e35b86ce907719fc80e4839819a3fe22f9c05f0be5142e285850c835b0a7c0d64837854241c2419c46b1fe120c635b9002905b1adc787482b8c123d9a411c6bb201d206e35d901e9027012c10f48098d6e3f52403c6b71f4d14fe35c853e8a771ae429d414d80e20532112c0550449021e0378086849f01cc127414f80e2053a0a8c07102a10fa602b83e887cf015c1f3408380de020a20ac07508290f9602b83e487db015c1f643eb80ae0faa114c0550451089e02a82268257014c095441380ea104a042c06f010902260378088900b1254780441780ea105a365c6b70d950cfe35d833e8a831ae42a0453d8d7214f21a2c6bb06890d0e35d834286831aec1a046cd8d6e1b32368c6b70da11ff641188048f63208c3d8477790461dda3a6c8230e991c6641187188f8720cc41847b790661f0a3adc8330eb51ca641987288e7b206c39e470190561c0236dc82b0db51e7641587b68f371e743cd47858f3a1e123b8c79d0ee11d463ce87508e631e74398471d8f3a1c723fdc7fd0ff51fa63fe87e88fbb1ff43ee47c98ffa1f223dac7fd0f691cbe3fe872e9003204c40347c790261f1a3d9c8130f6519be41f866e8fe720fc400478f8f1e1fca3e9c78f0fa51e8e3c787a28e6b202439a46dd905a1b723cfc82d0f3d1cee416873a8d7f20ec35f483590721afa418c8310d7d206641b86be8dcb20d435f466f903219ba008c6e500211b7636e80108db71b6c0084fdb80aa3f6a7e1c6891f853dee03d8f7a9ed7012c7b54f6d80f63db27a0c0e91e8110a603e8428813f01dc04f409b80ee026a118c05d046108d602e823484670174119423780ba08da12cc07b04b13c6603d8f1887eb017c1fa413180b604c2034c05900d1026603b8098812f01dc04b409d80ee02720aec07902b9056e03c815a82c301e40b0508f81ca3fba846c0431e8508e602e8238a11713741e1802ea11313ec33b5087836e3f8602d8fe0a08f114425347f18eda1d7e409875e8ec70d1c14447558dae3c4a0cbc05b036e04c20cac1970d8a0652383c7070ea9094614c80d306f20b420d6c073035a0cf4128814c8ea71d8c3a947ef8dae0d1c7894743803a00ac1fa47138dbe04ac2bd87130e860d92392c1bb0b6607ca128c72504a11e362ca87898976155a392d0470e491d0e3f8878c874f1d0c40d8788873f0e9c361839e8f7f1e3c3df471f90561c7a3a3c06f019e099c01980828e0f206c39e82188dc3)) (q (ReplayFast.packedGroup 6 0x66c0cc8045013524c631589310c4948e6210845ca24f17642eb804f224d48de1298626a46b18c4040923390321f1c22152318d221422917c6c10836116a916c119220948ae01784b909c604640f852298aea14ea7accf591009489e1a58095051948961ab837ca447012404f522187420af432b521f842a485a90ec68724371b5435852198ed20bda90bc6e51f020bca712ce251d160bf475752158ae21692909c5232229364e1338d92a423124c32a520f853a1c02906c3b11fc9472605d80ad00fa01dc8e4520b9de6168a904c52f2381481e8198696a40b18242ec52039e161b32900c56d08b547fe31787c2a3fb37146dd81691aa547ee17a91f98ee220a434c51f780ee01ec14651f585c6043c17a51f385c60bd28f0c34900ee01e48f050258ac640928f8c35d1059247e48f86bea3df3d5481151ed903e47ae3b49022a3d319fc8f3d03723c5479629585d2a3c7186434b51e18ace07bc0cd51458a3220d437287dd2289477e08982f521c2477628d91db8962132a8eac07d00f215748ea486b821e044c43551d98996475e17a90e18ee21f7a00ac0770046005403c90e10329475625a8556a3a70054012821ea3a30b7414551b590321bb432a4f85902220626e3c28d017202b416e4dbd8d761f0a6c1cd831b790c1633f83049b0746d46e3816b1b0538ee7c288429b7b36f471d51cf8c5a20d2182c3050d3247363788828a39701f403d862aa39312ac22d51c785ca3dc28e2c5750a79470e03e80790f11403e33f82eb05ea403c1824fa38cfe0bac1a88fa2a3831a2435951bf8dda20628a6d14d0dc946f68b184c8a3771b141d451b99b4205a473551b790521a5a6decdbd02da35c28dac16702d235526c3c16b1b0d46ce6fe8e4702d636828d8c2af041a08ca8d7c049013546b610886768e1301cc14a8708a357081c1195131a2620d2c04c51a988d20ec41f69079082d469e1dd84b307b91b6e02a81ff0db53bc606780d3188939de77885990b3e39da778cef10b3a39d28d2c1bf02b5468e34086cca3430a9c16d519f854e09dc8cec20904b120f641e881ca33712c429e512180b644828c6c42f085a355a8b5c2c71e4d44fe32b91358dda2092895c6d30d1214bc19786b2a243017c28851198096048a37dcfe90df602120a6c1ab01ea0532889c2ab05ad3bce3fd88349dd701ec15880c89d8704147e34da7809e00ba1d3c68f0ced0d8e14f820305fa08a41d383628ea70a541688753049925ae14a820104ba093a030c0c7016a0184119496788fa369a4acc52b07b90b7e06e809a85b30b7c05982d8929f3e043ca49438ada02540cf49079e161b2a44fc6d50d8d21d62b184e0824f03e40ad4121824e005c090443d920e250c21e912b12ce21d4297895890eb227c43a807100de44b444f887503b21cac38c8515113e21d40888140920f44ac4b3852d087922ee39487f6913f10f444f894f2256259c45d851511df044c8a948bb8a5a250a44fd12b12ce158445d86c70daa241c4b5889f021601c403988ef06aa459c1a14eab896a138245dc07100e60d2c45d88ef05ca0d143c0875f0c5e44d2498c2b31ed9227e2b0912b12ce25ac03880730d8e1b544988907033e072c477835506861df43c9889f06fd36c62989192926344ac4b3896b00e201cc36986d512b2241c6d888bb012a24c431691130f8240348c64db1a256259c36a890712d61adc6d5c06f00e618bc1638f1504e1369e1de83f4923f1cc40ba443da2d610f23e2c6b7103110f621e891f227e250c3e289590a2e01bc6d39129093236c422284a29b4f10f448f913f12861f144ac851700ea36ac498849109463bca21ec91f227e250c3e289592242446428b843d2256259c03a80731b4e0f1c4988eeb1d561174363827b0daa3b0c483889f8596227a775c91f227e250c21e87c512b2145c89091191b4e12641e389312256259c0378eeb08be1b1c23a86d5120e12ac074819f1b0e077443a4eeb812a112443a81151c25369e48f913f12861f144ac851700ea01bc7758da709323bb48ccc4490945465e40c86ed0cb9448689088ba9b5701d40378dab08a21264779513181be026a894c049089a449e1dc83dca24325ac35b806f00e618bc8908818a24b0b8c3b882f28f8b247c89f8943087a44ac4b386d30d8e1f14892911980e201bc88c834b22611f168958967123e44fc4a1807500e21f14810894f224e44a449851638fba20d2894c6890976161c87e8509083a10641fa512780ea01bc1e3844122c61f023f3c1cb0b991f163f58785223110f621e8959224e15942ad85670fca24c44a788750fb20f1c2588115099d10f6038807500de145c3f390212252253c43a855f126212441e3843d0f8a1f647d9c11509a11f9e03a806f0fce1f1c7d9894f0abe24c424883c708793ece3f187f70a2e25ac2ba8fb2a27f25ac038807500de464c4a791730ad2158c4988959092245543f387c7227d46562ba85a2a327157425a84e2a04b12cc8125191897645ea8c7c4b509cd4636477918b86aa0d0a8c4c62d0dc9461e3169112a25744ac40f877d223145ee2af867b084215448bd8624a30b0f5427351838d22144a8c0c691064945fe25984e4a2fb1b5c2e4512b92d619ec8958696a2f718cc2b886caa2f30b8c8bbc357060945d62ec85d7009e0eec1ee51738966138a8b8c3d50bb9) (q (ReplayFast.packedGroup 6 0x16a42d785b118c231d40d280d508ca0c0496586c718be01c407a88370dbe31b417d9278801b0164635895b24de31d493e846507fe307c69990b110a20032699c0bd015e016406a80d718c231a41cb81f8983f016c02c8c5d017a02bc0d781a518da4b54630400d80b231ac1808c1f00ba319402d8c5d00a200341dac2e10ced0c0602c805d18ca02fc05782a1052e31b482c8c68801b1c143d383ed001a0ed41d986df06021a54337881c994b16cc2db8c7707fa31d2301c0590b2e1264301889da4de31d2301c59709320304057805f00b2180c2558d2a8c071a9497a86030a2a148c200851725da25144b292b10d22235c45082f9044609163b6874f0489180e97a84990d4a4be40d6860325fa179c97146038c66017c02e86090bc6180c4b2861d113906b635280c1017a02bc02e805b00b2007400984ab1a6e337464a8ccd1a6a34ec88c906d09aa047469184f302ca0fec69c83350c42178433b8595061214d468b91a91a6615343118ca519d603d410181aca5ff0fec69152fd818202bc02e805909563372971c6330d4a126406080af00be017402c92e3095634dc69a862109e6181a971c6330d4a126402f805d0c064b8a97dc4ab1a694be606080af00b2126497bc4ab1a114bd606080af09564bd241cc03310714a4e9498ce2a5eb126435280c1017e017402c8cdd25ea34d429192ed12ca179c31f8d3aa5eb0854352906d0bb94bce2a68594a5e301c441c52ef86920ce2976c5230a2e2514975c68d25614b8e9718964a5d31da417c52e78ad245ca972c0bd015e07e2971cf750d354b860c88096a19b115486652df896615a48c252dd8d1a49c296dc67b0d954b662108624a5af025422f46e78dce0fb296ac38703f14b4e1aa8fb6a5a30ec420952cb817a00747e35279817e02f41c18372a4eb207c3b482f2993b32746308c3f02d2317a64ed275188a05ac64e527582da059c62148d5817a02bc0fc9272909f01640378075109e313c2268d068d4b235495286a524ea4b2c3568059017a02bc00e801303f249cc93c83f71fae340a967c49911a14b363b59026a59702f435280af03f24a9493a86ad00b24a3c65852758d4a4a9446a852d24e94a1e02f80591a0a0ffc687527d80be016493e5275817a02bc0fc805f00b20074009812324ea486c64d813324fb31ec1ff8c70a4eb00740098123017a02bc0fc928f122a044c93e4c9b80be016c02c8c9b07fe324290dc05f00b233041ff8cb68d4b1b5495280c1017a02bc02f805d00b6007400986a50d5a1a8490d83270cea49d409185130b2a4a1c93952c580b2340a956c05f00b24a2663883f718dd49ce02c9272a50f07cc94e927ea4eb14b4952521b8d4a235490d9275258a225a90dd2a50d4a1ab402e805919a91a96352888f8d160cb490d46a58daa4a9446a8059003a004c94392c925960ffc352852d02464a2444746a58d4a49c402c92cb07fe01749568ce2a597017c02c8d310c36016402f801d002614b4091888f022631c2964c6890d61350e1ff8d42a50f4a94464805d00b2007400986890a5a2454091811318ca22241119286a58f044c26852c58932222285bc2e3216d4b0e3b492c18f264afe1658380a4eb187c93a92ad89324ab295ec05f00ba016495dc3fd19b549d630f9274a57308ec67d52afa5624aba955c0c1017a017c02d92aaa56f322409a8c68a56b1a2495852b380ba016c02c8c8500ba016409a8c64a563017c02d84b30a1d4abe957851f0a36246a957c93d0a4a2452956c8d10446255a955c50f09761652954c113111d4a9e46889570446225a46ac8d5254b448406080bd00be016c2ca86890976143a951c6d523814a866858137191549ce9398c6b00b6016494fc133191549ce02c8cb091ab49cc46a47458e8a08a2945c01d0026048a943d271123949ce279926f24e61ab4943928a91ab14b446a529d817a02bc0fc834903e5235646a926f1dbd2356344805f00ba1ab430288d5003a004c0918d1b80b6016464c929f197d235694e80bd015e017c02c81f9070e0cb46978d431a36179446a529f826631e268dc05b00b2326417e8d1aa53b017402c8ce0a5371a0494d4907920e1fd2422c8451f314a6e2d087f51e163fc631a86ca908b3fc4422529986ae201c94bc37b252b1e6c4235293847633f24a1c34b12854a463b482f4a51f246c0f088f6a51b0bd47c087f8a517017c02e80591a5634e466e85e524e22272944c11318f54a1e02f805d00b249c46958d3919ba179430d891ca50b1b1c2b5856d07b94a0e656823f195d4a0605f80af05b949fe2b086c6a4fb0164630527ba1c2409a93cc05f00b2341293bc88924eb2324111891ca4e70164684527180be0174302526f818202bc255526d852e20fa935c10501f60662934c561033d499e1d683f907c94996091811d24c715ac27052618086019a013c01b0042009c01684b909c91e863d087baa4bf12141fa525d818a02d40fc431d856a0c7292dc44d24b30ee4214454b8a963f1a92bc20f04613c3e0d58f0ea4ab12f433b5253815e02b41dc804d005d10662af8419220549461ed804b0bb9493e1a5819b220a493607c8fc6a483079c9204867821e044c43347e18fc205ca925c4b324931a4433b52478dae3d82922c03f00cd490e330866323b149062b385cea47f12ec2a889670a2548f633d8694a477) (ReplayFast.packedGroup 6 0x139a006c30100be016400688539a0a340c1fb8d08801b0c04006878e907f017c02c8833996a32ec1fb8cb68f1f017c02c84d31a4234ac2028d3089a71e3c69483f71a710036006857100b60c0441f8853035a017c35684d28e2b0fdc66e470b98ae0fdc62844eb99ea0fdc67c44d580de014414b80cf125a1d820d6c30110a6003402f8059035a13ac7eb84d5196e1c5463844d59fae016426a8c6f0e2a32d226ac0590e16170c63083fb09aa3302385c3f71fae016441f8715197513ae0d6830110a6017c02c8d051a0632c41fb85c31a1106b6419830110a6003402f8059035206b46358d051a0611bc1fb83ad1a1216ec275870b189e41b486a470b8dfe0304057805900a2007403780cd006a1c2c15084a71a0210ac042816502d2469464f44eb80b2017c682846f018202fc3d683ed0bc2179c31f8d10835b0c04429800d00be01647eb84eb1a4231c40d684d51a6143562e086c6a0db20e483641ad80b2017c2028d2b0b8206b436344eb90a60c047eb84eaa13b1a343024fd7803a004c2dd85630ace047c41f4ea180b60164647889d87ee32523c7c3ff25fd13ae18088530f1e1b1c2e084eb107f01649568c748f1f20fc02c83fb18de06b60d6878f251520fe02c85dd107e1b14009801f0d5a087c9238338907f13ac63d483390a6017402c84eb18c91e3e29892ee8e2b46a484e408784ce021a26ac57109aa3e9a2d4c78f0e29135602f805b0d1a144c26a928a89a714cc26a85130d1a3e9a180c8530602134c02c802100260f7426e80c1015e49f463a89590949134e00980210602214c75086ad07ba134c006857100be016c289869106690c06429801d00263f5c180458580b601640d481b119010c0600685a9107e0c04215846f00ba01640288c7518ca31ec22285e518e620cc1d887a50f721052180c00d0b52214c750883f113a165c237805918ea161422885c3187e318406683010baa318a44ec83f113942c69408c7d8732435244ec059113920fe00685a908de3a84429805907fe31ec1ea883f0b2e3d3a41fc0590b0a1754631849b060116160378075187e1134639430180b2017463281ff0602016c62e81b100a21c1438590130f1e161463e883f045208ec17e8c69216231b263ec0c1017e01642f086350c7e31f2858c38525011bbe377869a8c0718d41ab91a28b53214c30185a89fe71dc417c4fdd8b8649ba750c85300b23a8426e8c6a9d4301649458c6a914b19d4339851290ab34141fc8d0290a700342b8912090a31a5c7d882f490971b5c36383930b9920e600e80131d41204e14e8ff2835b0074009811c801b21440d6800d00be016c02c9121102620ac4298d2d107234ac6488d31080634842ea8ccb03fe49b436b86d30b724a0465b8cf701aa08ec42a848d1095215602c805f250233dc45288a10c9620b2429c05f00b220ac89092bd1a6a34fc1fb84651a4a42c42ea8ccf23f2017402c8cdf03fe016c64b80bf017a014436b86d30b724a0465e8cfb034a035414b823b109634641b982fb044a404c382885310aa192c404484b852e069402882fd06f208944258fdca57b0164890805b07fa0fe464a8d2324da16e409b8cbaa54f20f4817526da16247e62e986c7235300740098189023942c6010801309be23462b283dc9027030405784a7035a0034428912111a2204a1f1c29703fe099c1f1506d815e004c97043e39e02021c1f186f92026089a82cc0331e013a861a5811c9027204c2ee4e9f847649b2409c01d0026007c40985ab0696049469dc4b310e924b605f8059003e096c12c892d188e09746254957a00e47ca468c00d035a2144890844511a216aa496c25f04ce3312468c3d5017e0074009801f024a0d2c44bc2590c55214600684eb035918468fc90268c07137494544eb8a564a2a0d6c60310a206b44ab86a512b61844275800d018202bc02c889720da234244bc1ad0d4a18820d6c4eb0d4a00348368851018202bc02c81ad1a060fdc97b41ad8c06003427586a500b214cc26d81ad24de24b469141ad89d61a94006805f0d1a180c4288d3b0c1214544ad80c1015e017402c83f70956337434d88250dda225c3038633035a08ec32d4d3b8d4a256c06080af00b241b430b88d19a520fdc2558d3889d713ac30186a512b64bac4ab861111a113ae42886030d4a256c06080af00b224f428e84eb1a4a0fdc97d44eb8c061a944ad893d0a3a016402f83c524de20ac275869a90a3180c352895b00be0164428893d0a3a34b435285329a670d2c45b4851801a34cc428860300be016426d80c1015e12ac695892d892624b400e8013003e177410f92d7023934ce428805f00b234b4690840711a12146301800d10a20f54352895b00be016449e851d20da34b24afc66305e9234630186a512b64ac44af8691205e2344652c81f183f1da48f94851818202bc0108013094a0f7426e883925621a4434692a69073017c02e8ea1257a3a7a006c00d0b53017c02c8c7089d7207c3eb84d0801b01646358c79001a1a94344852f0da631dc35783fd07f20c0463a84eb18dd003602c8c790c060164635800d07fa10041fc8c7518f631bc18084eb0a52256a275c05900a200840098587204a329479485d507ba31846398c6308561144965807508d230fc41c8c5e801b016402e8c6500b631746358c7709d613cc0068587194a)))) (q (q (ReplayFast.packedGroup 6 0x34099838f00720b440088725001a1cfc01c82d1071e17547ee86ad0c1200441e28515017e017402c840f19ba33343d988251e761a6c67c823b1141212625884c88e7f1ab4078810b018202bc02c8cbb208e34c46228caf1de21cf429983d509491cf602c805d195a0a5c0378c530b5e346c0d8846f0dbe0bec17e927919650b46008838f00721c9400682d11092030405780590e7a22c439f48498e721364363810b018202bc02c9025253a1cfe2558cba8e734b7439c473d8b82171465d473980ba016436d87390bca33747ee8cac8e73044c4a046db80b234e47ee8cc087c31fdc2d342d18266003210cc4af0991004600681330021035e0ff8e9e80230e3c0068039021601641f080110db6486c62286ad214242c42998caf01ae4b7c02c805d195a0a5c05780130136175412d8cab006e07fc11d82190e721cf439f8765044a0b4417d837706651b6e05e80af0042004c0f9929d11623c741ee83e389b21b1a008c3e10e4a0ffc1c78039001a016446880110b8a1b6c1f18c5a8db717543568465017a02bc02e80590d8e16c41c981f121aa0d2c0be8c49189a0ccc4968c4301ae0a5c17d884920f50f8e93e81ef21a90046010801312b20164622844d00ba004465643e1871e0034392803907c60f54654838f001a1c9401c83e309b200c4078852d07c21b1c36d88b187364b9236dc07f00b2486c2ea90b119560a446578267116e124445843e180de017402c929d195a486c2ea85b1195632bc0ff82970476099c10c87390e7e1b6c1f08226995300343928039071e0f8c3dfc10b204916c663e833887c70344018807f091203c402e805900a2008400983dd08561efc2258cb919de1ab42ea8ca9195a32ac6a185b1216232fc65781b104760f8a6a1c44b0216173c2c392cb032a219a654c42b017a02bc02c85c50b663c4c1c981f102ca05f404283330df20bec3878f0f025606c46544cef804201fc3df801307ba112c65c842b01a201bc1ff8465017e02f4057805d00b2014400f921b19c617142d98f131a860e4c0d881f102ca0d2c04282590dea483c6774cb98a661ab4355921b253a1b1a3dfc02100260f7424480bd015e1efc7a4856d0a6607cc356921a8f7f0084009845b07b90046215846501e201640288cb9243601d41d885d5195600dc0ff80110f7e10526bccef30b4d328e2a6815c8eb301c40378073017e02f402c801d003e1d646218c4b04b20d2c0ad475980e201d4057805900263284898844919451c2612687590e111c5602e80590e2a3362698c0c1017e02bc9564c59818202fc05790dd095616ec63e493d82da059c6bc48d580b6017c28880c1017a2352427c0c1017a017c02d80210026144442783dd11ab464c2ca438f801a04d41c7484f80be016c28892e70ae21a9449e85170a3a256a2dfc3810b4e16e63fd8798871f0164392800d017a02bc0998cbd071e34941fb8d350b7246940fc45b9821649bc2df84e921d90e3e02c800d026632f401c80bd015e0084009838f03e607e494e839b25090e3e006803900b204cc65e88d1071e0e6c1c986c6871f23443928059001a04cc65e91a91a6a02f405781f1071e13562dc86c6871f0594232805d00b2337c07880bf017a014400f818d02fa0d2c62c8ca704b201bc06881ab19da0a74829907b213e346201cc00d00b200e41c781351a150e3e02d8059191500e602c805b191600e402c800d021649cc39292c507ee3f74684403980720164006810b24e61c9405e80af1fba3424232838f11aa07c446885c50b6634340d884d50856213c363816500ba016466a80bf00a2007c0c6834b189e096406880851a62339a26ac021002625621c7c059001a042c9398fdd1a12008400984d5250e0f7426c838e89ab0ddc02c800d021649cc7ee8d0921263324392846500ba335446885b303de343493e81b1189e4394678823b09a94a1e006810b24e602f405781f30ada0e3a849c5d5250d0e3e02e8059001a3354085927300b64a741c786c68073017402c800d19aa042c93980bd015e016c0188039006e313c6818cc92142424c82386c71a1217140fc838f871e0c8468082fd259d411e06080af208d4286010801308aa4282956c2db21ba12ac2dd9246a4fb02f4057801303e207cc04b85bd248d49b61338082a3f30b1c1c051a9a4de46962db9120a1db07bc43350d5817a02bc97290ed03e1428626c83dca0db157c22d4fd7893221ba650c0bd003a06140ad4c538b76435241bc01321411c9602c805f00b632440068d050e4a04cc65b478f82da0334042472580be01647eb8d2d00b63244078878f0e4a49bc6954725a5ca016402f805b19220e1c68a81af00ba336c1cb8cf7052e0bf439280d7091a1b7c41b806f194205ec629478f80be01647eb8d2d0b86016c64885b31a5e06c43c7872503de0ce2392c05d00be016466d805b192202f4057801d0e4a07c40f98d2f072e0e1c2e18cf71a2a34ac06b8467106e056c6504fd780b2017c02d8135192116e62dc9120927b24f4291894491a30084009856311a11e3e02c805f1a5616cc69784670b8a16f402e8cdb017e02f405780510042004c00f86ad0a621e3c1ee86c708560e4c0f88165031a0d2c629825900de00c4068808519d234c690786f4835b004c00f90b3043d003606080af035a12ac0064c578a6631462b483018966) (ReplayFast.packedGroup 6 0x7646bc52fb818a0dca97cc6611f31443e3bf867b221d4bde1a3889ea5eb43ec2e652f3801a2492491c00d12454bbe00688f6a5db0d5c7a552eb8292445a974c0c502614b9615892e3837e0dc22dcc5b90701455e3f19156a5c3042c81352d78286445a96ac02b0036048a967c2e305ed4b2e08982f4a58b19ec7e052bd897a00ba828d0510d313f060898fc0a56b1a0c1ab86cca55f1a3428452ad8d1a181a7cacf9521754aa635d91c6a53b0d548178f8921754a1e7c79020a50b409c7d8902ea4fb08242ec4ef19de2210a93ccf970d9949b630b8694a49f0f142eb40ff837a03fc0ae523d8d3248e640f8cbb8ed21f5c65d521b8cda132a907c21524130f142ee51a981d212aa8d2d2750d3544c63b591f29cef1adc73b511f8f861b9440f8f8112be1a5a850c61f214143fe08a82f8a1f3187c2eb50d5a2c6133a85cc4991af142c63568cb09fe31a047f850a18d0e17fa84fcf8105f13ae632886451c31396675a8e590b3a3ae284bd2e9103d424e25892289f1712c4914867b1f15414e08a9052905712fc33b472590561c92848c5150a2141ee07f8512821304b425f8108a0a70774823d1f32023253c1c04fdd9f021f927c5cf8b0d2d3f5e28c84d09fa70b54148437fa12e0dfa7aed1171f2a408a41ec83d0d313d3e7858e9e994b32947834f4ba26e3c1a78cc3d91de708742ee4ef1904240ba777c77f1d433e0417a4e9f8c6a468a73bc7c3103e40ba739c3551045385635b87c3103e48f26ffc6b70cf6479a6f6c2cb232d374e15382dc9b9b1a343104d879bf637142ce8dfe90c300344304d4389a2438417c4d33801a2452698c4990cb9349e0ee8170917707742d388bb02e1346e1ae881b19df41243664cbf9b96384c2ce8e1a997745942654cb98d76447a48fc115123d32a635b867b2229166681b869a898f145465485990b3e39dc2638dcc995332a4777859b1ce532a62638e150b363722650c1dd1af1326e2b3924e90771aec41d4363835e0d8a38ac0770e29326628a92ae810f00cc0434c958abe48e2649c0d12171104e23184128b8b07042e244d381ba134a46ad02511a91e3e018878e990315b496b431d83860c7262dc357100d316607f90fe83ef06ec0fb454b8382152a629c52d256931263699208988b0abc78c4c41890e308615980c892b712542d0493d8d6e1ae44a9492d8d762062468c07100ea12bc25a8541129922de103823091631f2440a48a1855208da437c0db2121213e1038234907f0efc87147fd885218aa3dec65d226a1a6a3d2c675064d0fa61d683e884a30974128479f890e1d660e385948e7f012c092473d927a361c71e47398c16186452547259a723d7469f454b820e152a38ac05901b23d2a112c1ff05420892385c4b50aa5049e0e081268df319ec7e986ca88270ebc21684128db717bc92f454f820e153c7e3466b81c201a22e2c47f25e5170607f8fde8b77107c31245b181ee0c3409845af8d1a17fa2c2c6350d9a210c3bb87fd060619ac2f444eb9bda31ac0328dd289a709ec1f1c049012d0b462018437006a034423283ad24ce1e943d3879f0f9e0f2c28d849c835b0eb423290f90df21e9c1f2403983e6491c0f8401181c601a2006c00d0e4a004401c805b00b2042c64b83fd07f23254647884f2242016c02c8c970b6e063609c8c808073016c02c801100721c940d6818d05a232047ee88b11d42325464d83e31e9d0b460e5818d035a0044392800d02160304057805b00b2008400982d1188205b426984a51d4232541ee8fd709b2067a269c00d0022016c02c82d1188205b40e5818d035a042c06080af071e3f5c2558c94871f15b40cf42d180b2004402d8c21035a145401c872524de3a8464a90a107fe326c24c86ad2162256c644869b103e19443e1418d835a004439280c1015e06341e284ab1d4106360d6929d00b601640088725001a03040578c81191e063464a84a5208e10ac2228c41192600c423483b10f1e1bd43ce8414831b0164008805b00ba321401c8725001a119464d849901aa1754641803703fe0b446448297071e3104650818d18fe0d2c0b3886e871f1264006816d04ce34cc7eb42d18d8a42c20d6c1ad0b5e170c02d805900221c940068c8119321614629838f0eb20b44620438f88de016c02c80af0026411c8988ca1191e10ac2248c7f075a324c07981670a72104c3de814e85a3016c02c8011035a1c942e185af193216142378c81001a00c4066816d00b2016c02e8c8500a234c464482970e061bdc93680831906096c41b418d85a202bc02d805900a2004c650809b012e31fc226818d01e6324c64083b103463f92168c0bf00b6016400f807300de321c620828104b106b6008805b00b2325464d87251d4206b42ea8c82835b016c008805900721c9475088d1001a42c4644805d190a042c11d902525510046008838f001a03c401c87250216016409982d109a6170c2e085bb18b232bc27581ad0bb913ae02c85c30db5134e02c872500220e3c006803902660b4441f85b30b6216f42e280f109a613aa2d8cd2707ee34da275c46f03621c5402c86c70b620e4c27590d5052e1c2c199806f019e404236dcc451de21cf2269c0590d5a134c2448fdd0db60fec65a42d18216030405e80af05a214cc25984e70ad615a40f984a5107d0b4602c86ad0a5a134c24487388023)) (q (ReplayFast.packedGroup 6 0x86c3198609289e18fc2f788f6a8d3016c05e8371064123de1a5856721d201f447b892328d2109c2c5546992461a3c03e94690851518631686be91ef01f4a3584270b16003449288f728c223722c5c5670696079c017858b02ae51b6045819aa8d71a3c03e8429004251a61e094651937079c064808b1935162e2b380c902aa162c01794678986154aa32c58f025e144aa27c34b0ace43a4a2754638c5a465a7c2cc170d723e12a30c3551059517e04a922708420ab416e80b103da326aa2ac34b051e0a24045907e9e230d2c2b390e90c56120403e821b043a3c442eb83b90852515ca2a545b96662c54a2d8aeca8bb2e3c5d78b410c5a1adc8f7545b8d760d543168f26a8af120403e8671098600bc05f92710c7d5156a2b863d0d1a5152a2cc23f19a951562b3867724e20bc40f3926a9e23120403e9455084e516433884c3005e017402f80bf001a18fc4918925119223741ae8f10a8b3109c2b3848100fa515c31e85ed0cee0bc4935801d03cd515e2b3848122db01f431f80bf005e055c8b65455890210a401583c105e219dc2f68620a8a718b48f35451893212545d94eed878e145c7764f8597ee2ebc53c862d05963e129b0d361174229ac59282cb216d3bc677892daa89f18f4310544d8b1e172aa25c335073d51262b39246a88f147c5e654458a4214a455754438d1a1802a20c50f21a61422457c00d115d50fe05980b106e550f619c8326a87715c462d54398d1e1802a1bc35706f550d619786b0a52b4a543664fc986ae3f2474f449f8942127c06454338ad6138aa18c2e3285a4dc2a17c10b277512b60e584aca85b1454a0f84e2a8571f542655429879e139aa13c66d0a7920f633d883ca84b12f498253558aea4d543ea503fa07e1272a11cf8d23351c2614a8708a843092c77f5203a1c2133a405d2031015507e0858f70a83b0b8c965541b82860662a0cc52d22e5505e28d85a2a82b198429e4d79892a35e2a09c51b0226486e3728f710fb2486aa08c1131fe5503e3e1879323f1241e48385a2a81b316ca05cf9726513a8675086cea81307849b7540783c216fa83ed07d0cb9501638e87fea8070b1c7829401a7ca0dea9ffc0e1033d4ff67d293fb929e0bd29fcc7690e2d17a611185e8a7ef044c9dd53f58a1a143c2418594a7e706640cd804502454fc60898d42a7df0adc92b53ed85c6477a9f5c11323ad4fa62eb804f043d3c3634c8f0d0d994f9e2928bc2a7cb1bb43cb53e381d207e49f0c0c509514f7e1658a9ca7bb0b1c1628a38a2af455c29d504d83c2413435f53db858a195a9ecc4af26094f5e1638f84a7ab00640148122a7a73e7c42453d189322ec29e7c7fb10294f361658a04a76b4ed49e5c04903393f3e7e783dca7930b1c32b4aa5a78a2a941658a06a78b0b1c9e253c782260be29e2c2c514754f0e3e188410da14f0625d8676a77f12242b885a0a3bb044c8ee53bd842e29aa9ddc2e31ee14ee62909342a76f07841c04fbf8cfe3efc4244f759eea1a629dac199033a036c04d53b3803200b41ee53b189fe19da891d1230ee20bcc33386632229471625891c4a75f2fc41e38bd2a75b18bc88e53ab8a36147c5e853a98a4e3012136c2c504d916163418584a74f2cac28b8b0a899b1bbc26653a5a10e3cca9d0d3a117294e8e161837aa743148c5be539f96361474583539d959a0b14532539b8cda47ea7ddc0e91f754e6633d867f0cfa2cc299cc4952671195624a8654a72f373433b4015815a02dc0fc8014a72b07e40cd53938332067406d81f8a24720a48914a1f943e0b2c57e539188ba037c255538f892a3fda9c6c67b23f54e2e30b869aa673149499c5389a2ca14f29c3c61f0d694e160f583a4a7074a5c3665381842e0bca458c8b10ca94dfe89f902ea6fb15ac9b1c4b326c54dee95a8357252d4de608592dea6ef045469353758a46185c70a5373842e4ca29b8c67f22294d1e35c9346a6df1f0c3c98380a6db15d47f8476185361d829abd3570cbe199c8fd5097a12e1a6a9b5c1d902e14da628a9192a6cf1cac3988f810d7e199c17a5365821e075c89853638a5a13829b0cb2517420d5c60b535d8ce24d729afc4910b414d761168606a6b7042c0ba5359821647ca9abd1151d431b943318ea093ef445433e89f6a6ab3c2c403522583ba48929a9c04f0096139a9a8c3571e4d1bae3758696a69f0d5c85b4fbb8ada3eea8a2c11522894d3608984caa697044c97f53498ee24d129a3c4b123794d1633182f2a687044c91e534183ba44c299fc0db012d475e8eb84d0a67b08541e28d428cdf0b8c342866ea6772efc30e8a5ea67307846bc53378d1e0c9a826c79b20994cd63ca871902814cce25d92309ae735cc78353318a5e1722997c7df0e3a0502996c7df0e3a04f2995c51922294ca617182f29fe73fcc35f444181021102993c0eb05ad449689286bea64b3c5413953238a324c8608a923ca63f0034464531d808e026298dc2e326194c660ee9066a62f0af414453158a3248f2989c4750b9148f6921923ca6231454918513186ae44c2987c66d099d3ec67d88694a61b0854179530b8ede1dc43ee86bf0cca133a984c115260f45942675163a2c6134280fd01f108d35ce17192749ad701bc0388d7d1ae64284038806f087a46c42f38d6aa60b1a3433b530388ea12aa980c6870c0d4bfe84b8698a5fb) (q (ReplayFast.packedGroup 6 0x54b67c19026a26f44dc34b552b85ca54a608791fa9f2712c408884cb1f263ee29fdd3fb2985549e2ba88069fa7022c7e95525809201340ca55238c4e31143035521a9b60b6a9cac07900ee4e52a8fc3552705547603b807d08b9546e03c807d0aad546609695178a1e53242865515a916526a34ec07900ee02b405b869c8e4719d48c0432986521c8aa89c3d30bad3af62b08ebcaa2304cc64445f98bf219daa87c34903de4412a86c5710b99542e0e383709d7b3af42ab9103038203229d3c68f0c094e7e9cf93a6aa13451c0dc81bf0335541e10d85d8aa0b06d47e35503833e066c07c9118a98b53145d75501a7c21652a7fc69124a953f61aa927920451f9e2b887e706f905f62c394fb02fa1732a7dc58722713e662b88f98a9f332c494f8c6aa9ef0b94a7254f58b0e1732a79c6b90d762db2a78c3d3096e139aa77c6631f3153b6a708ae2a9d7092c85d54e98d1a20aa9d1c1b9294207e2754c6c3033d39fe1aa93a29b273aa46c98e7ea72b02b405b9394a99f01f4a6754e786ae0d5453d54e586aa0d02a71c33906455386a4594dea8cf055ca3354df89764922a6ec78d0aa9536e15382ad0c4d53661538258a9af02cc12c53e181624f82a4cc5d92932535602785d6a22752848894c93806a324aa69c20b27d153460df8fc6a21300a488454cf877200baa55d4ab169614745af54ab8a3252aaa66cc9718ed532e52f82231801325e64b94bb826632f21e0c3c108514e7e9cf852329751dae3b582f2a993120c1fa54c78d0645e2a62cb7906a22ccaa61c35506f9530621386249dc73b3c77186c91dcd52fe0aa8552a97b0034a3e8888a9772c0c5838519161552e63188a5aa96f14cc91854b58d1e51fea458676a8af515ca3f54b386aa2b82a58c63104e952be5108a3106a22902a56c2171eb94196a449065142151f6a3e8cc88487085c12154ab8a462d1aa54c2172045529e5cc835516c5529619381030ced528e0e38510a94302cc0588370a93f0c34287549d87fe3412a4dc6911055526631590550bb1525e4248acea92b4e6488a548b85da522aa34c05d017e51a2838c04920e1524e1868676a9232adc56b85171595523e06283f489f713ec277548d89763af2a3ed47d19e1064e0c98626a9170bbc017548986ae0d745115487801a2222a42c2b70465520e2908527177d3c3633d8f0ca90307849f3547f96820d7457e53e78922169a9d5d3ab27ce300aa3ec23b19a951ee248840ea8df1a4425f82ef0ced51ae2b584b9005e046427153a9a8de51ac9d45479a0462d92a3bc095240151d691886910cea0c8a677c35519de0d0aa39c62d19714e9e9d38b1ea8e3146457253a1a7422e145cc8517174d4e869d0851d0a322e02a37cbd91816145c60d546b8a3a14645e9545f86aa0cfaa2ec2f12039516e0268122a8b32ce41ae8af4a8af0d5c1aa8aeca8ab2c845b28f031735513e0979182a8170d5419f90490da14e4e5d08575174d4c463bb8842a1d3159c87452718c5a2d4a8d2c0fb01fa19da7c5c61f0d0e18127c2c1b906e13d3ea2c8cf09e2315b422e4ebd8ac2154250fc4bd078523de81183551f2922c617282e315d11a760fc81948b1747b481744c7a8164ad20c9c1930bb2086c2eb804f0c560ee42c5848100fa0d2c263856128ae1b1c36c869d0c7e02fc061802f02ae1a2433b80fb27251a762b086870c7a49c433b802f01f649ac082819d0aa606ec88544c78772120403e834b0852496c2b69227055a0b7405780e7005e250c07c819a83275154304858b0c5612042088633069608542ea819321f218f42f685ef0db21b1c2b0856b0ada10a41e0867705c2131c2ca81c50a1e14548d28f851e220bca263c34b0db21b1c2b6862b0ac210a4015821b078219dc17884c70632460a263c34b0db21b1c2b6862b0ac210a4015821b078219dc178802100fa15ac2b084c706960a340458187031e03240e4c12f0391131e14182dd0162039c7e391190329064e31584810c7e087410d858b0c56120403e8633069602fc05980c3055a0adc15c81930ac2109c363802f0db21a9c261869d0db612a633b81010a1d064e1a5828d244e12a431584110852165401583c11f8e23dc31592271e6e0d2c146807f0baa087410a86090822287c34586771e7a0b847c5856b031e064c75e8f4f1162131c179876d0ece1bb47858f8d2622424ca288a530596196a988cb5326c22f7a263cb7b17122e2c24c84b1098e455e2ba91569e9f1adc1709311171a2d5c5f6902306aa3d3c3b353118c5a485a75ec609262222c45c88a5b16b62eec165849919d63af419e8e429163125431688b122814d861aa8e9ea6232dcc5d48a7317e22f4c35d82cb22db124ca314eed89223bb27c5c6c70d4e48c250fc2150db242cc2b5818f0326287c7c28f1120460bcc5b88b6b16c62d643368575098e12548ab4f118d6e1d9c3b88f8d0d7e18b45f78be921262f8250fca1f1cb30b849244a1fa622469247bc21b0c120bc433b86790d12489c10a86d9066242cc2b5818f11ee4d847c2945d143e3964745945b14e2088c60c4a1f8596287c5388575281923de34b881f0ed2408c9948ae915ce2bbc7c58ae48b1718ac240807d28aa086c10e945f1e2223dc2eb83b9085245b4347863d24e2162a8b6c5d70772120421494570ace45b247bc62b09025154a2f8f11043a) (ReplayFast.packedGroup 6 0x321e5cd8ba90a322eba633cc67026a321aafac519022a26faaa7cb99022a270aa48d54f292157cea459180abe304bcaf7c6910a1957b60878113131552fe2b094beabd715b422b55e980360fd2092c0450249579e0268124abcb0ce48c055e382262782af0cf4f1a1d4a0e9418cc09987043c661514f8962453c29d55df86aa0d5c57455ddabba07840ec8974abbb28ec0eb897e99a316549ca80c8998731a46618c7a998f04140ad4cc3847e319211eccd1047a330c11e8cc6abb74694a2d54b386ae52caaeccb2116ca0d445cd4cd38d1214b4357423d99a2090411e8cd2998708fc66155d78c6209caaeac6b70d762d422dcc1e10b72168a823c10f208d574e22585432b014c3e08a930f1ee156ae1aa95aaaba307747dc55cf89664c12ae6c4950b4d3e2608a8f709e0712c408884ca9b033c1c7c48f028e7b1cf46c0551d821e4d5aa6ec56907aa54729fdc2e523bd4e5605d80b700fa01e4a6e520d8d821b0c9ca516b80ee01ec361828e9fcb3e3c2a04e378c5e45aa6e1c2e527f531366e18d7f02d638da625c4692419051e3d38f58828b05140a38fe4988f312cae68c4704ba3132ae6c25f04c6331aae5c215224933963398604998b12cc295850e9897312c662826719c9091612282f6ab93259c871845aab8f00b401582f09a3f00ac2608d1f2aea1542779c3db1de5571614795c381ba0262ae0c21b22e14a561aa9295298556fe174810d05e956f61aa8945298556ee0dc9180ab7319fc8039328ab6f07bc2e655b5852e089aad9c45119fd56c633f9136ab5f044c4f155ad8d1e0caa2f4c6850bd1090e81a8242a62f0d44781837b04964c5aad5c6bb1e4d43ae1a590eaab53347cad3c1270aa135be6b79172ab4b1ae437255a389261972ad0c56907aa1382a8ad515005d47361ae867f0c26235c8e6902ea52712ec1e048d78446235a668d29319a10b9e17382f4ab3f0b2c501559d8b3a078aacdc55d0d8d20262ad856702b91e862b58808879b0ebc20a87a107995666259917309c201347b44fbf8a323efa71cd0250ac614ac6b7c04d09c12cfe1ae82eb067d1cee33f91e2801f2cfc71c8d6e800b099c00780050e761d02acbc0f901fa154aacac56b09cd2cfe0b68d6e95f72eb459f835d15f5564e34282232a8d3ea678183511f5150562ba8f0b1f1a505436555918b9203a42e6558f8da614c4357558d8c0a18fa6c0cd5f1b7e05a46e54d6f9b02059c6b74e3982d638e2aa5d54b0cb9562e31791969913322409b8cfaab13333c09b8c82862708dc1198313041d561e31e82570c4d56161a4819aab0746b412c558188fe4962abfc20d0be208ca63fcc7f194d55f68d2811c98ff04dc63f557b8162031425355798a2a4452abbc2eb068155d60e0815aaa2354446344ea18d6e3a82ab9c07300e235b23a9c20104ba1d4aa2ec02d005651723d1c1331aa51bfe3d186feaae30394034556f869643a24e0c9ef03c22702ab6c9d3139a15d44e5556b81ca12ac7f184a308ea1172ab4c6d30ba50abe4d0897f044627ba118c20d055e08c2ab3d2cb046e040c0618130a07b038c81e5565807e3da2ab1c03f0245558607081f8aabf12cc28652979d3e0b2c94b555daaba2ea40ec89c4aabb07840eb89f29e730ab48378f38a18f0ff4863555b8842347a31bc6370aee1b2a989c2b7046d16262c493130aa155667c18fb8aa6f1b4ca9b555787e21812aaac24b0c51554e23f8428aaa319d4339850caa9f149c2908ac6a4430d3c4069220901312e427047578c662022390c4270aa10cee25f850e849b0cec10287570499191e3fb88410c8e1682001c0710002000c3904e3b8d0638ec403554d83e607c42b290e4a1e706d40ad418f831e43ca965c20f0469468e2fa8f2ea24303842e94f7d80f60abc0644f5988d20ec41f2444981be11d42248099003610a24a2c9450f251c2e2ae870a9d971f5c3d7435386a60dea702c62d1eb1307e60f88409bbb3e0c0b848cf8a4e233a628cf97204d25b61a888f092cb3b442f38eca9293104431249458efa23c24a0c11523e523c6172834091cb149ca9448d785d60c0a46ac56b1ef912b625688cf8d12248a256c6710d2212b4006867911920b8c46788d518a215a408584e10a2a47ea46ac00d122218b425686910d1a19c4006892511921adca18800d124a1adc06080bd0aba165489085152929233e00689250d6e1a44464867107aa233ca1884d909be2352467c62d122112b648d88d7119e44842b8867900b6016400e80130a4e048c34c84ad2999235e34686910d12235a467c68d0d221a2446788d792ca251400e80130246044c46b896d017e02f402f805d11e20dd4813835d0ece37747028f0b0bce468a467c5150d2223949a188ce91cb19e434688e50a2a1a6440f8769283a2502472c2e30c164b2c4a4863523e22392965c6790a2a1a6440f87692595552e89a8696aa9333542f38d04aa8f0bac1a883029f17017c02e8f8aaa8b1864162862f26fd246e006891aaa870cac33a850eaa831ab489046e18bf65212112c1ff0dc20892a9bc6892a6d3c4604a8f108e2b071c38a4087819e021aa7dc55b29f5519e2b09466aa7f1adca794eab8aba3aaa389c0530e2540468089026aa7b0b5416980c8aa7701347b7811eaa73075c7c955378a5e1abaa9ac115204d54ce02683dcaa63193c1c0552f9f72))))) (q (q (q (ReplayFast.packedGroup 6 0x1b1a845c11b21155636aff834f0c66563430495fd069257e444f558da1820ae4243805f00ba1a34ac655ff8572542aafec00d124620b449255fbab0a0dc2afcc5610ace1e7a8f0c1c70572432403c83712b0a47842b09018abc7043c08989baab53408c17c95a7821e044c4d6554d896a1084ad484e6a9cf039caa654a39e3253823a4c7650bba3254023827f0e91526e36b86d3066550062f89312a64b3edc1a0c8410efa1f8ca138340a57b056c0b081c10aa14a8603f825f1b25433e05990cea4b7043caf1436f8d8a1b0c1b751a186a20d745c3475381a60de419e8752a31b10b42188ff6808b066c0228198989701d462540fd81fa4af28b3c58d0b96457623b8510a2b3569c3c450dba2b23ee20aec0f902b9429eaae81f51cd51be630386050c66182437c5099a8ae2cca483c575120d40f6315828f0902496a80dc49320f9404e0168259056616ea808ccab195e08ec65646fb806a03340b486fb029d3e5e35d911499c333842ce8cdc9eab075c08790109d530d2c0cc495f8cf6257c6084da7897a0fc428745ff87e217fa4afc67b179a14a44af4d63861608b46b14d658b1e14426b1d49b0f75257e33d8a6d0c321a6c40f87691ac62ffc089895e9ac74094085902716d93586a0086569abf043c7b84d5d822245326adc02b003604726acc113021e27726abc5f512cd35560e08fc69aa7342c645813518d53546a4286269a9f1b5c1a4915c9a5b47f469644ef8d163ebc2778324852701741494d4d81d63cfa6a5d2a11961352617195289a8f12ccad04d45822a30fe93d84d0911718c40409324902718cc31347ad9f2e201a3d4cf5526e51e8e3b8862f0d7d1d96210862a8e93025c06f8f788e0b037c04b43d78ad6024c1eb845c8a8b0484a7c41a581a6069223ac3490749105e3608ea887cf035486d43e58092533a107c20f0c7d0ab606e827b23410a5e20d86248527081c3dd425188ea581a114c54502b900260048c3e844f586492384aa841f120431541478c661892005c20f0465002600585e104a2002414b8d508013094400585e1001235641148d65028e358c8e580590f5a089c6ae847b1f9a03246ab82b705660fec1d68d4d1a9e08fc8538812844f051c20b400b828e358c11380091ab2051c6b182931a9a17941148d65239601643d682971aa2194c11f8d5d08f63f340648d5705660fec6a7800b10250a5e0048d59045235940a38d63239619ac6a480590f5a406c15687a91aba03246ad94a308ca0ffc24383b11ac20f9c2ce87a70f9e1274035918c852708a46b281471ac6472c02c87ad056e521412880c908f6357481e86530e9109460a38d63044f038c07294e68013051c6b182291aca582c6a8822701ca0022113c2291aca582c6a88485028e358c8e5866b1a9201643d680c905260adc15982b91a9a353c6aa823f04060a5c2f0822720261d941289602852f08a46b2960b1aa2051c6b185e70011018679e80612bd1069614d8704828f08a46b281471ab21b6c00d8066828f08a46b280111aa20a5cab88d5d294619ac6a481471a8a06940298465026e357c3d19261202a355c6a583f707ca1c143d3961f213258246a643e580e6222c6a7823b1a9a17c48d8422980223544ab895fa828f08a43358d492c2a1eb41f281a9034635846a385051ab2051c8b38d5a8f53120415695fe87cb57e4b0a87ad07ca35646a980690262019c05a8501061a006c2f943e5abfa119414b866b1a92528c1fb83ad0f5213d46b0859d07c91ea61d683f70cd6352423282972946357c2cf83e59aa6015c3358d492c2a1eb47ef8d5507ca0de43d487a70e6a1c140f1807102ca369a84cc46507ee4262b0fc46500d2498403380b31aae00641fb83ad046617841f3561d8bde3cbc2ee561b876e1b6ab0cc4a70aca12aa80dc0eb2035585e2818676ac2b005c0338c3eac2708c431356118206583e08086768bfb17f433b535d85da4d741d3560da362189ab05c4850f5a0ab48e595feac1317842f28fa71ac5406e156901a800f0a8400354a381aa528a862c3f721891eb63d68c3eac0f111425354a39a9219ac61f52678bea08ca3d6c0b100d11d2616d8d508e8b070ca51441588c60ebc20a43e988ca1f3c3d39266845355c46ae400b8e921eb41f440098ca63572003c1af00a60bf400387050dbe404c0058228800f001c0048744ac0b080c17e871184521c4478754e7a9ce3572795c68f062e19da2f3c5e71e55580e7f78d4aac0317d403083f4abff016407180c8aaff069c14c87009b4f056c6a347bba03a369a20bc6531ac5051eaff80d50762015c23180750022354414b81470f761c140d081a5034635146a38463082e14d40b1429785260a5414b829b1a9e3534abf8d64abff0fdcafed2611aad40f61068207207a0d1c147503d841a081c81e828aabf7192c6ae55f9802235427a1c0171e85539e3298d50a2cf15347e345e78036018a1f6c5e7075a11c41f65061a2ce23c20a6cf0f20c20532a41c5ed0ced4eae1a5808b033d47f669283f71a692dde9d58b318a52520a57dcb9b16862e8c7c989c4801f003c8fe4aeb94ca0d545144a9b95f62ddc1a88b30951b2bec1ab835515d52a2e27b84ed0ced29f65458a7d151a0d745554a8ba9ce2a2c1a88a9aa98b515ca625471a8ae57e41aa95df06ae51c2afcd4590a3257de57c835d1679) (ReplayFast.packedGroup 6 0xbfe17f8b28a27726d45b2932316f12ca628a812103ea569c59483330d5a44eaacbce670edd44eead38db51b9e399c3cc95309ccf1c6c0a04db583c2075c4d84b2983ea0db46e28df52aba0784aef42ff86da1454297833305fe2b945768931ab4e48f217fc12105c6569c6da8df505fe0d5c8fd8b788f5b13cc316834b068e1b143618b290f5a565c498913b16a626ac08a93412262399c5ab4931883212ec210955b25b2589c49885d12c5e58742ec559789762cdc20c842122b6556cb138593198e4c123d6cb29068e1b141a584f30c5a565cb35966506ba2e244dc967d022a15c43d69026accb13cc1a386c506960db4acb8b290c5a59ac1ae96652d02106420e82eb09760fd4b3f86890a12143c2b881291c755a061a386c30d1a5914b3fc33127423b3ab35c4bb2cd62e42acbc34b0c5a13cc3628b292cfa15c484595972275422e1a882eb2116316ab3ec4bb227215442e8916f8a1a14441de847d1eb52ca61a3834b0c5a13cc594916f097659ae8ad9597883212ec2c984212ab618944989627198e520c2ec516f962e2bcc587899b2b2e2b8a594c6c50d862ca458b8af3161e266c5718b13022a161c2e681cb1b852ca6362966515d22be459686c306aa45bc34486af0c3e2ca494b8a1aaccb1074285d0fd0b0e142a8b7c74922de0f1458d89a1273e3512acbc1152cd553d623186dea9db1744286513b97c6276c5ad8b17022a0b8c1a882f50ece1da4806879312da0df40a181dd29f62fc2733c1cb29e938be2fe83269a5b0d1c19c49379bea399c0998e2e92671a24acc850e91c30a8414f8e8889e71b0c362834b2b2e0f6c8ac834709e6464c97a8d2d03ea03dca37833300ce352a279c3470c5a565c1ea86c30d8a0d2c8ac83d307b612eca8d85150a5613740fa913b0ae213cc33b82e111c224dcaae89db29c2043c1998dc491c3238449989d9171e53849b28b1491c319ec41e88e12a5226e2470c35506ae2384a76513b8d8a44e489d834b2cd2565c1e983db097659f42898677020a5992b3ec6c5069614acacb84dd2cd21b0c8ac8691068e0ccc1a581f52cf74984a7c559789760d2c3628eab09ce59ec2799596acf71b1425d84e72cf30d2c779957cab2f3bccacb811cacef26dc0f089cc8a1712ec89c85d10a1558ce339850ea2b312ec34493632832334c29683db07a645647b4861f0a1653242874c5198a24b4a739c2151ce516262c385892c6559d60b394c285ef438417b567386aa20f2b38d57b02b559bea7d858721e6173ab36d55d1b8959ae0ee8dc2acd313d42e89138a55712b49555667ab2e34b297ad4fb0b0e4bd28b0c14322c1599602f94cf041608442ec96638db6189ab30d2bd0aad597e0828160ac9b0d7440353c98932124c5f251e18c5e4f2268fc1e123c10fae23783ea883b107468f538586924e122c4c55b0b113f4e1a48fd282fb159c0be52d188d24b4220ac42d082956de2b1964caae71b5cadb50c588ca43122ffc68d0bfd50a62b49428aaaf1a34aab4f7d80ba3df289dc55d227538e60379572837b12cc71c4163837a058aad9c0df2b65597635b9124835b0fdc0d64ebd89763af2a52c2ef294905f6361817ca97704d4a5d54658d2251921d3c2ed074d3086312862b090a30828fec0db19fd3eae0258faa9a5b0474090804d1d551e86025802f023a44641e987a0845306fc7754183838203e40c182288f4b19c43d24d219a4247f41fe83f91a4534866968d21080634aab2dc5630a621b4c2e442b5856a08da1bfc6bb06fd46362588835268e1fa48c6853aa3c3530c81d91e0a0db07742df4efb8d561aa477d4185830a41b2b2cc2cb26dd595e31a91b4908b15d442256558d0e428430296538bb20adc45b56518c663bc232ac62d0ca9505e0f09416ac9f08b41094d4f865a353a80dc62d2035593629884e2a27f44fc34b4f878ace3e1aa0dc10b2835590e33d91e32c8620a2b25d503052159263178e76ab6f159cadb56478d0e591630f86aeac871e6ca1b56418c8a0deab1fc62f0dc958f60df815eac774e9443a5639a076530ab1bc2231d3958d630f888e84db18bc1365633ab22129c2e45631822a05c23a3cc17029227e23a0c47b0955043608290f2800b08ec0ff8055006601bc3a080050dee1b743a3808705d218b40868f70ac5f1a34287562d973604544e2562b9d7a109406494bf8b2652fa78ac0811e2a09d2b14c689252619dab13c62b2c4b1894b11c2b30c7d405e0399016a74b17249d285ccac43039c0fc561fab8e0efab0cc50f01ee5102b0ac2cb0f26412ab05c04d09ba3dbc091560985ca0bdab03c325064e0ad400556038a5a3ebaaffc10f277535e63168d78abfb19fc81c55fb892a518aa68c51b29a157e63428302ab1b08247bd55638976456a7e4c6b71f9153462928aaea85b1974376876c8dff1adc3e1883119521e4c2cd837c879700d41e586ff010947b617286b70d8a50b28f0c527229145e62938ca8a11738ec42088470ed21e6c8459026a1831a0c17186b70f863dc43ba879322f2422e09994c2871b47b48a443178572071c1ba82b9038e57e4afd95ff0692067c07c94d12b1a01e4348838d2182537c18b955729c2012c2ec438d8d220ae40e395f92bf657fc1a4819f01f253442c3854d0a9656348f08079218217bca41831905da143c845956328b6325425180ed071a)) (q (ReplayFast.packedGroup 6 0xd2c4df8b3d05ca54a41a389f70a522e024fbc6c50976049c2a9857105fe20c473b835513ee186451649f785fe45e2093c34b05fe050c57c8571024e48544fb904926ee32a428a91932955412617f9215068e0d2c4fb8af9024e41244df8ca90a2a14648c989baa09327dc90a82ff0d6e19ecabc834705fe0d2c57c8127242a27dc0a185710a9a412435b87c310824b6c33d9193222a18cc28c8b392aaa32e2824c6b7167a0b947c48ca926d22e52643d2d3209253da4fbd21506962be409383b505fe27dc5b989b52276464c28a951c93ef48541a58af90b26056c077854d024e15c42e88143076a0d1c17f86bb105e40344fb8ba9197223c414f8c870a2a55749054c87921a2ea44e288350e5e1f0c3fb91931736321cb16963126e236dc2d08e11034e076ca7a49f78d7648541a58af90ae20d1c17f89f70a2a5574905951d13e527de35d82ff069648548f78215105e40340a188f1069e32e412582e515f2164c66381270ba212ec2879193211627cc8ac89e50a3217f44fb508b906a1cbc1a58f89211605cc9b7807f057a0a2a90ac34b15f2049c2b88143076a0d1c17f921513f2306c5d78b7903ba1aec90588350a2a1cbc8c99631181548561a58af9024e15c40a183b5068e0bfc90a537786aa1adc41786cf201a198ca7252158d6e4ddc8c9851529da0b9490a54ed96e22d044d981dd24154dde35b87c30dca20bc41a88411f02403439794ed16e22d044d9937716c553b68e3835526cf53bca7251c7aa9e409a887c9f916f2302c35d89aa95f312ec36285510696174428983bd08fa143417f8af90c12471c73b851506960bfc887951d1369443e30482ff221d471e1a384bb0be60d2c1708143076a0bfc28a91c7242b1adc417900d242a270ca7b89b2a42b1adc6af51c793f2306c5d78b7917b2077435d90b8a21f1aec2cc4af9a21e2be284cca7905962eba57cc4bb06961744289850d068e2be406180b102b2558c54582f1003246b47a9809923a125b64b68aed213223c24b6d1c7103625b45d751c796f22d0491289b2a2c732a49b88aee95f312ec1a58af8a2b30d541a889a4876b0d2c1da8d578d1212eca7d85870a5e53b21dac34706960bfc6ab91c70d861b148ac916316ca0d2c36186c522b20bfc35b86890976569c1da8f70a2c71b0c3629159238e546c90a8b3716862cf435b916316694c3e31a8654a42b1b0c3629159238e546c25d9215106a1f74987941316ae0f1c5a55215822a4d9c35b866716b62dcc17a81dd1a4e1dbc985817702861fec21b92150aa5546e4da89b1135a1adca0951c78d861b148e35233971a0f1c5c051638f861fdc1e384910a2e458c2d3816d2465471e8ac82e50d76546c7c491c6aa371aec95589d51376277c99c89c8a5570b9435d81131ee14a3610a902ca38f471c35f879b021e27944dd89df22c30d547d24eef83ba530a768d5a7243535760878d5d0cda3dc2766cecd1d5e192c7684d578d1212ec1a5915b2ab6164c57cccc70ced26ae08a91c68f5b075c6e144f386aa4a5a17fcaf90b260bfc1a587ad1aae2be42c3857106960bfc34884f30c5a12ec1a386c50d861e2477789ab23821abc30f94df12ce527a777c6c506960bfc57c85871aae4aac25d951b083a528a723c1131c0d26ae0fa812106722ddc4d58e471cd6059c6fe49ab935626e44ed89d905ca19ecb3991fb16a604544d54d5795f2161c27985330d8a0d2cb348af90b0e13cc25d8347024207d46ab802b00361074b3091270d5a019ca7c4d5795f2161c2b886a50d8a0bfc25d951b29c208741a38af90b0e0d2c0fa84f302421b14b3485d90bba1ab4b3d4af985fe1a4425d86c52a360d2c89c85510ba2460c02f83bd15f248fc9248eef20592be657c84bb0d8a154417f834b227217448c18347221e355c19c8320a21f12ec3628551069644e42e89183077a017ca8d92490bb23bbe10e948a9ccf443ca7b45fd8bfa0caa57cc2ff0d8a44e41a581bf0f5b331ca6f42ff8f5a1454279834b068e0bfc57c8e6706a20d544d295d9022a48f484c852f024207d4aae832f1b89399e1a3834b09e61eb41b686c52cd2399c0e58eef0a5e0ccc0908936a11730140ee89e49ddf399c1a3834b2aba399c57c8347069613cc3d682ff0d8a07841728eef211615c489c814312da1dfc7c0877705ea04cca634eef83ae2682733c347069613cc3d682ff05ca2be428a84bb0d8a0df43c987990ed21df43fd82f511e2050ca7d85530ae2168c733811513e6422c4d04e67980a422c58d4afdac72452257cc347069613cc3d682ff0a2a12ec3628e67068e0d2c27987ad05fe0b9428a8eef15fa265c57a852f022a2be40ec91610ae24a342d151618f5a1a241a386c5069659a4361923f0c3e50d2777c347069613cc3d682ff22c259942978baf28ae3bbab32c6c522c244e40a1834b09e60d1c3d682ff06da59a40fa966517362714089955d2cd754b4b18566586960d1c1ae8121065e24da8b0c34b09e604841a387ad05fe0db436296690b0e07d4197916106ba24da8b0c1f51736044cb364eef868e13cc1a5954f15fa0b94362913902863bbcabb4e679cce265c9908af49ccf19fc34c8611103e2074b16877d1e160d7440d9161100d0bfe362966905fe2d0c56f86831672269c08a82e30a2a54a48f98b410ede14bc59e81d91ccd2ca66e286ad1b9d) (q (ReplayFast.packedGroup 6 0x4341a589090b1e057c2b886c5068e049c33c81cb0b6e00e4073896d0242276c49894c306aa1e447748ebf1e16192c36849db935e26b4ad388650962132c094932c92db072c36284b3037a4094085811d1ed203ec4ed8933198a1a444b68333132a269c1ab8ece93b712ccb0b496d85ca370c9c689c292131b0c3628347069604340938679126e1724ac885cd039600e40db81b90a221f540908865121224c64de89bb2bc60732484c3df09122bf4a618dc30c8e1e5408995370f62182420689c890cb269cad38db71c0e36fc0a6c357029919e64f689b505ca1c4c4f284b3037a4094085811d05ea03ec3b888290cee19e4344869913f11f562598f3310e91c4e08981cc876b14346ad811d090603ec2f941d584961044315414b83965432093c10d0696096c297852b024e07541da814b0c8f27ac3d689e3039a26ca0a5c67b0d32207c3b495a9029624c44d6414b8cf61a64414879b103e1df43b482e506aa409c7338afd2ce6412c19f8f0d022635640a581df0af60a6c1008865202d11b6322904a876b0754093852f0a5604340eb810f1b860ed49b2835906b6191c5b188e716ba19ec34c938d20a2207c40e88270cda0ba439487e31e161c6c0bb813d019e1c4c36f92db08da14ea323c10f03ae370c91e8b6b265e476a1dac10f03ae0ed41bf837d16d61e4c3eb91da83ab049c295852f021a07543238115247a2de4a9c8c168c8f043c5b28bff086b409c0eb9558876b075c087837f16c654bc5fe437f86fa1e4c3ca8769104244f20eac52f069614ac08681d513c90d7e30b859883ab165c0ea89eb135e257c17fc1130c2107560ea8931136507560e693430f59073693d91da824f14ac297810d06960d1c093896d0a5607349908b9a839b14bc5d74127868e0d2c12d81270d6e0bfc5d08b990f5a2d04484814909623c0c7c9914d0faa1f7c0e681d51f1a403439887710a8214f4478912d2c1211ac1af843520b10bfe093867b021e184491e8b38824f26f44dd92c5138504361a583470d8a1b0c17f83b5024e53ec2c3837f021a24dc28a864712db27144e189a705ca578c9c646478a2a1b0c362837f0c8e1adc3728f81195227da49bc34b0d8a1b0cac885cd036a00e2323cb9b221e1484a8e410d824e191c28a86c30d8a0dfca7d81430696043449b810f2b4e044c73389e4926f191c28a810d05fe4d5a37fd02703ae3772086c34b076a1b0c362812706fe53ec2e88587068e0bfc25d910f0dfe1a448c1923f067204323d6c10f2b5d043609085d11c5e331c08680b100d253e237fc12106da0ccca2b85d1126e43cc7a18d008c8f049c1a594fb0ba2161c87e84bb22dd0dfe29592f52049049e1a3834b076a0bfc25d86c5024e19e4348837f0dfe25b435b89db0c8e1eb457c943113292be68f68ca88f5b1adc1b6921329661eb2323c96d068e0d2c17f83b5024e1a441bf86ff0cf21adc25d86c50c8e50c456f49db92da0d1c1a582ff076a049c348837f0dfe19e436286b70976191ca188ae892db0d1c1a582ff076a049c348837f0dfe19e44b6864716e525b61a3834b12da276c4e2496d8d8a0d1c1a584bb05fe0ed4093869106fe1bfc4b689db22b226d24edc1270d220d1c1a582ff076a19e41bf86ff0c8e2bbc17188e48c8f1aec17286471f2d25b64ed8b4312da2bfa4edc36d0f5a26d44d2896d8d7650c23d6d319066630d237fc6ff13f2306c5d78b791666077457c46ff8dfe27c45d3936516551bfea2b86b70dfe270c5a082e51abd1bfe35b931913b50dfe09386910d1a19e41da834706960bfc3d6837f12da41247cd86fea093270c4edc9b32182268a37fc6b70dfe1464a4a46ff8dfe26ea4b6c6b70d8a1f0c4178793201a276c7cd86cf0ae244e40a1896d11e2525428c8b389f371adca2b94712929276e35b87c30f264c64777945728e2458a3d6c1270d220d1c1da834b05fe19e4346837f0d6e22c43d689b11f122d7a3d6c1270d2222c41a383b506960bfc33c868d06fe1adc3d68f8913e227bc4d091cd12fd1eb60938691068e0ed41a582ff0cf21a341bf8c0318022c6c8e68a5e86ff0dfc4f98b73180a22c435d8f8886ff443c1bf86bb22750dfe1bf89c5228a2e6a1bfc37f265627921bfc1dd292a419c28c95d8824f0ed41a3834b05fe0dfc093910f03ea55743d689f3136a279435d94128f5b04840878c271f3630142908d5c824f0dfc36284bb024e154c3c483b5068e0d2c17f87ad20921454a8e89f3136a27144e986bb267210844ed5049a326042c7cd92a916e53e6e293935695f31aec1a890668f5b15c44fc8c1b175e2de40ee82e50d76482c323c515283e464a1bfc6c50976049c2a983b5068e0d2c17f864706fe2be47cd85150f5a12ec8f68fbd8a4a2d3a3d6d19302162dc43d689f09f371adc36284bb0aa615c41da834706960bfca7683550d6e1b3c3318f9b1abe27c27cdc1e124152be635b8571174e270c5a087c30fee2be428a8fbc95f31adc3728f8125c2464a1bfc6b70d8a12ec2a983b5068e0d2c17f86e51f020dfc4fbd1c716810dfe1a3834b05fe0ed42b886b713ee2be44f194a716c60dfc9e14af986960bfc1da857113ee1adc3e187f7282d0dfe0ee8f9b0c960dfa4fbc6b70dca3e046018b712a6a27c2323c9f70a4e27dc33d86b70d8a12ec09385530ae20bfc3e186471c2927de4fb867b068e) (ReplayFast.packedGroup 6 0x163c09785cd2aa256ea01cc34b03a20d2c001812105ce043c635834b024204340af810f1b7600e4031803d001205a46e240638006145436286c300c6174a173c9ad0a4226ca01cc34b0d8a038401c427d868e0ccc31486c30d8a0d2c08680030a2a0b9c812810b037a09f417a87670ee2403441486470cf2140c4e1467985ea1dc4414876f0e5e1d9c7c6902f138a2e8c7dc8149039617342b8853d0cc22142323cb43205e2d02314c2e105c60b949258ade8a072e845d7814911e20534a2b427da396182436186c5068e04340018515066634ec81281bd0966351ca8385d907a64bbc017827d28de4e94ac0862a88c7257c42842e7a04a06f4259868905ce54da199c0030a2a0d2c1a386c50d86118c2e4833308d31a24a9b84490a2255441df861f21c511262e681b703bd0cce1a3833300062e642948b7c8667000c28a84630d8a1b0c2e685c9021a0d2c1a38503024224dc0ef81b703721444aa884690c5211240a481112bca0ccc6dd46298d1254dc62483bf21c617d4ad6832e8b53052408a966a8b0318f43124463800604341a583470ae2163c0af84631726140e28f8b7e88c704842318b3913760ed60a4810f0a2a1b1436183b50396174cab88c5e88c7118c28f89b688c7118c234c51f1669118e25881490a7a1f947c095348893270c28e89b68873052499243b182920ed21d7cf370782143a0a2c0b9291605121bfc11516c50a1e4ca811515c90a164da811516c90a064d28115164108965d18b9b2c5a07320d0d081024f456409389c4828b1a447f395f2824f0d744cb400386960d1c36286c3024e05140de90251a76047441c8d5b0052008c07c800303423f3465341a1837a17242e9858f245603846534003828a40941a581bd023a03ec07b80230052356c41c8127000604341a386c50d86068411285c90b1e48ac07095cf0b92163481281bd023a03dc69d84b31e5e24cc66286910666342a112cf2d0fa9068681281bd023a1b1436185cd0342140c8d241a19a76174cad99025037a047407b84b3126633143488333237105160018127021a0d2c36286c304b604840d0858f02be0894282810f1b7e383c038805706fe174c39e8dcb08920a0414382852b66068c7088deb1bae37c4705846907620a54100803b01a60514384437f86960d1c7a68c76844b04341a581a10b1e057c0908003024e0d1c36286c3044a52841b8914703e20ae42e9873d089218a2112c34b0342163c2c681210006049c36286c3044a174c01c80e1021e31da19ec42f08710896086834b02be0484796873d00ee11241408287050a56cc06f833d0192089415b8628844b0dfc1128e3d0266387a112c07102ce03cc7108e711cf2394c7318e751cae014c1d7803705fa08ec112437f9b9636fc7038dd71bd637c46f3823b0ea50cf6090805910ce31da0d0c34b06fe000c093810d068e24dc09081a1021e36fa0d0c6c50d8617340ef81b72aa214440dc81a10b92048423181491ab2381c70d835506ba0cf43648af71bd63874348832b041a1b82231c10f1c0e36dc23180f5167605441ab832888c7386c6db86c90a72387470886231e6e107c2248deb2b920a7c2f085fb2c0a379a1bfc003024e165c086834b068e1b14361837f126e17242e681df039606840db81b90a22554408787d502422bec6df8e071b6e386c2318b6d16ca14e48ed923d1c221f7c5bc8f37083e11243b886892a6e57248f985f506562bba231c35102923c3c2d4858086ff000c093810d06960d1c36286c30b1e057c1bf85d308c6191c0eb810f174605246df8121096621d40de8fcd023a03dc63f464788c6000c0879597204d118e09386c50d860dfc2e9834b00060d1c5a181d7021e372c09084b310ea3f3465e437f8696163c00181270d8a00e4070810f06fe31da21cc4631e010dfe001810d0d861b141a3834b024e163c01c80db06fe043c8678121096621d40de811d1ed203ec21c87711052191c78390bd16f1191e9258aee88730d1c2c783710b1a47cc17c8aef042a1a441958cc5234617621dac1710e561c9c7c08f8d27110dfe2c790cf06e216dc0e5953f02be16341bf8ba30292043ca96817086ff0b940e5837f0242043c70980092a5e2ffc7b88d4508720f140fd8bea86ff072c25981bd204a04740858f6901f60ed4725814906fe42f460b43b5a04a042c259887505ca165c1a8952f164e1a441958cc52346334c60b895f23f50b9e49995990769077eac881f10b99000e093810d06960d1c33c89090ae2163c001834f06da52840f881df107a26cc173885883bf049c484858f06960d1c0868679000652840f8836d0ae2077cb3982e7204a191c42ccc49061e01a4a6642e79212163c1a5834700060dc405f80b906da1a440908d5b096606f4a3f41df86960d1c086800306da24c40e8c1bd204a0536a37811c800704341a589090b1e057c36186c5068e049c33c896d0ba6000c2598875037a40947e6810b1072047401180f701f605348138771105245240e889c30d1246920e8c3551a3105364d381d11ce238f40a68e2083a334641bc835719122654841869105520caa001c58f02be15c409089db13ee26bc4d38859135a569c43281d103be12c42658e071b7e453c28287df06b2383c3b8846905ea0b9c00182e9189527de49883552ae234624edce711b96276c1aa95e292db)))) (q (q (ReplayFast.packedGroup 6 0x9f6001834b0226246c0a5810b0d8a043c4d089df10e61a4425984e707b653c4a3f414b80060d2c0a5830504fa146408a89b084fb0c140a58115021a0d2c00189b1135e09f47df43058d8a0d1c1a5814b03a2000c085810f136226b48b9851503c24bb44da42eb8f3654c20e8c10f134d052e1a3834b0006052c0e895f5021a19fc34c881f0fae04541a58347137a212413ed20f1ae5089610a85dc83a3000c08683470696052c35d867f02161b1418291150c5a0894259827d03a1089617d8b95172626ec1758224860b1b141a38693000614548b993a085d751642ba843884fb19fc1759528849f3ca431241d1937646144dc414b85d60d440a58f4b02660c120a5c139026a3e8a01cc29d0406093a001c10d0696000c13e87092a7e0d6401c837f0afa074428a835102961b1436187c30a7a072c2e68571076a4a6229ec67f06a214f494a41d1821640942be81d10e8f044c4f241d1821640941a882eb03a204543ba8793103e40ac53246e9890210a22bec10b204a1eb21bfc35904fa00e41a882eb00061c24086834b06fe0bd43b38773201a55dc3a38dc3026e531a1bfc35904fa00e41bf800282971b14361879310820df40a592d286ff0d44175900f05ea1da43c9813706f900e61ac86c30d8a000c28a80390e1209f41bf87530cfe15f437482e310a2185c5a846e9a04a12cc69d93a50ae20d5c60f8fb68afb09f41ac86c30d8a0d2c00185150e120d1c01c837f0ea6043437481210af91d4e5bc913123e6072c3b385cd1e1650ea374c67f06ae57645b682e3096247cc428876f0c121f7492784ce8afb1c241bf834700720db41988df486ff09f4001870906b20434a9f834b0216409414283570d060dfc2be86cd105a210442387c30f36193ca1b457d86ae15f42b892990c924a9a2bec5150d8a1b0c2e6857d0396419a1bfc37f136515f628a86c50d8617340e5853d8c8256c21acc709007209f4001810d069614f41ac810b204a0a1a1acc27d00720d2c08680030e1214f457686c30d8a1454577867b2a7e20e42e681cb0faa0d6417390670c821b321acc10d00720d2c001827d0e1214f457386c30d8a14545778aed107220c42be857b0b9a072c1ac83810f261d4c3ca435995da2bbca9f835910521afc327902e86b32bbc576834b132a54fc398877102ee0be41ac881f205e09045074359918200cc1ac825b019e1ba478048318faa4b6c2e681cb10621e4c40f83810c9240ba418c6330ed21f8c17a866d106120e613e80390696043400187090a7a2bb45738aef0ae21f5496d8859103e1da48b2883890b32bbc33d91e3141d20e631985710fc620c64a4853a8fab210442187538ed2208417c9033205d14f63a98355106215c43ea8c5113462c940a4853d29ed1f560859025107204543ea8b1f02ce321a41cc9a30a422672418c3550d861b1428a953f0b9a072c6e1810b204a1f544d182e70cf64a5432090668fab045458c81492b791d4e59389a50ea610d20b8c1d702e11d4e08590250501074617587690efa0bd4abb810b029240940e8470980720d1c895453d8f061e143f4884725f214f2370c58f2be119e609b8c5c876b193c95343b18596260a173c37d207640ba0e8c11517fd018e324904a807300e413e80030a2a04341a583470d8a1b0c03181d105ce19e41da85710762279429089f88763075c1d885210b52305a1d8c3b117fd19e61a586298226043c4f242e7869609f401c806303a20b9c3d686290ae20d547db88470f36412c953864f106118a61a580030a2a0d1c36286c307690b9e01c827d06960d1c00180630a2a1b1436182e70ae20ed62e681df025e06e4aa895e485cf0d5481387670ed23c2c3c986d12096191475041f786aa05247dc87271e1640349b34063800614541a586c500c606f4812862900460472031c10d06961b0c362834700061454173858f02be15c401c827d00c604840fb851f13a63d540eb82cb0b5229b20fbcbff076a2792031c34b0242043436186c5068e000c28a82e70b1e057c2b88c49007209f41d7806303ed0ebe30f953683ef07dc52e83b512f507de1aa82cb252e3d544f0406386aa145436286c30226370c0e581370ba655c4636830f18b900e6001851506961b1401c91cb0c52018c4d6851f1351018e362834b0006145401c91cb0c52018c5b2851f16a1018e1a586c300721b140018515021e0d1c173858d03ee018c1d744698c3e18fa1d7c6c30d8a1454173858d2a6e187cb1342e788d21722031c10d0c4609e435b834b00721b140018515239618a40908c490d22163c1d786790cea0b842878f7100be0b9c0314679807231241d783470b1e451ca9b86910656187c8d843af8d22140a0fbc6c30072312434880030a2a04341a583470d8a18ac33c86e10b1a0ebc0fb850389fe524a0fbc6c30d8a0d1c1a580030a2a00e462486e10b1a163c8e5862902421a4413e850f0cea189c28181f1015e0d1c1a590cf221607da281c5150d8a1b0c2e995710a0507de348834b068e1b140fb90cf29ce117c1b8863f0516358c19546e1889214421d7c691075e554c18692548cf354dc323c3bd2cc518a6a9b8691096606f481292b12b3214344998d5b0b1a522c2f9450383ae3182199c1bd02990b9e3129237093e0eba031ceb91bde190c6f9403d850a0be201ccd2d0006145436286c30072) (q (ReplayFast.packedGroup 6 0x7441a385a916ce299c4f38bf92a6a1da43c981d7257d16a636289330b522dbc4d88b5f022a07d409081d7145a2d2c37fc9a50a3e372a2d4c4cf13be044c0e6851f1399133e0a4810f0dfd0746175814b000604341a583470d8a074459e8b9d137e2e9c0a48933172a54d408a84b10ece1dbc7c6872f0fba408489684cf082201fc1e2845d246507460e8810d068e0d2c13ecb3b126226f20e8c6c5068e0d2c0a582eb03a216a413e8b4102922e645d586b9170a183424c89a7197246d44edc24b1025269e3168b8f11af0f5431085d684fb1b141a3834b02960bac0e885a9000604344998b390292235c08781d903ea048413e8db891af1b141a3834b02960bac0e885a912662ce40a48b9715ea1a144d388f10efe1ddc46b8a36934f0bac0e883470d8a0d2c4999459173516a64e189331375074628d81d08b3705242d495350b36508c3b341d1868e0d2c38981d123b61f7c38e91dd0fbe1dc4089902710ca269a4b6d0e123b524ce259852d283224cc4b68d5b29910d0e125834293730d447d09592934b1854594496d8d1212cc296896c932f05840af80ff020e00ac06283f50a2515ce1db949e86ff14b46a343058382057a175c00302960d2c08682eb06fe0d1c1828b41174205242b9954f1732265c8cd87e50fb24e848ed4997a7262eba4a2c77f0f061f6439787e923b658c42cd919a8ae70d1c0a582eb060a2d041bf810d174205240018ba70d1a2ebc2b9862d171e59e496f49379f1e45522b9c34716821aec65c882f0496204ca0a43058006052c175837f060a15cc5b8893715da4d045bc4937821a0bac0a5857316d60dfc0018b7103ba24dc1828b79128a1dbc3fd8fbd232925162598e5905e915ce182800302960d2c08682eb06fe0d1c2b981dd128a370c60b4945928a0dfa3ead52d2ba115ce3ea8c0e886312c48ed919b2042133c28b8573086200ec1e64937860a000c0a5810d05d60dfc49b8b7116d62d8c0ee89970f260e041658a2e932f1f5c8ed89498a2e2d3a49bd0270ece1dbc3b4900d0e5e1e4c49b8149181e3bbc60b4937a9ee349c60d45bfab7a302a175c68d0d8624dc175837f0b7e000c1a386c31292043c4ca861f19a607345ca4995a04e1dbc39781d91f7125262df837f05d62516001834b068e0c143ead02702921d9c3b7900d0e5e53dcaae8fb8860b043c1bf42eb86fe16fc001834b068e1b0c4a28949021e0c1430f86b919a604845af81f51da2476c0eb87df05d6373a182c6b903ba187c669812103ea373c1828b471e063b4417587de860b0c1424c87d492db5664286494983a2187c81690f919a608541e28d431671251634686c3126f1454b2245bf86fe000c08683470b7e2cec5ce893196fe24260ec810f204e4fe443945bf86fe000c086834b068e07d40eb85be90e714940a048519456370c536437f821a0d2c1bf814b13d60d1c4de800313ce07840fa85bf8d86187c8168cd3024240546ac8c6086ff1a340a5800306961b0c1bf89f10c3e40b487c8cd30d5e08541e289df0a2a4fc21bfc6c3068e0d2c001814b0d8a0dfc42889d10696078429285bf130521461a586c3068e000c0a586c506fe214443989c90c9b14944bd864d139121ce34686c52cf25062428c51b10a21fdc3eb884910b30f1487c48518a36505c2ba8713136919360f085bf859612642df437f934e270c4df82e506fe265c9f689bb065e3f0a1bfd1df137650649b1804d02990cf633f8850829719341bf82e50296043481387671f1a403419e885910e62144330895f1183052488b81d50a8121ce30b864c90b3409c3b8882910b10cf60a5837f0c9a000c1a58873067a4a144f9487382960dfc81387711052193442cc523271519361bf814b021a0d2c42c864d10e6409c3b487931f4a0d544e94873a04e1da43c9876f0e5e3bbcae88bcc90bf125432e464d821a0d1c1a5885906fe052c4db864d16fd216600183471702000c1bf810d10b2217c0a48bc690bf000c1a589cc90b3052c1bf90270ece4034a7b800317a50dfe42c84b300060dfc0868b670d720d2c0a586931696185c88f862d16ae0f548b892df0bae3dac9cb485980060dfc0a58b5f295648f21bfc8590296000c42f94ab069648f44d681dd06fd217e42c814b068e4c5459c485982960d1c42c852710be329456f486583b2050242fc691068e0d2c0018859134e052c34981f503b259e419c8dc490b304341a580030296216429389af1b6a217c8fd867b1369217e3318699104e1fec8ca89b490b3052c0ee852706ff0dfc1c090510f2620e6331929086ff4d5c32781dd26ae1a6c41387fb06fd20c6a598b508fab193c836464d83b2149c35d8fb921b61cac39888210ffe1a6c32685a68e133f34ab5427d82c2041c015827c8bfb198c8f1427d8d22597c0af80ff018a0704a2781bf0bfa0fd20a5c14b02160d2c1a386c504fa1c2425984e729e20f6c3ea92ef0ea6043c4cb47d5821e217a3a9d48b24951c261a3827d0696578a309c24b0c5515f633e86130d2d14f60ee92be85cf0d5417344399d0e3adc11d8e96876b18842ec433d8c3a25fa068c0d106790d664a2837c84fb042c34980030d8a09f428a917316ed09f61ac827c86ff19442d3435983c2042c349800306b21b1425984e706960d1c00181f5067249846584359868e0d2c0fa8533067239aa182c4991941) (ReplayFast.packedGroup 6 0x1a942b8891b003e02f406080bf00ba016c7c5802124de017c0068dbb290e2474623838b0642249431f88c91b6e58da02fc0510d4a15c4aa040218bb2007e028805f003e314c11e401f80a23e2c006891d0026007c05e805100be087cab780af0daa20dc2b280990ac64a2c4338009018200842ad8429001a0cb4293821500ba22244648861122a2444171822305ee10cc6f1405f85fe149c10a805100be016c6248c530d121a942b88513095e003448a88c902264d3441ed0e1259d0bfe0288c4900a20bfc352452780a214549528051003a004c00f821f2ade04740288f8b001a02f428a8faf24ee4aca1f5c6752c650bfe2b88dea80a30144a4341d38dae0d247fd40519246074c48d80511a66148417f80bd003a004c19a8123264249cc0f7886083a7014417f805b00b2007400985970a660cd40918d5280a3003417f88c9107a246c792881f0ed201449b988ae80a3003417f88c9107a246c293867f109a030405784ab00a224441ea8c8111b9014630c8f25104e1fec41286ed0a4e003402f805900a2256c32a862d092a57342b884730f7a074c43781a504461e9c1f58d2a91bb3524430483d8ac602f436b82ff066a20dc6dd90e51bb90bfe17f800d00be016c25986910a1e460c28a857111ba0d3c41e892491bb003434888dd00b60bfc02f84b30a1e460c02e83210ae2145400689251b120e3410a8fa70bb10bfe0068d330a422374492867b05fd311e02c8cb11a1a1674684491799ba333411d8cf8919f3c2cb2645858446183c2c248378026007c41b821e90df017402c8ce0906f3d8405e44ad8ace0d24886437380ba4acc6f3423d817a0cb4006805f00b6246c35284ad0ae2144c69988c909764fb448b40bd86e608f482180bc89ab15748c742d7990a08ec64141f9a022322409b95890476321205ec00d017a02bc02c82d703f24a3c65e891b119e326216bd28105ae02f4057883703e2159c1a584d4906f521c02c92ef00b60b2c6448cae85af521c97780bf015e016c02c82d7115e0b0c6448caf017a02bc0f888af017e0b5c02c8013003e20dc6dc886f04b2311a6dcc37321d20ce211ec01f002636e4a43805d00b202bc05f82d7043e08f26dcc05d00b2521c05f80af05ba0dcc977805b05960ce470792831b725442707c0bd015e07e4ab781f09c0f14d42144df58b0e48fa19ec2e3067937ce1a58095052137ae02f805d00b61e948c14ddd80b601642958d4a9b9f1374a2d4373a8d20dca6dbc05f00ba18cc31a930112390dce98f80bf017a0dcc97792f306ae36da6dfc6870d6536ee02e8059297936e6629928a9b6f01646804d8980be017496e92ad0c1259426bac1eb28d9358e02693ca9a5b19cc33a860527de16ba693c6250c560accac14cc5893212545a24ca787aa175a652d30b05ea199c33690d4994318b49084c8798be08d263fd1a509ae3eaa62fc2070bb131462b6845e98971b5c2e64c41905240ba23ec47d252530d612e8d8896d3000c14842f79f66045417b4b438d7618b48f74b3380de01d46ba45498a9211fc1e04b2b8972139a594d4ff2a292bf633b8afb898613040174af99dce192c75b4a0b94160b1c51f4adfa1ba031c3ea49f78ab61b4c25d86890b0e112428649cb8ba606ec2e449bf8da64cc24d3c5812c4d1cfe39f95e70bb9115622a8cfe934b1adc35d8b78934709543134389871252824a4c1151fe50186b0085f5005a01840598232926701ec620493181d6434423d822720fd068605880c50955049e0d08127136924267bc93bf22b521ee0ac8593227121de25d850c90a3065493481628fab03ac255471da9a22b1a326d2d120f23d622d4d035049110d680f8e9e886319cc300435988b60f8c22b42eb842a408a0e8c62d105d052e0a18358821b0954109400386961b14001814b03a216a408689f113660bac4f1843103c2042c6e189f8886307848b9851513a212cc273887710f626cc96f94f107b627643a993e713461ffc1a8879b1f490bae2d4814b069613143d6814b069616a408689b303a2409c3b487930762412c4fc410d8006052c08685a903a20bac5b8810f086a303a175c14b021a16a40e881dd05d610c432685bfa58629aa218c1d1086205240a585a905d647743eb87f7129216fa218c2eb022a13140e881dd02960d2c08685a92c621cac39387311f021f647c6864d0d72471435f913b08625822326d53516d516fe0ee919516f10bae0e881dd0006052c1a585a905d60d1c2df864d03ea0ce40878dc50e3a0bd43b7871b10e62d3a38ec4b305c20b8c57686912c0e5594658464d8b5207440a5810d0c9a29ac37fc2cb1ea919363ea81d08b7f07440ee814b021a16a45fe8b63029216fa2d4c1d105d6000c1a583470d8a24cc2d486ff0c9a077408787d503ea048442891dd0a361f7c38e886490a32d845148b470a4a26946e547d5821e1f52326c6ff0b520d2c36282eb12660744428864d03a20d2c36282eb126616a437f88510a2e07848ee8113265d21464e491df05ca26a237fc1d10b520434001834b0d8a0bac499834710a227a44be89cb13ba07d409081e102261bfa428c5a90d8a0d2c1758933021a21445ae8909177921462d481d1021a000c1a582eb068e04540ee86c5126607d4090893110a2242437f8b68926304540ee8b491b862f322d4c10d00060d2c36282eb1266))) (q (ReplayFast.packedGroup 6 0x3b2e2498eca9ebf3d7c8d450b18932076408890ab8b4e50140a04ecb878e04442078ecb09a132f68588cbca1170f6c08d84d4a1072ec47078bbc8dcf272c85a43b380ae0ecc3735081a9ee59d4813507f9cee2c8428e8b0c84e708541395079842e286283bcb010a462c4a82cc35d1d3d371e03d80771b8d414610a9170965745c41ea95c1043a2caa827cfe322020a42824c6212a0d410e3228e76a07b092c59f503b821e050281ad373146d40ae4a1901f9be6007c11e501d80d23f8c92293fea01f320448e94769ca702047294fada9f614ca7d5c499157d394e2498442909b030c42646738ce6394a6bac3471ae927de29789f681ab03547d64f6981aa3eaa775ceeb1ed13e1e36b8f86883b157c20e4b3380e22cca25bc4b728513fee81e862689df0cb42774feb890a58727f3c6d328693efe30f9654993312ec64c4d498cfe35227dec2bd25413ee62af954c9f6f034cabf43e783520f9a7d6c465218d3eae0d4959c849b0a7c1264fa78d7647ba6b5cd6b1c713c162498f049f4b0fc450f40138c66004a26bc677203a135ca994f8f80560fc47c74fa3858e412a7d0c1ef0ace543c07c95849f37055ca7d42df85060b7a7cbca03058e28da54dc1d90b4d2a365468a9a96b72e441a88b5a9f2700ac7c7c4bd28813e2e596851916413de61a481e50e8a0e9275ecebd05113dd608a91d69ed3163c6db4f55a93a34227a6c67b0d991a963528f4b8cca13227a1d0650d993cce2ad96609e5b19fc17181130a4247ea792c3d312293c6e1e885d6855346c41544325a34a047a081c10306493b4e25f8ed29caf0f4c72b48758c12329a193cafb0aa10076193801d239612cc29581bd0e7221d41e98c469e2b083c313401d8c3200726a9c1130a424bfa00ec01d0e7116ce88c945b0bb5007619386930b660ce436b8f15240a18242eb804f003a4ecc10f8f25068e39c200ed2050c12175c02786930b660ce478a868f064e472c2b283d112223c9400e8afc8b6718242eb9205202a3c5434783270c123c6c1dd83b9076e4b5480e860506363c94a7c8d530ab616cc2a84f258c2e291452387138e26289200ec68f18be00743028a8b0bee13f44254f1ba396013c4888609188e3c6c1168b289e3738843d24f158a4214a45224327864e1ce2154c23305520a2239cc6170e7138f6a5c8a0c864f0c9c30485d9043a472c71e8e758966544c6234e3d864e18242ec821d0bae541c34991cb1e1a38f2193d1cb240a3f4419384b31e0e013c6234327a40a1a3c30483270c0a08b49f44327a40a1a4c884868f239618242eb949929a6449c2258293249239d4280832706560e0e1c190aa9e1f0f4cae782ed1caf0f6c72b4f0d87a23772783c6090bad3c0e769811c9dd712cc29586e09d7f045475f4d51a3623542774c233290a48da773c6bb16c93b4e34895189da3075c4e04ebf930e18c44e341bf837e425275ed31d05193ae61ed87529d4315d45e445dfa02a49842ef4e79a9a6176273ac68f23961824924946f05263884a1e4e3d8d1e0f748ba85332aae17fc1f88e3d0a1139c62ad86c68137005c04d400b8e46002a022c04501365612735c4bb297d399e0f283a29cb312d433b4e578972311a142c6bb0509394e33a831b0a25392e001828e99cb26a40ee8b4a86470c8419184f919c938f62fd962f025e0c6ca6f90189c5f19ec2ba8f749c4314049d34e1f8b0e4cca70dc6311e293846094813c929f408c4a7904a9c1f18b4ad24deb845a4e9a6f3c6b71f95378e1b480c89bbb24445944dd3857a552a6ddc495176d193e327864126f50d061ae95270aea05241a04db98962480c8134d3b8a5634ea6dbc56309664094295963a90ef161c43b4d9d8aca174a379c6f30ecd366e04a856d033536261ae8f0b201a201c2b8957702861c2a699c6d703de11d2670c63b0c7a0322418c83115e220c48d08b34906320c41a894b316190efe1df85f28fc31f842a041f1816a03140f84cd199a210bc2168d9a99a33b4c21b8d9c80b301640ce4caf9f8e561263fc2bd1be508f61a5823c8aff15fc144409d81ba0272006c00d18fd2cae0068b2a926700344994afd801a2bf257dc00d15f52ca60068b288ea700343a94c9b801a3eaa0a2c00d028930860068c2099330034b154229801a08a23d0c00d0f4103f600680fc992f0034a514c83801a3faa1f2c00d07c91eee00687ba98a70034af94c47801a52d24adc00d19a12496006953c9247003475e491d801a533a48dc00d29c12456006946a893f003424f4911801a522a46ec00d193523260069076915f003477541e7801a079a444c00d2191032600680c8805f003401744b9801a12e2437c1d70701219e0eb810f2599218687b8554909b0034062957b248120de1bd824b057a489a390d5d50b311a968de86612229149e1258f5c86e70d242b6889e85ff1db410b875f04d90bde1a78e36847b02541474123868e0ea2060c3db24a2139a05fd4db209d02f60068afb0e4200ba057c2c713fd017e8fc93e523c101765d88115138d016e7d685a680b354140cf40518ab6157c5da40218d723c6a00fc0e71ba500761169438802749b430b913519410036028800d00263e2c48e40138026014400f8c490bc20082009c013017a014400e8c530246007c297805b00b20dcc95990ed192d008600680bd00a20cb493b401f80a2) (q (ReplayFast.packedGroup 6 0x262696e862d0c5e3ecc4c44d498c5a18bc4c48d4915012186316862f25222ab226cd2c713c909ae34985dd04d613641ea83310006413c430836d242a3402430c69304d60cc42ee8003209e48141b6869b1a02177440f87d709b20f541e292131f66049a285c42125b2157cb138487018a218226cc5d90bba472c3498d8109b20cc41b693b31ede4854178862122ba010c68044d984d6000c6c085150bba17648e586931de60f4c90e8255005e0f4c26c855d0a15373612a89a30c5618ec2144d818bba17643498d81097637349d98f6f05e24e5a6e6c26b0006360434985dd0bb2472c77983d32b36487412a802f1b9a1b62145cfe322020a2a6c0c693066217741358ebf1ede05840018fdb05e254ec7fd824b078a17648e592050c421a6c8ae868d103e012433b87d7052212bc00f84c9001e360275fc5dd04d6000c7ed86930bb2472c77983d3005e13666e684b30c421b6497c95cf0d8e040426c962e9b9b40946e691a49c7b1b14148426b8bb2488c915826b12b3108496c85ed0976349a135d2230bb2324491582d90d260cc42ee83c52396481413593b31ede256428a8e3d28fa010c1ee8afb123a4a941db8633255e43f42b88ef1275138f695d8ebf0cbe38f24acc5dd0bb2488c1358f6f2766324491582d90d260cc41e291cb240a2564a3e806b008602cc57d910d254a17b4ac149598d36207c3eb92bb21c109ae2ec8c9105b21a4c19885dd264209aa285d59b0a161b62135d22b0aba17741e99205257609ac98b85150a1509ae3499205257644c4198826b094644ec61b859884d7177413583db07a62562135c693066209aa915c5d919221a4c19882d9240a17741e2930322e24c8498c922b265e1474501932b142d4cbe4ff932dac92293a98cc69b103e20843eb929526323ecc3178a02a65718bcafe5325a60239da981c5d90bba3244349833105b248141e2930326434984a3e53038d264aec8988e7705b2296c50689852606124c91a531fab4a29b298cc97d109225ea75fc6930d2e207c3b487d71d7e39dc89893158a3a299271ece771c793afe98a851d1d7e4c1a98bc693226239dc2918a72a1c31a948705315940618c4528522ba4564c2e28e95d4a6071ae461993dd14094c0696e862f0c5a1474556435988f60d62782c4c925ba38547824f4b9e961f0a911c5d918731a4c3104805900a15fe32a81478822051a135c36d0bba488c9028c391d0e36847678a7d04d61662115d1b1045615fa97dc25503254be62f78f370c494bd6045809119c24a92979c5710a86051c7785215a42a20c2977c8290f36207c3be8a2114624c5c5204f0597362b345f18f0517894bb68d88f14a5c346c46a8822b1e291d5e3ab8626a5b714a42908bc4a4f71b5c73851d18a3a212271eca211c7a57f27ffc6270c4a096406392589feb18bc3168a909fb709547fd4a0ba5b6282a67bcff524f502e603d8077015a02e48e840399fb63ffc01c4cdb99b608ec67b52db85964b6a137c2c504dd4b1631792c485bf011c16f52dd8c5e18b455d52db858a2aa2969c2351922317a88ec695223a207c35d86650fae132451452cd8d721aec54a52c5858a44fa961c62f0c5a2b0295dc62f0c5a280295cc62f27ad43468688cf8a5674f3c32d4f49893e3d22958c3d90bb903f601780fd01ee14326c0c99d135a36044dd52a58c4e01eca60802ea51f121cb1343cd89320f321a8c3512bbe57da02dc1e100b54846908928f03c227c2950c84915794a5637286a524554a462918abea51f48444e1528b8426443220cc4190842589a944c3d1005d4a0e31992d8996732cc09b8c8ca503079c882509b92ce426c3125071a0e216d48824b37818a453a579caf306ba0d5c59b4af395c60d54579527b8d8a117c22e81a101ca320a93bd30308b949ce1f796269c673b9473681371c6549be2c380bca4d3031c97d525f897a42f2809d01323410d465b98ba906a22cb2920c0b3016a18fa91fd0151ea9400e35b9002a46718bc566522b8d6e1ae45ff521dab8a0a2290ad4c50a3a484eaec9135a8b20d541ab8ae4856718ac15986249dfb3bf489a521183b2075c5d351fb8da61aca8f7c02b0aba109cb3051ed8be2189a8e6c6b90d762daa20ec41d0abe4e5401751c7980e146c60c5103884a440a8dcd3990d2d1c9684d8724a34716342e551a1883e18aa8cdd1cb22b9463e83987d4991f323c5805185a9920fd48a2d1450a19442e8858cde88f3174c2e680eb08f2129a8bcc1c10a2145962e985cb0b1e2022694c0812961101e3998f68880b34a420284070812348a88ad1151a2545368a6889ca2c72a2c302514d906604cc8a6515da9d25094017515992ce497c312514fa4b2589a8a6d28918e9318e631823b18c934a62028d29080634e27a0cf4122ba129a8a2c0c51fc144f60dd9018a27712642498a549a4b14a42928a70880b349469a84051a7d44d65dc849517a144c65268e77149d445668a83f71a2d324611894010c4d323e24a8b06913b323c44e8c909b7f1b546df510f8ac6491a42ac8551a15336666d83f919b144362ee891d0c55442e66e840319b143d6073952085670acc12c50f399be4ae466750eda5763372870ce1514c9436e23b87d4a1ab337466c83f719b5434667a83f719ed432607590f49eab3d5468750c79a120ff468250c187aa128a85ac61f2439) (ReplayFast.packedGroup 6 0x1fc021801f069617747fd824b078a220c59f867f2a7e479c3168beb1092110a441c81f0fae220c3908b5510922d4a441cb6710922d7a440c34b032a09ec1d2401f8ace007a402ce6b1009217e2ee807f0086176464892050cfe0d2c93f8697072a207c3b485610d261b647e9806b073a217c9ac8ea890bf45ac0aa88059fa615841a59103193224941298288873b0e741cd947c872b01fc2b08693003f491c00f40438d2617642ee8c91072a0cc416c947d1ede4ecc021806b29ae44321cac69300fe1d842ee83c50cfe48141ca88051c2a4b3438e851921c2479a1cac349078a19fc2b08697103e1da43be87d726e60e541e28abb157e2a445618fd70216206c0a193b4872b19fc34b881f0ed24dcc39090e10729201633f86951d06207c3eb88050e424a8455d4805a92e2b1a3b0c4ad0ec10e5673b8ad8855b17642ee83db07a632448e5839505b2536c16e834b25f607b4045922d005d007e19885d9192217743b0834b209e18847b793b305e251f40c994db003e0ab416e910509ae494c2f686248ec3176464885dd05b20e52390c8250dda207c3db88048d4b045492192390d2911be3328598850318bc3168a8084d704549018940839f2f6c5a992eb13a901fe0e7826b00fe1a4c9cf92050d36207c3eb85dd078a1c8431685990d4a1aec572426b8bba01fc0e783c504d64814237834724f654fc140862d161e2c0428e8721961e266c6a28ae288df0a14980907e850b1a6c40f87d7131236020e7c6930bb218842ee807f1ede4ecc0e782f1166219fc90286970bba209c3fd881f0fae1df43b483c508de19fc34b881f0ed247cc81c8e77050911be31691f308de4f64264446f97ba2f8c5a989d51762206c24c81670b4d0ece23783b2839f48142ee807f078a09ac0e7834724f63fec125953f0cfe1a5c40f872120721df43b4862d0886250428e89c68e4354fc33f8697103e40e43eb877d0ed218b422189411092275a221cbe3167e2d4a0e7d2050cfe1a4c2ec807f0bba4ecc64884432602073c1ca90391cee4c54aea4443a40a19fc34b881f0fae01fc2ee83c5131219fc34b8d81103d0e5619a9320839f0af489f863329b2189a04ec62d10bd0206071829080ff02041ca826b240a01fc04e9077068e18b42218523092a57540e744438c5a39dc59641cf9032465c3e38442813b01fc040826b072a481433f8697103e1df404e83470bba0f6c90e824b0e42148c441409d8102027431692050cfe1a5c40f87b704d60d1c0e784932baa479a03fc5dd078a0e54902869b104a1ecc03f876116261ef4580476180fe02041358761240a1a6c40f877d068e17741ed921d04962204441cb45167e2eea440d2050d3620943d985dd078a1ef624c840e8ec301fc902869b103e1df4040826b068e17741ed921d072a1c861258b57167e2fc203fd2050d36207c3db808104d60d1c1ca87bd0ec218b4390869b104a1bb440f87b7092201fc15e865c8ec32c1c24987608f7b18b43de95d526e11ef62ee92050d3620943d983c50926103a3b0c62d0f7a110e15e807e839f374c03fc29100fe110a04ec081013a096c1ca826b06ee48144ab852322761a6c4728825104e2854441897111021bb43fd862d27ce4d7c32a865d039e076c239876092af5754521862d21912396902867f0d2e2094376809d12ae0af4472898f1a62290a4c7d2050cfe1a5c41286ed10bd239633f82e30c5a23924abd2050cfe1a5c171839501020274135834705220a2403f824b12ae263c472c8e512f1263e902867f0d2e207c3db87212276110e2ee83c50885255e41387fb103e1df43b482e323e618b452189790932169c5138167068902761ca92051436295433f8697103e28b43168dbc81030e544c78c31057a481404085232baa02745808c8f28c5027629195d510c257f2040c395094634944c78c31013a48144ab8a87162626845838217092602046c549578a2a19fc34b881f0ed24dcc8708956931f0e549028fb1131e2a1c54084a30c5a4794948498fa40a0e546a48fb11a4a128c4c792a49a93481433f8695103e1da48f9810b18621a4c6a490730bba1764a6d91930c42496431586250bda12ccac14fb19a4a18bc8984e838cfe3ec49b94c319a4a0e54902921524564a9461889569c2b401c9b9495792ae148caea95fd14fd255e543867f12ae57f408586b923262b3a618c39509464814162821718623a0c70a85232bfa323a70acc311c2a57f45834e159862124c70a52a5894644c4948d2910e42126461d8598a5232a1c5598abf26e2124c61d522b872a218469285d90bba0f6c648921500ce43ca90ac3950946349490285151a9244c44c7c98f23cb145439084990a2a1a4c2cc8335186d263e28a83952a3a263a898c2172245352628a8d48a1c318b43178abea1931664afe8a1b0a46284a692d205072a4aec349833521923494aea95fd1425432695d84a30b321c8489d8c369ec31a34abe43958ac609ac36b8f6121c214542b1826b0dae44c486483950ba544c63498335223e438490285d919221a4ca3e92bb0a5244c288fd2610bb943862b1826b0dae443c87090f521924792870d20504d6443c34985d91a9217749308c91066a51f473b85991d7f1aec5184e538c5a2b8a140ce770502447a70ad5fd162536063eb87b70f86385433295d509922b344f28e5317c5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12d4623454789024ab2237d20508de5114b2492da88df007c2ee83c5240a151c34d881f104a1f5c376846f1e09151e1e292dd25761a6c40f87690efa1f5c264866d27023fd42d68547064f18b456142a9923a0c9a115c22b055116b6317862d153d16668e5807f0bb915ce3eb8f4a8a8f517c1aa824b0ead093e0f8858d0b9611ec1274521822a26da0e7c5dd078a3fec94a92c70496073a142c6910ab60a14b348e1e89b307c48d144d3818e1de2221ccdb19950f96116832a8777026c156404583de159c1a48044872b469439f438b85da593a1c2d15d005e19d41f88512863b124c5fa4311a04a06f4259852b1ab63c0a156c1ef0ace3e8465742858ab637d200fc0132396177400f807f87a63ae200fc69300fe2ddc00f428192223f6c59441618d2601262998d0a803f007c03f86930a6617749308d0a803f17747b7807f0bb2004c349853328b6007c1a386210d1e01240b08c7d0522024414241618d1e0d1c2ee8f6f0bb21b042b08ffb25f205841c2839704f6220442891791f8d05861a385dd052202440c782808093004c2ec8693003e188434783470bba01fc299816118fa0a44024828587ba439c0f4c3bb0ae5058600f85dd00fe004c2ec86930c421a3c7b7945b0a660f1490286c10ade1a6c0b0839705aa33fc0f49249061a472c286962f0a86164c61041e9903e1f5c2b784af0a8e132439e89df0e4227520b0c3470559007e2ee8f6f0026516c9d992230d1e007c0b083490d8e0e6c0cf91af009202cc1ee910d0776560a0b0c5dd078a4814142401f8026488c2ec85dd00fe1a4c0b08561003d058634785dd0a6615bca6f84bb061a349cae9850c80ff177400981c902c2145425686d70bba472c2ec8013240a07a403f834707ca49ec88082d51ff630e497c92db062216d481790c71042148484143118d1e1b5c1d1838b06d222bc303831d22cd07a6009869302c214542ee91cb0bb24814310868f03d20d1c923839524f60e5c16a92f90716189430395d3062242421c5c931289a33820f4d32525b505862ee8161002607261ed91cb07a61d4a0b0c01300fe1a4c0e485dd0dae12b41f282d5068e49ec7fd84d32396491c2ec953b0c423dbc827868f25f205840f4836907163384303831d0a8907a636b83a303d216f42d68ce11bfa46cc771874687cb0d1c14891fd0751072600984ad00fe0d1c2ee927b1ff6092c2ec86930c42413c347839509a60e141cb82d50bba3dbc0b085d90d26188497c953f078a472c00992050d36166440f877d0fae07241859249095e13240e7c62d039d072634781210c0e327467084d90df215c40e44395868e12b436b82ad852247f40248281874a0c24873407f895a1b5c2ee85d90d2601fc362801f0bba3dbca7d96712cdd01fe93d86930bb2177400fc62127663ffc31d863d24b2225a009c07f003e481400985dd055a0a0487583c523961a4c36c8443072a207c3b086bb0f8618b45898b010932148c717880516210e565748ae1072a3c22140c28107ca1aec81b84428ec32cb43908b16888740bc34d8b2d0a462c321f2cae915de4dd4570439595c61c8457442ad80fe007c0098693055a1efc9028a21250a283a00fd205002617741e2801f088654fc1ca902f0cf6207c3eb83e5161e2c4458985191091110e00f807f0d2615843b084430db23c82221c013003e17741e2920508851d8603f8013003e17741e291cb240a2014221c2811cee0e567c58b2d162e1c8434d401f8bba004c03f92050d2612b41ca844306963fec00f824b0ec10e5603f84ad0886064c1258013240a0e543b0ca11141e4a745104395872a110e902807f00261a4c3b082811cee28821f2c62d2071004e902867f0d2e17741e283e50026207c3be8443073a29cc3908a5a888728b43908a2687cb110c03f834b0ace004c33f92050d26491c34b83e5110523967798f2491072074785836d0bba0cc497794891e8618cc3129259016a01ac68043e5a40a110c03f8567248e064c12992fb0bba472c009867f0d2e2074785834b0ace4bbca448f43254e18cc2b8862528ce02f421283e5009a4a02221d2050886004c33f869710424aec73b931e90c30b1cacf444380fe110c28a817d240a004c33f807f095a1a4c34b881f0bba1da48f9810b08864aec198907110c207b40358c232bf9218628a85870b95110e221807f0696481433f869500261774256836d0d260cc4977904f29123402221d2050cfe1a5440f876923e6042c81292050cfe17741e28013257644721ced1f10087276c59f4013808619fc03f92050d2617642ee8c91078a188415691e3103e20843b4937308864be41ce801310c2220c29187211559220ead28ace8027004c3908abd15862ab442fc4991c5d004e3468ab3157e004c30344438d2601fc02185d90bba18841ed83d3239615ac25a84430a2a138c48a8119260a084434686272c365102221c69300fe010c15691cb088643ac40286d8888719fc8f1881f0ed24dcc41287b3103a010c2ee869300fe0ab41e2920508861c843de8aac88872b646c48a96873b176434985dd0c420f6c1e991cb0ad60d2c875904f1b9a1b64017839d24d6573a156c4ad0559010e42f804300fe0d2c34985dd1ff6092c00f88830cfe478c40f877d2a7e52ac59f91e70c5a110c28c8bf09107481433f8695103e1f5c3be885f0d26) (ReplayFast.packedGroup 6 0x4a8f8c5672a0547be3439386a3db18bc9ed51e78d7e4d2481c5097842a4de484b4f959f2a409a87ed171194e0854304858a8cf3159c87e858702fa19e42e44c4b8a5e312a699cd3303de11e2822c687208947960fa8dc4a3ab1a0c1819311100d471628d8f24a30b12cc296868926fa50cc1e99047a30a58624cac10f1329090e30782c50446090c9b94ccd83ae411a2d6c62f258a16b49ed4ccb8c3256e2338cccf199a0ff466543e58cea19c41f251bfa57e02bc1c051bb83120d328d9c79b0ee21e1484051afa0462d428d3c7690fc60bcc811866d16962d249148b508b5716aca8051a397b22e141aa8b4e9a3b087410d802e99e70cbc345833898571adc3148c2a99af3474679823f19ad17e606d931c86270adc18985f90be20c2c69651958d22550a002c1ff000a08ecada516ba4c240542ee5151abd2019a7b2c50f0a2212ec7b244758daa11d24e0cc59032921464e0885103b22e9289fc06900ce02c400b8130a263346409c8c6c91931b0c16c906311920a3a65bcd07193f343429c8c9e8be713f42f94cb5996a0fec65b51218d5a144288eced1221b276c78b51058596253a880c62b0ef24672870c57502921b2c420877d0fc6509c1a24fdd822a0524b048fdd2041437630d95a2a1933c2c9b650c7842a3e9a625c5870ab6312a730d1710025397ea618a249cbb0d745124e2b9f122912714d1a52231389e28d8a448cf3111c363418da99a19e4a5d818c8cf319e46304d7f85960b145504d679afe38a47158d6705a2389a6bfc1371afd32ce6598d189aff39846bf8e5d05a2397a0fcc1f921e5419683294aea0df031c8374c8d9a3231b409a8c8ca14f01a4ab880e12ad13d0e0cf8f430339424611f8cfaa107495421440819fc60204034507f80d2039489044e5a4ba46a21e0c3c12c4d12e625c84e4a0ef0ff467c50759466017c4ff5071acee07640eb8b80a09f1a2c8fd504180ae341281bc6c30d82105c0ce81b52ac13eae2498faa9fff11ec31f4fd78d8246ea7e9c01d10593ec6314863524b5080e02a82029f5b07742d34fa1897a287c2898f0f88fe1652101c203053a405a6fac34b2c9537761e883d91bb908ce6fa83a2828b541c017821d0bb104b60968f0f028a08ca7cfc3db0bb9083610d820c9f17086c2ee4f839de612e2013cd5b004d3dde2ba8f9f23b53d2e2af92f69e4b3c948ca4f43836a5882799c6350d0215c47bb4f259f3a476a787c69129493bde3a08ef68207040c33b4f0988425262084c2ef02113c1603f8d3a9e0714ac6a34ee78f62203a771c60d08dd32be25d8cae9da7157c2109660931f04548a8898e965b2cb43a94eab80fe3aaa754c4991d513afe317860f0c6a3afa768c62f1d7f46fc9ed4eb98aea4a6a6a8c68b00523544a524ea98c1a336a741c4b50aba396444180c1122139ae2eb85d9009e2ca2733c62f2bd9395e62291ec9c3f0f441ec891082ef3e0c0bb4e15980e04544fa4dfd959604544c84df5a0ea0e826e9c7d923b9373635b8ebe9b1749dc251400b8d16002c190436986d204bc19048f1829223c26c0c4a31c250d6605a841b06b21892391c12f03761c8c8c144b79ab612da6b1c56b0236358caca441f86920da473343c387e2107c1e783c29a93147c9634d31883e3c42405c80b23c1349635b8ee699b71adcb2b4caf8842349a650d15b08422a7a647c255017930e67f18fef08bf039422f420d87160bb4106810c986316ec0174c238ad246841e7841f184309fc22e4bf58cea2ca2596c3cf083e57aa577c7690efa1702571c25504792b0e6708296957f3f1ca924a9fa51e1892540c41f005d284604a834b0ada407c11e8df31286066c129825521ba03e416e920124a6117a05ec56128ce02f2507c41b0c4a106c23d95ea93af107c7d24741a4821d022e0d027283623c21ddd05b0b820662022c04507763f1a4cdc1672389263e0a491c49077052441d4989a5064ad24abcb5d128226ba4a2c6b70d7229b23a3c52b0e8d24c640f88290ed21df43cd90808e8f161c3a348af8a6a3cda44bc6b70dc90a1687e89670509220e25a91ee910300ac76948778c5a4e3a428c3771da102f60b080bc8ef3031c4d34761822a25123abc1651ab11bee0d186fa8e8f1574b3391928e7f0b8c1728a0e8dc319fc5904647878e51ea2d6c663101a1da49c0446f8c6a3282127c52326bd058603c807d0aa9007e1a4927e8027004c00f922308de058477985dd07a602e448895ce839f3bcc1e985ad1b9a395a0b0d22308de17749d98f6f003e02e42ec8013240a1a4c0b08515039e4be419c945b25b62ddc3ab824f24b2189431985f11de220b42b8834f28e9073e28a80b90bb2177434786930976516c5bb90fd29f6387c43b86e10c8e1744129874682c3007c349922308de17747b780b90bb2004c19c926128b61cfc0e781610eaf0d2c97c8f6f0ace016404891290116469c312946519c1073e2378003240a11bc39f869b103e1f5c3be8821039d1d1e2b0834b25ea067c82082908e7f488c23785dd1ede516c9d9801f01721a4c001873f0ac2064c93f8e6b2206094c36c92f525011cfe23785dd1ede4984349801f06721764009873f29b60b74058815b1f5a342a39fc4bb0006481434982912252189479996611fd614cca5b92f3214d16f61a5927e88df004c911846f23963c3c2ee45ada3aa)) (q (ReplayFast.packedGroup 6 0x2b8c74a8299052a3a347448bf31b1a10bc0438e7d0412104c747804f19aa03840568adb1ca9104e2098c930a6a14e40b2963d1c7d02b605a80ad076e00bc7ad91a497e7036466a442d8f3a2b8c74a80cb093a10bc2168d8d1d1e0374745829b17e524660558d8d01ba3a2c5718e950c96194c74e8e9b0bde4902055cae31d2a3a64233879d019601bc48c8e2300a606c405549199232307672a8c1981c233525f9c6531d3a586c74d49199d3206a40378ae31d2a119c3ce80cb123202ae38080ab0f9614d424e842b085e2fca48cc1cb0f3a2b8c48c84f90b95304e3258e9c9757376c5d58e928f3b2b8c74a879d1d36335407186531d152fce79b8e928f3b2fcc5718e95180e586c2f78e8f19aa259c07180d91d2633447458d8d17aa1bd43ce8414980f3a745718e9519aa038c3258e8a97e72b8c74a8cd51d220fdc9308e8e92d7188c74485d512d639f25eac087202a39f25d5c16502d238fc07c8ca296eb188c7444b2f9eb22cb63118e9295c7039466a4adb8f1e376a0c2c42125b22a7cb13855508f606143634ac38f2639fa53ac68506ae18d49c149f5873606624b4c42122010d0e0ce824b25ad0b9e1a5902f05ce0d5440f882903961df43cd8d9b06f60af40a18343244d24269d98f8a91ef0d2c14882890122323a41bc0910521208e10a8c7e8b831d243b2825522f60f6457d45b58d1643e470f93c088d3044c08789c885ff043c4bd41e78696079c4a18d9b01f216d20f3c4690b6a469417f81e70ada0d2c36386890db116d62da8f1923963474571802e8b6b0f44698446983ce17041a5856d03ce1b1c17f84690db1079e8e5856d06961b1c17f80950b6a064c917825303cd11a61a5856d012a06748e58469020e041485e45c1812a15b4016802b00360f448078fbb1b1511a617f8d1d203d0bfe2b6809506961b1c8e58469194e176417f950321ca07ac0f2922704a6032420d922f1ffe1892234cf1923960d2c23489431b3603e42e0823d0bba095494445c1a39617546988d1c88d315b487281eb03ca37cc91385d504a63c446418c8085ff472c04a856d0696329c2ec950321ca07ac0f2922708d22b0c7be944283ab54d43b38f8d201a40840ea911685d7536c75e426584ca2dd2134c6bb0c5a074483386bf201a072c2e0414b8296042c81387670ed240343c988372175052e2b680950696250c0ce81cb0295099660e82ff17560d5413282bd05d6408c47b88230ee21da47c0824b02861e4c1348c1912122fcc53a922712d10bae13282ff175629d41758969858e2b6a175c2ff17560d5417590bb04ca403410a82bd0d7637cc0e88bf285d7085413282bd0496097456d8a7506960a22132c2ff17560d541bd879b05fe2eac1aa86bb06f6253c3c982150efa42ec12586bf04ca2b6c596823d14e909a617f8bab0d76412c77789f50d7e0bac47b826915b60d2c4b48b2d8c5a2fca175c2ff1756412c15e824b04c22b6c1a5828905d60bfc5d583550d761d9c3b88769201a1e4c85d904b04961afc130819315b5242631695a5121129d617f8bab06aa219c4fa4969a986412c0e582bd1b3637cc0a18e728b831dc42e04909a9f6304a43bc56916550bfe17f8b748a4f07648e242ff8d760bfc5978c1d0d060d742938fcb0d7e18cc3c2903d0c4d149e60e887713ea149c1a382ff165e18b45f9850b18260d043aa8c1890ef307435d82ff165e1a0c1ae8877180e12b460c8bd5093214944228c131b12385441748778a4e21dc60982ff165e0d7434186bb12d224245f9862d0d9e3f2c2b8863328ce2014a608d1c92131084a3b92d90ef23ffa43bc2ff165e0d7443b8c192a4e21043be87e3167e07548494877a892149a0bbc10f23ea07640bb452795b6149c5f9863105fe2cbc60e86b70dca3e049b98a748a4f2b6c31782ff165e307435b86e51f0250749dd9379180d0bfe43b8c070a4e2dd435d82e5204e1dbc3ee87fb05fe1b5c60c91c723ba4d349638f71182612bc1e2862d12122fca17fc52716ea409c3b787dd10ee301c17f8349165a30648ee927f18252cb625682fe90ef2dd435d8527204e3e0437282ff10ee12b460c487790ee14945ea487785fe149c5ba8c970236409c3b787fb05fe30744b48e15182615d443b85a117e612245964e158c5a10645f94c9785fe15ac4b484b300fe139a293cc1d0216044c60382ff0ad645cc28a84b309ce149c60c8c97182615d443b83d517e521de5ba86bb10ed325e0858113180e13544b4807e8a4f042c0899025180d0bfe17f8bf30c5a2dd417289f50d76357a17fc9f516ea25a417f946f192e17743a482151a3a304c8d081490a4d325e4b483c507aa0f446038e15192e36e460942ff93ea29d45ba8adb29521d9c7c68217202625a417f824b0c561d942088c1302923f742a08c07095e03062b480c10ea50bfe53a8b7505fe52a2914c21704d9487635b9350a0873f4c81788290f36410c1bd4469a39633820f8c6d303e2470218ad24100d107c60f886d30b960c54a9b41f183e2172ca9b86a30e4907c636985c90ace172c7d7868b03e2433c23486aea42b0c3c2884725a42a1422202c7250809485628884bf032d480e2f882b723550c5636d91c10d1200ac25e850d036e0c54098520194b2085c56050ed8a9a554a86bc01921ad1c568768cde862f1c5418b4077911201dc18b51fba0d2) (q (ReplayFast.packedGroup 6 0xdfc8b68b568e6714543998b710e6a3ebc59e88ed16960dfc7558b5716ce18b435c87c3101a28b416590dc8e6b1ccc5b885150ca71a2425988ed145a194c1228b6e8e6714a45a5424595d2088c2f08245066a4b4c000424595d2091459e82cb14ea2dca122cae904862a5c1a3860f044622c45a5873301aa044c28f8245042a48248eb47338d121cd429684b322fe4984399479d95d22cf430f82cb16e6176410a934e8f1f044c41e92c68e6f1b541a847358e6a136c44f4735a48a3ebc25986890e6756845ab8ae9145a2d2c476865316de128c111849325963372305c6350c164dfa38fc55d07051c0608789f08df7432c2b496791655194e30f91ef0d5e175c36a83db07a6311c197464d859656aa2c1c3c5258d06160c2850a8b0315d47fb45498d7e465c3cd84890702072cab44507a36a276c44544f78a2255442f7883e893b46cc35f4467959637f46524287850e0be221bc115194910be1868334885b012c86c441397fa147c5e543e99f9e0f2ea6a85d8875b1a049c143438aca0c9600186c6862f18c437242bf9fa241543fe41d58292075214aca9915ba0d5455442818d22538a11ec52d1ec5078e69d81bd09660f3c62383108347088c000416d8ada0d2c04a8343047903d600e80f4829f1b4c789414baa92344206ac0d5158e297c0558b9516be1aec0a782cb10ce3c9c4ef862d02962f720a7cb5f01562e541aa8c04824b204449640ab8156049444796350c1230045df8c05029e2f740b5c62d0926336a0a7c0ab01aa2b1c092832d03ce3c644ef812100ce043c6354081a02a0202055cb1b0156532c969814f22d62f745df84a3092633720a7c125029e2c6c05594cb25a6035456383731e32277c0908067021e3192055c125029e1b5452f80d5158e24fc34392f702d60dcc4ef90f9205a187c7df8f191e36112c35784ed00ce0c942c0862b015609dc661416b824a05a687c902d1f7e013c856415d9c5231ea0a7cb1b14be2e54165814f024a42dc171821506f640b43ca8c0129961ddcafc414f86ae3012092cc0314be186460181250026085407795b91635049660180ef163603545638c050cfe24fc0f3933b13be1a5c40f881d0efa3c2c2e08b5f17f2047e0a4881a81df300c0778b95180a00745af8355208503d67e9902f10521e6cb2040ef96be035456383471806007449f80ef0c5a2f740f38f19180a40bc2c5881d042a3c2c2ee91fb0b820a0206ac0d516bd03ce3178217223903be00e8e77180903563178fa7042e297a065c357270502b67138a488157311c92b408980062a7c23f92590b26249406482531d79021e7a985d880af337c8488d3e806703dc6e740318e2e0502000ccd500d200045f98d8c8003035474c8c191caa2b8c74a859d08ce1e74065806f010e12743e687cb0fa21bdc39a80311ed20214000803307ce39f466a80651d160afc04440318062376c60c8e5500ae02c40b2816902b9021e5718e95086e021c747403195c63a5406a8e99183239542ce84670f3a032c018816d01563a3c043903f0109021e02b8ae31d2a02d4215842f24b23a4a02bc0d5010e19d45718e950a6a015c0568e3f0aa61b142af80ef1b1a05a40b58e551bb603840738e8b01e6012c026947d1cfa0a447478267086e2802079c0870a6a015c0568e3f01de36340b58ddb01f6035438590a481df03540438535015a1c2c71f805702ca036c72a81671bb603ec09240ad80ae059404380b1198d015e60e80870162015c74680ef1c4604cc6ed924519a902ae21b903f1925015e06a8e9915c63a545f98d8d00ae3da41bc80ac80af035474c81a915c63a542ce806f08ce1e7406587330e6e1fb43e98583093a1b242178e9d1d26188c47080ab0e02015c74840ef82020c6409840d599aa038472a80d51d2213c42828e97026e388a06ac4f71d1e03640778d8c810f335406a8e9101e63a5c0708e55010e04dc2828e2281ab03646c6806f01c239540718e8b01e63a5c0438ae31d2a032c08f8e8f01aa10ac2178e9307721524ac090ed0a6a38fc0b481a303c6053c07a86770a0e388a0f1c46500ae167c7f4871f210a1ccc16081e281ab2b8c74a846501c239540798e97010e1e7406a87cf0f9a1e9c3dc86f7215203646c680e11caa1e3c6ed80cb01620214209816502d214d40aec15d1c7d047e0708e5501b236345718e95086e0fa406a40f3810e0a547488bf31b1a335427b8e8f01df2b8c74a80e31d16304c02b8ae31d2a119421b80f31d1a1e7406580ef0f3e165c216849c81e7038472a80e31d1601bc7db86f517a903be5718e95086e0eb423280570f3a14d40778e3f0a9a193474940ef806a2b8c74a843701c239540718e8b0f3a032c0b492f10df60f2c14c80ef01e613147468ddb062e00fc08f44f7a4c23352216c7cf0f4e4312209c0cb01621e3c04292d117550a562788087852a021a1dfc4f709da0efa14ace9915c63a542ce8c1c810f3a640438e9117e6363460e8c0700de015c5718e9508ce1e7406581a9052a0f9c38187cb1ffa127466a842f086e038c7498e8f1d16194c4b58e9a852b301c5718e9508ce1e7466a80e31d160a5474484130f9e1e9c59744138f3a2b8c74a80cb093a10bc59640879d3224640438e9319aa038c745829b052a2dd474e408795c63a54233842d0f9a1ee437b8087015b3a2c0718cd4810f) (ReplayFast.packedGroup 6 0x2892268c21526521d9c78582fb0fa621645228a4f0086134452586031fe228cc2b886d5068e36dcacd8a49103715d452347d390b2291410a80432baa27fc3e98a1326523e0418b837f14851f4e42c8a45047a08544bb8043065a28cc3e981d707aa3c1c40d4859949e08f44bb821510b2045417c87690f26010c1968a3303ae397a11ec977042a5754445823d148a25243168a4312ee010c4468a2503aa291c458c5b50a1508f6021823d1f861b042ea936291170854527885994264ca43b38f0b008613445259059144920f6a0c86c119a5206e51989ff20ea46fc31987930eb6508431347d393fe25dc52195d5015e386a3e2c62d23cd010e1738a4d0026085451290230ece3c2c80687c5003a284c33f8043149d1f162c58a4e85cf293417387c50fa60d1c44681e712ee1d545249323148a21dc0858a4f250a28923e9c34703ce3c1c4bb83d5148a4c8c3aa8a488f8b2934aea89ff0c5e1f14304801d1426572c2ec47c5a65a2932327d5d52c7d0b9e52782e712ee293451995d50f8a00745098f070e7e0f543278e2a8f8b2934527902f14660b9c4bb893114490b9e52781e7146627fc52680af0c5e0b9c00e921d14250b9e1738a2486c319fc9a78357042a0d82173ca33205e20a43cd82e7015e412a268c61f0bb2284c527821509a21a1c30f86330c0222dc91b87d289a3187c34384c714661b5466986af148a145408992cf0ede1f7442c84d08f1718bc3168ab703ce2ee224bc62f1571122e5ec8bd313a64c8c5e24361a40a1baa0d9cb0d0f8a182440d8b0103662c2c009902f103e1da441e41b38c5a182430f8b0903662c1c24a8cda8367284c0d989990c5a159c30f8b090d0218d43048cdb200612242b889be836718b430488cb118e57546ff87c30dca2c2c40688411f02187c584863519b63a7c7f886570caa122424b848b053215c40d982cb160e4214b2d878b160654d41b0481b8c12284c4588999119a187c584863511c229fc445881b15e12386aea8ed091171b541a390cb1606045444548cd916226643048b0b205e207c41087690fae233410a85dd1cc20f149848b02919b266446695d505f2042c08a8b0310ee58fc53f48b1942618240f38a7f10230b14aea80f28f8b2c3450987c516160cd433d861923c6207c3b48811002620f610a902315c1204640881e7194e29fc58182171aa520464cc810f1c02329c09047c5961a284caea87c5102220f41b98999021e222c41f8a7e91173d2c1a38b0521963c4c5818527160d20feb1f8217213d20f65098811161a2bc419790451612206ea59929690231b545788b0d0bb208548828ae08f8b284caea8b010c5a1f1436a86d315e22c1c0f096588f8b2c0431695d50f8a266408786e51f02203e81882f88f8b2c345808a13101e29fc10b82c52a6e29fc31695d5160e12543e28f170dda092c4098658901f16f458290eb2ade383c5818dd3160d202e00e902e8ffb0b8c95a8c5b2cba3dcc23981a901ad1b361c382b5195a337c09c813718ca416c642404386ba010c36647ed82923f948c547d18d0a18d43e847d38c3e1a1c3138c450c011f461ab880a8f9f18542ef8ce28f9b1ae4b1f47cb9dfe276c8f0457b99364b7a25ac4b509aa32547dc817f2ab510a60638428840b1ae435f878526ee53948c5857b040a405a3d3c09517de2dc410a8b428e6b18bc41a47338286418233ec2c5058e2902329c5c309c902be0578a32828b3c6c0a2445f9fc601a4930845e8b5316a481144eb858a085c2d4938088df183c75d42458ca603545a5867d048a2dc4a5586170d4a26c4891862d0c5e2d5c0f38a96848b19f432980d50e6628b41228a97058a09243a58769278d0916399865301aa0914343861f02bb40b42ef811302b9091639a8b3d068e1b545b78a2d0e6619f432980d502260914345832d16e611bc15e83a90cd633247148c6a88df194c06a8113169619f412484eb0ea2048440b81e708de2d5a39aca2d0e6619f45a582cb04921d443a788170f2e21bc4d881e716ae18b486e47338e662d2a33ecb4b0cfa1cce30d8a2c8cfb19f410a873316de28b410b8a97205a079c0098b708e6719f45168b4b042e2a5c0f38b57092618b466d8b728cfb194c06a8b4b0a3e26c410a867d16e21ccc5a5902d16de185451647338ca603544d881150e661cd42ef8c7a8e6b08544d8867d16e2194c06a81150e6628b410b8a970e6a1e9c35480030d8e157c5b391db0fbe1e6c3b8894115d20cb459e8db5257d1e9e6358fe300222da23cecdfb0d5a384a39ac65301aa2d2c7658b568e67194c090467d8ca60354a5592050d49194e3298b710cfa1a5610a8e608cfb194c5b8879d24461e9c3298b71169628b430e87330f3a2dbc33e8695103e1da417982e10436087439a88ed16511e9e3298b71169628b4399879d16de2a5c162861d0cfa1a54412874f04911e763298b71169628b430e87330d36207c3b4865316e22d2c516861d0e661a6c3298b711cc2085439a868f11da208417982f90cce0b840858e5916ce383cb1f8b5710ee2a5a39ac65316e22d2c516861d0e662ba433f8695103e1da498d8e608ca71cd459e852d1f5e194a39ac79d0e6a14b44768eaa8f3b0dfc5168ae906ee1e745b7822305962d2c30d8b57092618b432e880f0e9a091a3cfccf10d5a33f239acb670d7228b41658b4b0c36)))) (q (q (ReplayFast.packedGroup 6 0x49fc15f8113060d0cee24c8dba860f146c46642bf8daa3ebc5e08bdf163a30245fd84950a4a1a0c4228d35069e062a0fcc34903de3e1c1b995730b1a312c2d541e597da2f3c25180ab0926044c3ac88cc83131b54b23409b8bc23ebc3449185060e07e410b82bf06e6026c96a9619067653247f0850c81371b541a4927f03123ebc2f086892596079404d850f0a1a53241db8fd10bb9026e9518faf18b206547f1809b08ea3f7c884896b195604e4879409ba0d6037404d41e59f5e17848c281e506de04c47b791090bb90dbe0f2868927e90afe18382be86771b54062906b07ea3de215fc5e10daa1a241a48f1d097612fc33a8faf230a1f4c19d83bb06de019c87385dd031a4ba415f43bb86921b5478e84bb097a1a247d787252aa62a7a1b7c36f0bba49844d0952486df010402389c103190cee3448e2909ae1772183cfaf0bc24a8c36a8689230a079c48485bd060e0e5c1698f1506760f048cf84bd097e03147ab8abf0bb90c1e2f0868903ce3ebc8c28909069247dc183833b8cee571c178915902020cea183c4bd097e347441b802e83f30c1c7d785e1230a07e4541822306de12b438e436f9f5e1b548c283491e3a2aec249836f09463a8c69a82b503150dbe9518faf0ace429c366836e83f33ebc95186d50d121abc8c283490a3e044c78e866f0ace07bcab98f870b1a429c1b784790776129c06f9503056a07e2337c4a31f562332183cfaf0bc21b5434486af230a1824aea8aaf14fe088c33787670ede0c1c3ee8669095a2acc28d934c8cdf044c2f5d027151d0c1e17186850ee61fcc33783070bd612bc0948fc4937f1adc75f41ad9bca00246f081ad1bbd026e62c8fe10262026c0ca49b186923ebc2b381ef1f0e0664ab889a198b206324cdc6d50d121abc7d794010472189a4ccc6b71bce1f0c910499799b2337a4c7c2c51a510e861a382b511420e824bbd027048925b695b8cfa85af55c4074818c826b25ac95b813505ad25ae6318c68929302b416293de9283088c589493f89665862498c33b005d24b66b38e631c5a04cc6f84919a78a281a476c2e3281a0d5c94c823b23a9238636a8cd3160e2c4c30f84a309261a248c284b31342043c4708c751ab6411a470d261248a45fa466cd35248a1e72465c1131949231e811824485d7189c78a924105d507a62eb946f0d2239ac0f4802e830b3c2430f8184916f3f6c017488d83ce1702445c99b23b521de00e869690b319fc7c08821240e4ca2426cf812635166e2cd898e8bfb3e0441085fd05e5206e10b8fa68f5318bc3d448079e4e3e9c35f82bd042a1e14a7582888ffb0d1c86547d3a4be45623acc5250a3e035217fc11305fd1cde026957c8e673e642e642cf8d6e1f0c42087930dca1ddc1ab921d06fa0b3c3fe4723a8321b047e1471f8ace3c82389d37d00fe4612379ccb5198119e6875864fa232516c2ee464792da47ca281c55b0a0518c636987368a4f5004b2941118222149a1e1c4b3078506e60dc8722888318c4220463b8a4a52022c4d4dd10ed0a5e31d8296870b1a341c241cf87aa073a2c1c5250c8d140e8e1926e89c703a47a0439b8a4a42c2182c0b710990aa6182899682c30584154435f8c5e44ca11ec10f26d507de25d86d30a5e156c4fb86790b1102be317835e815b02bc51980ad149e0d5451240af815e02b41a781f700861b541a48d4f2c0629245128a4505ca477c11e436f8daa159c2978d32815f284c5278e5d015b02bc524804303ee02b41b78a450ad614b425984e32c06042c51993fd05ca28921b7c0af149207dc089851b06de291c2b085030ae2293c512902724861bca1b7c51b0e2502b60578a4903ee284c0568a4f06de2914089839b148e1584281d1390e6628921b7c0af1492284c17180430d1207dc2b5852d096614340948c591c7644e440d40ad942602b452281130ae2293c60f8806815b0dbc0568a1305c602bc52480430d1207dc2b593630a5a12cc271810b2c324ff41db94c9146636fc38f875886df02b40e380c706e902b65098043015a14b41b78a4487374d548ee436f815e2924171811327fa28cc0fb80430daa0d249f6823da4fe291a0c5c011270a01a2056d16b015a07dc6808cb3191a0cbc1cd8393031502b605780430d1207dc27f85052c3250cc52280ad1c8d02be0fb8043015e28cc0c4c34921d102be1bb8043189207dc527852f0ace429c197823d069628940c4830f22260dbc0858dc3015e32221b7c0430a5e07dc2b390a7149e40940c68a45039613420c4c1f7047a28941bb804318920cbc2978567214e293c2c18c490a5e1a240c4836f0a0632ca2c1d02522622914268c1131b8508f602190e903ef293c11e8a3312ee07dc52481dd021e1f4a0fbc4d1148a158c0218531047a25dc51981d70da6293c4fb90251dd6291c08581df0ae207dc51244d1847a25dc0888a3303ae1f4c527423d808608f4297897709a2291408a823d0a2a293c02195d51492149c5238d5d0b063d2c3168a428b0718bc4ff44d1847a14b4021423d80863ebc50982e30daa25dcaea91f51f0208f4524864f13fe0d1c8878a451f1218b47898a42847b010c7d78a1312ee47d43b787dd1f02043c17195d50b2e3dc402186d5047a5754b1f862d13fe290c1a390cb0bba29140568582847b08f44bb8043149e1344509832d1466043c0eb87d39b86) (q (ReplayFast.packedGroup 6 0x492c17682ef00f200bc0ad856b29e1071634d8ef1103e1da48d741b7a04a000c36c86c6802b00bc00a811c835f2f2c5a78bd1132a27420d6c6bf1ee21dc417282f9145e085c54c418989f646020b5cbfd0a36303a09ac68d1f1d04462b2845e81ff08c445082888177048488c8f232211027e059905e813314940884035806a1b547d786890d5e026404f80bb25ce0bfc30f80ff14c2285c8f987671e16299482c8a288223126454d40ff8daa1a2435780ad0c3e027c7d780bb25ce0bfc07f81350aca157c28f81111432299c8f984990ede1fec54d41118c8e28840888a1a826b02b428f845f18ed03fe4b8898123e61d9c785898520b225ca05dc37f0241027e04f85970daa1a24357861f015a128c2928499187602ec07f404d809a0f0207fc12105fe384a05dc5251f5e02ec95d862d25ee25e450a8a5b14ae15740ec86830c6a241c52940bb81763aa451095ff130902ee4c095ff1439027e36a86890d5e182404f861f015a02ec07f8a5114c205ac53240ff8d1234ec39b902481771b5434486af015a187c04f8faf01aa25fc4708a5514de043c8f9876d0dda3b8c539409f9f5e027c262812102263ebc056851f017628543238d5714a502ee28f84c509260f1c7098e0b2ae255ec7b7813109c6063204fc97f143629548fa876f0fba02b41e38d48813300d404c8373013e3ebc2568a1b14aa18b453986b727ed027e7d786d50136035450b8a5103de26c43168c4b128a50ba04dc6890d5e187c8c240998b2e1b5434486af0c1200d47d780ad01320dcc30f918514c244ec528862d19b6299204cc349006a1b5478e80991f5e28541a486d524fe4fb452940998226131405685250b2e1b5434486af0c123ebc2158491078e4b1c3ed87b308160f7c7c980992a66360204cc0ad0856165c2518eec806b062401a4097a7ee2722044c35d0b0900d604d86d51f5e1a2435780350216266c04490150baa45fc92d8469012e088c88589972c3e438a04bc10f02262672044c089012e000c07f809f0112025c36a86892546000c7d78099074a58447ef40998006036c0cb8f45002e053c04c409f821602247f1899b0269025e0448fe31336042c7d7809721e604d404f81392021027e99f8017032d025e06e83e30bb9022608592a3013e0e5c008818d013e3ebc0448689012e1a247d7906b105604c2044c09f13361a247d78089012e06b42ee80bb0cee005c1ec84bb166e04c20d6c99b021902ee3448faf2396177484d945d01a200ba044ce4b05aa472c04480bb0422043205dc6890bba3ebc8e5909b28ba24c2044c5dd1f5e006400b83d905e21f4c0448510813f027c4cd911f021604d204fc99b0d123ebc08580971056065c09880b100d2079480840978cea0404ae381af288100d604d92a31f5e00d411a8237003200a401690d70166030c063806702620fd428881b7031900d6344809b1f5e06b401a83c1013e02ec0e280970952510204bc04720023ebc9518689078212fc1138393068e025c05881f2844f3ebc95186d5044e065c7ef83a4844f3ebc9518689078214440c680db036d071605d8faf0d120f0404f896b25460e4407fc6d501ba1b1c22a85dc81773ebc95186890782027c05d8397049a0b54068944103e612ec25980c5044e071464e80ff22f107160c681c518f2172cab682af0eb232fa126cfaf25461a241e0809f01760e5c83580d103e704c40c640d1897e12a205dcfaf0d120f0404f86d50d5e25ac05d81f3049a1444284867501a109363448faf0782093488490d30319093636a8faf00060a341d282b1038e0dd20f9c68925463ebc39281b787263cd2068c6890daa3ebc9518677097e04c40cb8fdf01860e94067cf6d1e2902ee1e080b10176584409840bb92d600242ea82d718de31c463b82d118e9027e00892611fc601a403390152ae202c40708017026224b411d8dc11bae04dc6d940358d12026c7d7804d077600d2026cd5b02420fd4a6484b3228900d604d804d0d123ebc8bf80350a0214140678003013e3ebc06780bb18b2259c2ac960f0daa3ebc0988197018a089c36384590b9615ba067c0cf02620314b0f83f4819f00ac88483f520e625aa05dc0b1016a1d0c098409f9f5e4a8c0db8501009a259c36a86890176034404b809f0e0a037488380ce836f005c00d81afa91e04c2068cfaf254602ec28086d50d12000c06782d304f63c52067c3a52c1e3f7a05dc397036e065c06d896b03e6005c88487ef013100d604d804d22fe06b402a86d525463ebc1bb818d070e0e5c646896b12da0a6463b8c5d05fa06bc01a8047267e17e482b825b21663d2c6338565049a1d645838b0323be2c1201ac96718e631bc00480cf006a10cc05d8fd121c6116463a8403160102ee12d8f0101a2118463a80e9044d013636a86890d5e4a8c7d78f2f076e02ec0628483009a0dbc09885d512d60e5c0c6436f897e583c286404da1ae013407e41ad8d12026c0d6873724c231920d6c68901363ebc1b781ad18ca0f0649f8120835b00447f19245202a55c46ec8009035a099c6e8436f86de0eee0348067016a57a21b7c36f07ea53240628c6502423f84aaf436f9ab63192183c1d910e50afe930924509d107e63ac8bcf0a362f0204dc18901350796879813912d504d609a90f28137026c7d786d50d121abc8c28373069207e425181e50676) (ReplayFast.packedGroup 6 0x9143168204830f061c2e28091012a07dc05e8425041658a20fbc0950b8a07ce0b18f370d1222942899083018a153a0c3c18700da024404a81930bba176412a83b90d4e24541ee4187830e3c820bed56f023614bc0be90e8830b01bc039835e82fb05f4089916911be147c8a981f711d505f6037807302fa23f4459818511cd05f60be85670da6506469d91bb032206042e98f29166506168af87810ebe0d7a08dc11b030a06de2978034830b061443c81f3117a01c4037807311e6457c3c087830ebe1f1c397912d128e06dc2ee862f04e507ce0c2811b0dae0d1c88789471ce221e4038807500de25440e2d0210fd61cc48964185895a046e08d8185038a25bc08d8185038a2544038807522aa1fac3c281f2838b0714144807500e20a648aa80350a5a252a14cc0350fd61e148af8298851301d403890211ba61f920e2c0350a5a24ec089916911d5061608d895d129a00d428a852d11de02aa08dc1c5006a1b5408d88f50d6e061414482998a5a239a144c07100de247c00f885a830b18bc31688ab1e96238a08dc6d5030a007c038806f00e6457c3c087830f8e1cbc8968871230e32e4317811a830b00d40c2824d8a5a03520c2c03522be1e043e391870a5a1b54494855f1e9606120e2c1c510f201c4039824d03ce24d4a3988f2849b22f412688a285071f248e7424d80e201cc10b8f5d11e507161418947038a09343e0428380e201bc8968727049b40340f9d15f11e507164ae807500de450449a83d5096906de1e2807508820f5449a417f8a5a00d20bdc5f12909046e4318f4b10ad03661b38de280ef046c03b856b000603640ce8095096650cc6b1959503e6409403c802702f653c425195cf02fe3bf4684417f802609fc2ea8d2d09e244e40f2417b80f2093208dc079004e0cd408d80770ad6000c06c819d012a12cc6b1959503e606648128079004e128c310950721ca08d4af08179815a44ec684411b836e03660bf8027023601dc03c80030ad612cc6b180d924c604640bc91cb0d1a05eca2e800d100905fe08d80790966498c8e5828282f7009c00184b30d1a573c0e282f082f30cdc0bc817b106214a4685417b86da0cdc6804179866e0db4a628d008237472c26e811900f212cc00180771ac6009c7c585d7005e0bc4a12862081b3401479e80d9033501e69be856b2832009c25986890a5a58641db8119006a0c94369920d193640b43894077804e12cc03c8c5902f6046c08c817f02f214b4344937d0a1e0edc0178c9b00ed0a0e82488e4849b009c19a4179804e05e419a828282f305ec08c8079023605e40138c590a5634ec8b3828904aa0bc4017824d0a0650948a74289804e3164295817b02f2459c03c800302fe12cc146862b29b645bc2c782ae850705ec08c80790236000c2b586c702fe009c62c84b30db20a0c146862b1c96189c16985c5041e1a347a983848507000c2b586c70db205ec08c8079023605e401387ab04aa0e7c178802f04ee50941da417b896656541e9817a83e7423479e80d9033d05ee0db84b32b2a50cc2b59419204a009c62c80790006079c0f984a302f6086c68e85d5020a407419a95cf151608d47aa95e1015905ee0018b69051205ec3d5944a83e712ccaca856b2832009c16a806b066a4394a7c41b78ad650640db41c59ea63f6a03dc6710e2a08ec87990770885008e82e8290802b0094011801480ef46b472540278d2212cc92582ed05de009c08581f300f601f448e802f1a76109c1de92650a2a166410a80770396071428981bb1f4107161708129027a486438b40778b3207cc92582ed05de01ec48e802700fa00bc1de811d26fa43ac2b584b3084e06bc69d8003033609fc141808b0c4e01dc0e285710532229203bc691217e01dc28941c5a4961664259807b03e60bb4177807d005e0ef421381af004e0474001856b03360a0c48e937d21d634ec0e28299861a0e7c36c41c5a4961664259807b03e60bb4177807d005e0ef421381af004e0474001856b033609fc3138633049a247469d8423011612947f18283042a499428a937d02160b8434885132032030c0e2830b24060e7c42982a90531071613f86270c663f8c141821506420ce47838f1506ee071477e87a70b4248643fb41c58bc21be40e2883321aa445444e90d101a6001c1b18ce908ca33aa14ccb8523462f440f0876a80f718ac03d807f05310abe2c388dc8553007477881c51cda3b842cf8bd2853307cc92582ed05de18ac03d802f143e0fbc1f89624849b089c315807b005e356c1e78f10844f01f454041f3a4a2009e779802683cb189c374862a804f009c2cc41af85de3554a278fc682b704bc18c830d0465009e8e5924b05da0bbc0ad81e5042a40943488003005e308c0138571110601fc25c85150a5a13c427a8a1f08fe175c80a8fa10b5606eca7c830b0c1218849568633229a07140d741e5800612cc2b5959503ca0672013c15b24960bbc176800309661c2c013856b2b2a01640f2c91d04fe18aa013d24b05da0bbc01784b303ca145401383b72461079603f924b03ca0c3439182ed05de00bc611902502b61c2c10a84b909f2287c20885d7202a18242518853035e1a6c8d3881e83cb492c17682ef005e1a442598513070a0ef4939415ba4960bbc1768691096601e4017815b038204bca278385076e1354aca82a882b7))) (q (ReplayFast.packedGroup 6 0x9ba045c08b103e1df4051408b800e022c405890c8117231400388590efe028a003c007021e001c038806f02ea046c050890d0d6e1cbc08d808b01421cd445640a18142001c045807100de075c087816f0e5e1e6495f887e8143001c0378073058e0d7c3af879710dd02463bd904a800f001c43e86b7000e046c42e808b1b56215a045c0a5000e01c403a806f0116254c43e8091038a252a048c091014e022c4b086d30151022e05380a50122046c0388075014202f4482894d020e0354045872b0e4e1ddc7c6853f0a8223442b886610cda1a2429680270a1a234c09491768117029c05e80a102362414038806f0115041e4a6807100ea01bc0e240bd8142029408d807100ea01bc0838901038a02f2083c0910142029449e807100ea01bc0398153020e05541aa918b0fda1e0c3be84af0e5e1e4c0ba810b2b6e40a4448415581221b4c00186c70ac6239a083c15300e201d481087eb1f1a1cc400181d1020d054e052889502a624ec05288eb022a45a20a9c0a501221b4c298964711d613cc21e410780e201bc89680910da61b1c0a78563125102f604886d3023602a447e40a1800e029c43880a101221b4c052800710da01c403a902110d202a62b18324814f0294003807100ea029c43e886d22aa02863f587850141029e08d80a500e201d403780a712a624340ee87e10962252c013817711b1029e052811b014e44441398726814f029408d807100ea24048aa87eb0e6208f2052c0a511ea0294003887d014a024405380a912c236c4085916881530294038806f1296457c8978782814f029405391110e4e40348af40a782362432052c091000e02942af84210d1212ec3c48f911da50296054811b014a1adc05388fa815301c403980a501524444393900d23163c2c39687c70122001c036807500de450447189891162230a054c007014a216c050877d0f264582052c091000e046c038806f014a217448288db22be1e0c397912d11fa4d6c6d840a58122001c08d80a513ee0912052c07100e6462c3be879306aa0244003811b13ee40a444c40a1800e046c038807310b6462c42e40918236242c479915f0efa25bcb0a88a28117075c0b9400781221d7c003808b117a25bc35b862f10310246003808b117a046c0c2890a8117001c479808b22be403435d81d08117079c49a4007823605f400340798226035201fc07100e600fc45f400780f2001c0388091014222ac04595bc8123001c45688db00e201cc04840a180f201c403980a1048a462c3be8ac3113102860508793058e4eda050c06f012b01cc3ad835e81233d7410b8886811722e40f088ac80f3001c45f88f500e201cc01fd4ad114d001e052808b01222ccc037807500e636540038da5294208a2003c075012201bc04580071b5e079c01f80bd1b5a30943648961127209cc0e8400783ce029401f808b01222ccc0b180bd00ea01bc6d681bf1b4a1a2403c80070a2612fc7e3950527c236146d4859d012a2582003c07500de2ccc0b18d6900e63654b1180a1015201d403785e10bf6001c6c840a5807e022c0488b33018a3f1c0838ec321790246048808b017a38e401f81e703e50246344803f0c4602448a380a51d86153c33b40a5817a00fc045807100ea01bc6bd8d7d1ae21b2403c80a4812302f4311808b069601c403781550ada54240a98d7b1afa06746b886c9021602420a9c34b0b76268c045806d036a054c1c7802f009628420aac0bd007e3cdc0f9808b1ad502f6045807100de02f405881c1037606547fc8c42817b00fc0458f0f0d122ccc761854b0ced02468b488f4807f079c2b0808b069601c40378073030e024401f819b1ada54246b882a9166601c40378495084a3f546bb403f80ea07dc045806f02aa01cc6ca91471b4a055c6c290fb017a00fa048c07100e624bc4b082450c5a1adc0484157830e0de40e5808b02ae07de2e2803e82af15841a5819f00ea01bc6cc8fed18a902f62a6806d00de01d4039808b1b2a094c491856102aa4eacab08c54807f055c03c8561011601b401f8c9904a602f201fd48d0ac2440c25d834b01163c840ab807900de02f412a86232c5200fc9d58f43206e4f8c1788205061a365c6cf864b1b4500fe2b09103291a58a4213806d02ae00bc25d8f2102aa01bc01f82f103ee0816af786ab189d07de03785b1189d02f61a5828f051a44647a140a78506461a052c8f512a6252c81087eb0f0a457a051d15f11b50256038807500e624144a6824501aa4a1c8c5408b812a096c05080a3014a029c038808b017a081448281f7125d0816038807500de01cc13987c122820a2447d40bd80e201d44b089531272461c03c87c12236252a045c08b0ac202f4102809500e201cc0c38299055e3904724827f04f60ac4a8588f6855f126424a89128533025414c8495055324e41aa88e285330d2c038807500e63934720827b0c4649fc7218e510c9239143548e4e840b46643c4418780e201cc47d947311b502f604a892f0c5a258435b890500e201cc1228091a15e462a045c187040a055404580910c4a18ac12a89330179081604a825b00e201d40378073040a09cc3e0914111f624e4144c8e3125624dc8c5427380e201cc80682731202254c8c588ea84e740347c6807100ea01cc8aa8541229623d2102c0a1014602940538071120a24bc4b081f7929a) (q (ReplayFast.packedGroup 6 0xb4400e858b042a178491142d589463a92168c2d1172e2e6c57a8b39011228da154caf505c60b445cb869305510b465cd82d117322bd433f8b7d0c2e1a5c40e8f0b11fe0b54adc833d042a042c009902b111a2ce490989bb10762e4a16acaa105a22e6457a867f16fa185c34b881f0ed240d2169c61f0d0e3f9a168cb9b0d6e28dc30f868716fa2bd447f85d707960b3c29386052a6e42b406a81bb1542541c0f3814522ba26ec25f8b39020a0d04aad8b92859f584c30042af8ed252a2154ca370bc22e64310857d103e1da481882f2853318bc40d429181aa26ecaf1875903b2026409081f51b9637143fb86ad0ed2203a146cb09139e2f045e7905317050a2606a8245022630fa141d2b1002509ee3498217015e0b9a0b3c075103a3c2c0b38aa11736311c2e084af038a2e4a0b3c81f0ed2409c414879b0efa207495f908102ce445c623824b095e1d940e28bfe84f318bc193427180ea207c00e87c31cee53ca03ac271004e00748178e61042a09e403a8ab884f30074294869a80eb21dc32f80752c7d09cea378d1c84e3007434d902f25b509be10e8f19002501d67c0882100e905be00e85ad0bfa18cc3ae816e84c7479c32f86672011001e00382ce84bf001c1d941a5800e0692128c00707cd035e00380d68487001c36e4241800e1c0a11fc0070dbd08f66628244845319f455582cb141908163eb87c3099218bc4c5416f82de189a0fbc9d3021e409c5a841f3a35e162c5474063989e214c7b6932700c633c20e8d2411ffe11ec12889a6811718b424a808a838b40347c688c081ff213c07f41c18dca213403941bb8c3612640ce41b5842e263a0cec2c52b15061e35690a70d8a02020c2c51f27d505f67e1852d006a0cba0bbcac5131a4c8c08a846282371a5c40f8769204626bc08d8b5c82eb01cc607416f849648a20b1c8590dc905569ee93cd1545041e0838bcc8237045499182f912be401a083ca6d020e305c30e811b0d36207c3b48155042a408c5b6415594da041c60b861d02361a6c40f8e610bba2ffc1e28113099a20e49cd41418c3613aa083c14102c658d459382e3006a43e41e2852d020e2ffa0a0c1630c3e54dc0a08155174505065d181630c3e1a1c08d8ca72b1e2fac608863b03c21fe438c8141021620f20b1ca6d182a18540b78b6d05ca13ac56980a902de1b540b180350d5a29b460a861502ea2db417284eb15a63544b018c4917fe30441cd811313da19e46354175982a29b4593824303460e84569416f94da30540b78b2725a60cbc0d1416f8d162e8c53682cb182a185408d816d18221b4c0b7849317d604442b286c702e60b6479c82790c4d05ce3cf8cfa82df046c5d18a6d059605b4608816f03ae27b40b9953f232d05ce317956f15a505be08d8ba314da0b2c0b68c110da6255495f901b20fa1e4c5f5862f02a62b4c37d8bfe82db1264a03416394da305430a811b02c62c9c4478ba30bbe34fca9b852d02a9058e60a8a6d02af088c17d8c870f9d05565ff811b1822078424c83e102a7044c65d411b94da14544aa94470a5214945ff8c17182200d43698d3b1746591c60a82cb16da26e403f8b26820f511c9f540f98c5e0774a0740bd9b263ef41318e8080fb0ef403e80bd001a176205ec4452a6502a67f183470022405414840a783c20352052c6831a35022e7d38dbd236a2034120865880e7125431685dd0bb20f143048e05028e46d2038d0c722e101be163910d257101b6085816c80c7097c673403f81f2373a003c00700de207c01f801d0d36202c038807300da004c10a8106807f01bc40f800700c600fc461867f23c6221201fc06f103e1dd4003803f00e6236433f95471f521a5c11f88a680c701bc40f8007011640bc0388073007e001c33d8cef00de1e4c031408b80de207c003803f118640bc42092b50f261924a1b4075a68a21da037c77d0eb600fc037807322be01d41af88aa80eb01d4045905108561df48af84c50ed20be4085811a80eb1df48af808b0ed2238c03a88ab014e4ca401388c280eb1d6c003869500e9028e31583d720a9025622685dc81171df4051808b012a1df405281e7015102968af88e2812b1df405e806f012a00fa045c42b014a08543be876901164ca48af88c28117001c00e876905e6199c3e2407580de01ccaeb406d8a2a001c6a389270a3a252a01fc00700da022c01f80070cf623d201fc07100e6457c3c187e91eba0854003867b007e01c403a8e6112a640844a5403f800e00fc0a9867f0cf623620a9c00700da022e8f186970c2e02b201fc00700da202c00e808b0d2623d434d9169007e14540858347232649ec9d441079eba23d2054c77d0e5201c4037915f020d028e8af88e680db022c03680a9103e1edc3be915f0146207c3be915f0ed21ca4003807100de230c42d9329225a085473088e68237238c2c488e6820f44b442d40a9903e1df405480bda2be22aa054c62f103e1df43ad806f00e6457c13882c51109029e10a80a58026001a050c7c3261615ca036c08b103e1df48af88f50efa457c3ad888500da22ac3178217014101b60528635087a1a3c3be915f0fc61edc394806d00e201d403780a310b644b4473910f1d0609148aa88ea814b1df48af8885000e1edc394807100de551445580a310b644b401388e68147079c25688e3230e0912050c06f00e6) (ReplayFast.packedGroup 6 0x10c0288b0917ae2e0c02e808b86fe2edc316800680bb01445eb8b0917060d5c5e795d51c6e2ad405682cb051a23b42de8ea080a3014419e804316a2017436a808b1776079c3fe8f4b13a62f140ea81068117010caea862d07224aa45e9910f2ade18a202ec051067a010c5a895d5170e01745dd862d07221afc5e987712ade07da02ecb51015a079c37f89d280a30cf4045862d015a014402e81e716f613cc5a2405d867a022c05680510c5a025c001805c812f17840928097252d04960218b7b166a26dc2858b7f03aa0dfc5be40978b2e17841aa8ce5168a4afc285879121922d2202ec04300ba4a5c1aa8245029e2d1202ec0431702053c5bd4051812e010c19e92f7011618b402e8051024a1fbc88789c717662d140ea8bb0824b2ed41c28245139a15a40ea80aa80bb025c19e834700864bdc36a808b015a18b42f08597024a3d2cacd82eb168a017412591b101123e540d9834f05a20cb40ad8320824b165c04b833d068e010c97b86d5015a1784092856904da2d24044824d03661d9c19692e11e160da474f834f046509b602180350a2a18d43408575120e3fc442087690fae1f8c1268b47111626a2126c469204d049604b8043006a145419e8347011618b431a86810bc20bac4e3826d1766092c8704097808600d428a86d5067a022c316801f0e3e23541b98bb504da2ecc9fd8bb081170cf4021824d015a183c01a8515068e1b5409286350d02575404588352006266466d871b065a1ab42ce8cd3036640ec04b408b8086093405680350a2a1b5409286352baa007c46a837304da4aa40458113176109b65a48cc51d71093631a86811bce049419e95d51062009c126835528262d1a126c043166a4aac16b4125849a18d419e8043015a183c092956f06ce009c1364367815a20c42c281b284db57543e1880d0cae0b2caf192a916690496056860f049a18d45c082cb024a0912126c043006a09b41268043006a145436a8397003e2f1c12284b106cd0e5eaea89cd13560912136c043067a02b430783470daa00d431a86810bc21fbc887956f121211a40908ee904da266419681b2870b2ed42af8bc6867b0cf41c282c72baa02b430780f2870b0cf455c80ad252e0d54547433d867a010c01a80ad0a5a010c307881115720e1419681b301122a3a1c2c043006a145436a95d5155e044c6248ab3070a4b1c8ed83c51562007c4c381d91af21d24556438582261f7c3b885ea867b2a745c389bf015909b611181a30d5a37a20e0c2c72a3d06d69b091b3108d01c634a95b8808701c402181b500ea070440f41f3a3da276c13641c1abaa47fa0b7c21702dd06d60388043239606d455c867b03820854730828323f62abc48d8fc11561070603881b5008601d440f8769003a07ca0dac071008601d440f8769036a46bc10a80131cc2079c5e28b512a6a274a0dac04300e2059e1378075103a3c2c40f87692396000ca378167042a086c1c2416784de472c2ee801323f6223445b404380e2059c0d981b5240a19fc34b88290f360ddc4189029008506d610a8ccb0159059e02180710366186439d81b503822a74adc833d042a042c0098e61205614840b341c180e256e410a80130bba39840e08f2d155d07061e280711cc22074785881f0fae1df48e583470fde079c24585c11ff6092c59f94ab13523ecc5a341b58c5e57548f440079f92001a038c1b513a21e2c0388b852baa07041a58b4f2346201a0e0cab7038206d44e8878b1f4e2d3a0e0c217008506d60388b852baa2d3c5ec91b328c22ee45a78bd900e22e148d180ad220a40a410a879322e21da4a9a8bc280e30e6c4e881c1156e01c45e181150c5e4aa45a74071969e070455b862f00e22d3c0e08ab7073627445dc80ad29521fc40da41c1969e07045e8839b13a257548878bc32a6a3e048c487ef177107060e08bd8872318b4863807283830e6c4e881c1178604545a7859b25522f2c1cb862d0976164c8ad8bb883832d3c0138b0b0b2e0e6c4e895d506822f2c0e083910aba3bcc5dc887b2b8210721cdcb4f015a12b41cd8bd10f163e9caea821503ce01cc5dc439b85322ada1c8cb4f13a20e441cbc4bb0c5a2ee4aad8cc7260a10621c8c2e52baa357a18ec31d17ad0e3e2b884af0a750e1e85d8244870b0bcc1708b2886eb16841ba90de863301d440f8769003a004c10a831904c50df610a87ca86f32c643e68a8286eb123c1e6436f822a50aa1b3c6bb1f4e483c8de41c18c5a07021b1d13b015902f66c980bd186a365a1afd09d215a175a193d05503c9067e0cd924d033d0c961a481eb1efe0234926838e8633408c7fa430d8c5a098a17ec07523710b4601394df0add00f6811803c855f148c28b8bfc81af4ad462d847306ae0b8c3cd87710de20dec1be93291ee6034c0d480d685230b4416b8b9900ea207c3b48167002608548118b3882cf0abc0f389bb05a20a445cb82d71732096c51b8f19003a23fc5cd8b390b16059c10a91fa85cf1aa43558d3e85af0abc1488b9705a223fc16b862d17123c6430f90f92a0e3c3216bc291172e2ce49468fa6855f2a841578a3685230a4431a8b9a855f0a6459c4291946e2ce416b8b99055e0b945cd86b7052255bcaf182f516fa1db43768ee30006053c5c4429181aa022c5c481e705222df2157caa1167228dc30791ed055e203216bcb391736))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4007812500ea207c3b481070d6e20844f3918917ca09144bb95350216162407740c1a39612cc0604099801e049408386b700e2001c29180af013205d49918167131905d6083816715890266038800f024a01d441387fb004e02644c6416b82a61fda007c071065a06dc0b58121006a14544478d5902ea003cb2f963d09dd05d600389e709321e74ab88c6a801f31ac7f1866b001d05aeb018070824b04945b591cd019627ac08790270ee251843f78be8824b2dac06589eb00e2009c09241619346089a092cbfd2a6a1dbc38d8115181e05ac43240cb820e29ac568862f112e3e04a548b6a80e3032c0388b25024a2b443178a6b26e63e0444b8106824b041c0658071024a2fa43168b2505c627ac35b88971f02058408a8bfd05e60854887817482c3032c038812517d218b435b93bb164904960658071164a27ac0b081070d0604920b0c10b022a16245fe4125819601c459282e316d60d74092824b0c4e18cc93c82f4824b0d747ca4071824a01c41a38107029e19ec0b0821502350586817881f0efa1da42ee8ffb000e092c2948161167e255a0b0c99f0d4a2c62092c071020e19ec35b814f024a53742b4858907aa57047c1810b09c214540adc22525fd053e30b8006824b004c10a90390c5a56e45884071824a18bc03881070cf61adc3e1881f000e185c936851d2bfa2c62092c07127722b12038c107024a001c33d86b70c2e01c45918a850a464eb2092c0070c2e0494038899e824b041c0a78a851e0618bc30b86b700260494588414f8c2e01c2092c2150926141a065c0350a5e001c01a85150a5a041c06589e7164603543ab941d05c61db43b78f7510021f741e284cb0cd2299c87c861b024a3032065c107006a14b400380350a2a056c065899f13ba5074171811302a606143b78803078a1f7426590f90cd2053c4f4415b92fa001c01a85150195053e30a81258c6a17a2065c757060e1c5c3b4815323e62c62056c35d060502ae4d78d1f13cd025e4d1834c806f19ec41692850b161bac31c803704ba1c1a028c403000d010e5f089d91a8a2d62003c043000e06dc04b80ab00a22e0c0568355169902b60288b83015a2f0405580070086032c5848113024a273c2b38b4d20c23e546e190270286072c3b4879306f64aa4130852f11022ad41a593f2824b01444338b4c819701445c180ab01964d944e740cb81561a0c02880ad1782010c00386d30ace2d34089941d1b861d9c0e58f0b0a5e1cca056c0430d12010c00386d30a62563c304856300a22484aea80ad059620442a48ab50c5a1bec5db40ab800e014402195370c3e2f5a04bc007075e010a003c097000e014402180ab0196580c5c140cb8156025c02180072c6a40b430f90f911f2013c73a40ab80a2032c5a680ab2baa02b41659409012e010c30f8ca721f2001c316862f2396073c55640cb815a032c10a8097000e01440218217205a009c55a40cb815a408c3b4879301560b2c9db40ab808601445e7809721f240b41ea8215176a18b47d38244812f025c02880ab17822f240fc8113039a2d32055c007008640b405580cb2212010c81696350d16187c87c80ad22d60b648e994d305265782065c043205a001cb1a80ab28de446482286c30d8243e4027861f012e086c6e3916b1cd63c344888675215a0d7c2ff8673035e0c6c89e81990a8902ae02180ab2c8e1b0c3608007205a405487c804f0c3e58d4345946f2232032c98290e723920a4c0a28e2112920b644b640cb85da39e46e381e88157010c816800721f2013c30f96350d1602ac73c830b00060d7c6e38e1e8157013c8b1822d2335025e06580970156010c0038561272a43e4816861f0b6a0fa204bc0ab000e010c04b80cb069649fc354804321f2079c1e590ad22ea428418993a6819702ac0218007012e0cb409081f508d241c487c926118c102ae0218007012e02b41968051179e2f045c181f903c2054c9604097800e014402195d501561b54b1a801f17822d3405689cf05ca0a647c48ab50c5a025a055c043000e575405590f9205a187c82291ef078a013c3608515272a16d425193b31ede45d4893821f02c2598431590150ae209dc13f8df503960a246848cf10ca2482a055c051179e2f045c180ad0156273c08980512baa20fc55a81e7176e18b4a0940ab80a22f5c08a81dd1b862d3204bcf4b176d001e02180970daa001c816861f19a60f2c87c8fbf215a08541e281b3015a00d428a95d50f521e3c5578f4b2baa010c04b86d5000e187c66981b3015a1ea41e590f91f7e42b40558bbd155e079c5a389951391025e04b8b81019626dc5788b87000e010c343902d042a2cd41a08b7f09764c147a98b3505e23e9c082862d2ab62dea065c09715e2001c02195d5205a0854892862f0c5a2a740f38b7a812f025c0038bd30196274c0928097161a0b8c00380432baa487c81641258c5a125c0f38bba81972c34171837700860774816821510621daa04bc1b3000e02b434180430d0e0b2c06586330117187c167405d898e19149a74007808601445848bd700ba1b545c1808b00861b540288bd716122e0c1ab95d51c6e2ad4003862d176e079c05682cb051901760218051179e2c24aea805d006a14b40568bc105c61ea455a809723be2f2204bc34700a2010c01a85152baa3d2c93f833b176e273c31692fc80bb) (ReplayFast.packedGroup 6 0x11425180072792046e8b58d08808b0d2436a8f1d03a60ab4ab780dd0089027604d809d173e001c0418a390c2a046c0a88b9d0a4a053416b81130932054c38b87af0fee04fc207840d0b4204a41e283df0ae244842eb414d8136240c041814d001d05460a8809b12063c120a8c0830da6003c2b3809b000e027416b81130a3e14bc83f88810c9e31da08dc09b0106046c6248b9c8237041c04d8a39013a2e7c4818083001e046c0a6c07f26f9046e04d80830d6e001c30a800f05ae06ec55181e717163b8c7738582813b020c04d809d05ae001c51c861b0c3e1a2c0ae409d8136020c0038a390c36187c345800f194e563c25193c9173a30f40dd8d39154602061a580808137027404d40d78c1a001a065c525000d026e041800f01961b4c38f808301961b4c007856701ae041c542809b158a5074297811a8137020c369800f0a62026a077c355100d035e1bb8083013a035c00381070d6e03bc0aa82d9140a186c0a68ac50a3e45b40b981111579053645a8f0481df035c041956f001d035e04e80cb8196001c00781e701ae2f9408386b714ce0b2c30d916c81af003c03b800f03ce041ca2880070d6e078429291431af21fdc0a98bda8197001c567837702aa03ba04ec09d000e18bc16381070196186c35b86bf0f364edc53340cb820e1adc17b80cb020e0b1c35b825b06ee0b6406b8ec08197041c35b80830c12187c00380cb01af0d5412281bb1455032e31782c72806358424c86351819027604181070d6e0274304861f019629a431a92b881970b1c10b82490e961d443ad881703e50276a9b8082806f0d5401b929c8107020c065809d029a286451c867f10b2210c08383610c064ad406b8649236d0536065809d0106053457b873b103e1da404180cb001e4dcc55181e7002608540a8414d820e0b2c0658619013a40bc414879b20962b9c1659643019502760a6809c82a3020c8118b3a829b032c03a881f0ed2003c0f38013042a05348118a2a829b003c0f380cb0026085403a881f0ed20bcc81186670cc6514c5aa409d819601d4414879b104a1d3c00e808302aa472c04e8aa3140a0dec1a7814d02a208542ee85d9076a387c3478e5729c505461248a04829b032c03a88250e9e00740098215049102760658075104a1bb440f875b003a053404e837d00250276065807510521e6c0418155029a0dec1a7809c829b020c065816f147102768e58075104a1bb440f875b003a1f2c8f082150c6617741da86271c3e1a3c62294e2810702740418a950196001c08386172c9104f60f2919d0852440204ec00f095a020c0658107013a182490283cb042a3f4482a838d03ca43f4598409da396020c06581070d6e40bc2c5881f042a1f5c0098e610bba17641419013000e0f143108529027a09ec5428ac50432311a041c0cb001e079c009821504b6041c33d8165095a0534817881f104a207441387b70dda3c2c3fd81510b1623a45aa82450c5a195424a809d0e4218dc3198639059a18942088007087e093c1e480830af21bdc12041518196041c2c58a2a829b003c06581e70026085430c8a53168628aa09ed02f103e1df41ce40cb827a2fa43168a6b16d64734065800f027a2fa41c88c0f28922e843268106827b2dac0a685d70c12177410a8007001e079c568813d06921d5460784990c5e29ac162942d204504f600781e7029a177410a8ad1027a041a0a6c007001e079c5688107078a0f545b5814d02a212b49de813c82a32ff431786b7181e126415788351d5242e48de91b5232e3fdc3da81a90c720b2412f840a829b186c535413d97420b1c4a741258926001a08dc3570ece1da478587930fce316a055c6b7103e207441487c31e161e6cb208f4c80e3053c186400f800e046c055800f00e22e840eb810f024a08542df82f8824b02ac038811b021e04948b88be90c5a4aa45b540718236043c092852900e2165c4af869525fd049608d80710b2e04941e2813d12be14a408391492a56207c3eb8fb316b904f609283c502361d5c055800f1742104c5fe81d723ae054c6a28fb305c60ba438b87df027a1cc40b881ab06520542092c11b0eae02ac00781251742104c5fe81d70063054c01841258a52046c3ab80710b2e257c0ad411b815627ac294811b1ab248f44ee411b80e2165c05589eb12be14a434c881f0ed240940de810b029a47cc4cf40ab80e2312408d812513d2003c4de80ab065e25f418882cb024235644ee81070a3e18d46f88f391c39049605580710da6591a08dc07102361b4c092833302f9049603890250237048408780ab00e21b4c08d8a5d0a3e30bc6ae862f0c5a28141a18a528237048408780ab00e21b4c007811b0a3e0a4437f8b5c823731dc7f1806700d219ac83f873d002e02c440440ab8a5e01c204cd46f028901c6007807104fa0262038c09900e226bc0838355015627ac4be9105252e085481689e88157026403880ab020d03be292816c80e3041c0388a2b000e0b2c24c852520d902660078245173a279c083807186aa219a007c071001e049403a810710421adc04c80ef023658fc567411b81de003c09281070d6e01c403a8821003a046c00982150b162d5418b8a94823701c48e581e301de003c0928071003a09c43178a9505ca05da077c00f024a03bc3f78013042a041c33d8071003a443c08d40ef8132)) (q (ReplayFast.packedGroup 6 0xf472b853321e500f6083817d28de0a5c3ea84ab01be00ac4b4812d034212240078215000e14a403a881f0ed21a4c19c8325118e38bc01e417f9fa247ea0bec3c3018104b63499571000e14a4024402ba3962da468e85d513ad005e0148017005604b20bbc9b526462d9207ad1d31fa2246a057cfd10ea501c60138062806f01c407a80af02ee00dc33d82ff0c2100de01b8985264629920bbc03712e64c8c51440f581ea00da057c037015e03d62918006815f03d46e681e7006e001c30b80af0d36283440e885f1e16464400740f58026085401b807101ea14645148b4314a103d6009821501ea0074891862d1ae6285207ac69b103e1da48118a27146218b4654407181ea004c10a806300ea207c3b4902300e2289a07ac03707aa21d400385dd0a46425a050d563001d00de01b80a100ea207c3b480f512fe043c4bb40f5806e028407a80271e061d1c95d827081eb03d40508075103e1da43eb82f9204e08545148175a4124c1a07ac2ff006f05d425680f503ce028403a8821003a05dc0078e0f14b628d401b8a2682ef03d40ba81e70026087410d8f9b0a0503d66e680a100ea2084372862f13fa28344fd80f482eb29cc35b80a100ea207c3b4824520460854009800703ce14a413d8a0681431cfc00380a10c2e085417995b90ee23104510401f803e003a0b8c551001d05be385800e82db0b041a941638032006c12c81e482bb0bec5798b5a82b70f1c0034157a5522d8a048c09129ed05564fb800e82a33484003414d8dce174a036d023204e0854036413f85ca2de208cc691293e19da083c0070a52001c30b80630142085434d881f0ed2408c0838d7315c9041e34d881f022620e497f40ab8c963442031c0a1202a001c29480070142185c03182150d36207c3b48d732246408c729406380c6028434983d50bae18840558ef31ec21622055c29707aa12dc88480ab1e0604fa051c21f0c42082c982406380c60284349800700ee028c25684a30232175408382090416405419a94990c4e3d544b3847d0bed046603180a3095a128c2b580a10d26001c1808529066a0462051c07700c615ac0508693000e0cdc05184a3029a0c042948119823249144298d0b1516082c178414d89460cdc00383d30baa041c104820b202a526431381e51cb23d542408f5a820f0f6c10f40a380ee028469d83db043e02842ea8693066e0824103901505b2053c31395e11d7618cc832882d0451018e1ea856b01421a4c61c833501423c0c1ea8a0f03ce21d42b58007221225a40518fd1001e02ac42981a1235246640cf834900c502aea6e8f5b096615ea031c2d901420854003885310aa33c424484ab233214541148e2f0166018cadc8a868143041c00780130bba0f1473080ab03ce4814003811f029a20840508151150618bc44b41518142481473080070bba0f14083800f023e053440e8f0b103e1da405581510a52217c06a41518cf6004c73085dd0ada481425682a9256a0d5c62d8633226e15c431281cb088a11342e79359082d02869028e61000e17741e28107001e047c00980ab03ce028491981631641053681786e10d2d047e28e86ef23a1041e00985d90eca108405581e70566084425d92d929063282050c6bd0cbe1a5c40f80a11a4902ae0099205239617742ec8e6105060f141e880ab0d6e1ae435e865f001e1a5c96c814d103e209431980a10dda4e7432b40aba40a39842ee83c50156041c34d881f10421df43eb8151001e21241bc867f275a047c56641518bb2004c4ac850a823f262c08f8a928157001c29480071cc2481400991cb0bb20a0c2ee83d1029a1a6c40f87d7078a003c42486930156054412580d505161fbc198836d24263402055d2050d36207c3eb800f10921df4009815101aa1fbc1549213015651520a8c69b104a1ecc3de414d8a161d9496c82550bda00bc57d8afd020a556a0a0c55f001d04fe003833510aa10b462b41078a52001a04ec68b0d61026e2939612810741946804045800e128c856923e801f027404d8141173e011457b800f020e32440d18a38801f003c04186ad020f027404d8141173e011457b800702ae28e2007c09d008a0cbc00791c10105003e003809d0136020c0a08b9f0c1a04fc5ce85250932003c36086c3020e18d40a6901d1a1505363548ef71df50506003809b013a04fc5ce852501060504b2391ef205a405451c861b05cd0506041800f008a027404d852d02d240b40f3821515462cec3178fa6827f020c04e80452255027604e800702820f1c0a88083006a14540a6813f1409053604e800702820f1c0a6414182a2020c01a852d008a001c58c8ac505c6050452e4151810600d4296809d001e0d24022800702aa0f141e38b1921f2297407f815117f5055604180350a5a02742158515008a001c0b4814d14ba29a496387db0dda3b8c083415183461ab40ab414d800e02740a68491010600d428a862d0c36103c3d787b50f6e20542bf843a829b053404180350a5a027428a8045000e2c8c06a82e302260f1c8eb414d836e020a09fc045000e044c0c28d4305c641e204ec083006a14bc041800f06e60272094c853000d02765aa86bb000e2f940418035013a514425180451622294c30d81bb157a24240b4823517ce068c11186ad1d4902760bf8082808b003c041809d06921b5478e832d083e) (q (ReplayFast.packedGroup 6 0x343a17ecd0f1dc201ac070852b1dca172c71982e90a0a3b6217bc28d02820acc14a8171005255d217ac27702e1001e207800685e30fdc00342ed87fe001a175c48d000d0ba61fe800685cf126c00342db8812001a16bc401000d0b4630a8006859f0fec00342cd8a3e001a164c499000d0ae61fc8006855f145c00342ad8c36001a154c5350b29057e29a815e853b14d47e3400f8aa6003a14bc555001d0a562ab800e85271564007428d8842003a145c427001d05660ac800e850f150c00742858b22003a141c593001d0a06260800e84ff130c007427d8ac2003a13dc55d001d09e62ad800e84ef12ec00742718d1a369a137c1211855040e177810280eb15c403a426d81de01ea0bfc10702fe0d7405f42658de6001a131c405000d0986248800684bf068c09e81bb068203d20abc79308d9004e0098156827f004c09f40438026010a127c0130e0106b600981ac849b004c90842418026119a119c0130529087600982648433004c900420d80263bf2105c0132585081e00989a4840b004c50541fd80260ec20fcc013213107de00987ac83d3004ca6241e58026553a0f1c013294d074e0098b40839f004c5d341c780262f820ddc013162906ce0098ac0835f004c5c741ab80262fba0d4c0131305068e00989d8833f004c4f84185802626420bfc013163d05f60098a7082f7004c53c417780262b2a0b3c01315ad058e0098aa882c3004c56e414f80262eba09ec01317ed04b60098b78823f004c60d41078026302a07ac01316b103760098a9881b3004c57640bf80262d8a049c0131511023600989c280f7004c4d94071802628ba036c01313f1018e0098a588093004c51f40478026298a01ec01313c500de372882f1f024034036401da8ce003a009c01300e2011a009c063277200f402381e70026085400e8037029e162c5b0807b048a12b49388049052101ee031801d029e0bf441286ed277200f402381e7002608542c58b53261e2d82031d3b9008e00f40f38013042a007401b861905fa207c3b4807728f101661658afe80930b2c3054047803a01249118215006e1ce417e881f104a1d6c3b486ed03e6011a024c049007a00748e5922325c2440418c856d202625a420d910900c60d2478f911900b2024c04690571222036478a80c31f8e27d47b34063803a1a4c03186210795018e00e92230632404c97091cb0d26244482a86271e2a0ae41404049807a007434980490036398484588d7027901268e580af1cc100f60248063004e00f2024c107006e001c30e801d0d26188402485d7050a0f14007811f00f501260248013042a007403d814f05fa207c3b49023048a05dc28c867b269501ee00e80490026085401b861905fa098c40f91eb24e1012600e86930c4200dc003861d007a00742eb85d9194e0f1410a850b05fa003c40f811f0ed251e40b3804880eb15d40504049a652408c1434047a652408c53d403d807a00dc30c801d05fa2094376881f0ed21d6c349922311ae08540f995ed05f100f601e867b0d6e00dc30c801d05fa2094376881f0eb6004c10a858b03e6514c548403d806e1864023803d002609e410a8262808f00dc30c801d05fa2094376881f0ed21d6c911821503e6264c87f8acc807b007434988d680570b141658aa6803b472c083868f28de0074009802b2b9e53fc33b94df1a3a45d40f292f920aa02fc0b1402b820e00741708075103e1da49868012803b041c00e8693007a00641ec826f0506011c10a81fb00560b8493a8074805700ac14b85650d1e472c33b807b00920efca91817b0f4a0374ad640bf8c7a08bc956407b89421a3c097850119c2548a024c4a123961a3c02495ad045e17d46b2849e8093472c7bd8627111213da01ec693020e007401582970aca472ca378037007a01242ee91fb1c3e311c017928b04ae03d403d8feb0a0217cc31287a507ca11144258f850b9501ee8e585dd1c3e043412b8565000e4d74311812d025e13fc8b5849f1e9245f405f807a825b1e941f28511038e0e0c1b84049805651bc8e585d500920bb448882271f4901268e585650056175461c946f007a1a3c33b915d0412561c31385ef009203d627d87a507ca03761c183388093054424f812f0e8a0f92015c56528de1a3c8e585d707963c6c0a28f0d1c3e311ca4c822d1bd6458c710844509fa1e948be8338803b472c083800700ea207c3f1946f0d1e007417d85e1005617642eb83cb00fe14a40248f1b028a3c3470f8c471236526482a81fd045a458c2578e21001e104471a8ead1d4e150414e871080931a3c02290e706160d7a015c1070056004c024821d063101260158013020e01240bf80f5064d012600982152396001c03a88270ff6207c3b4946f0d26009c10d8d1d118e14a45fa83f11f6a52da015c10728de00ac13780490bde0834a3791cb005e37741138a1e80930584312403d8be208b4618402b820e05f401580070a521a4c8b58048805700ac083800702fa14a4a378075103e1a3c01b8693067245ac2998caf1cae54fc01e8677095e04b42ee90f3078a516c87a94db073241ac16d80dd1e3e3f1c64e8204825b1a3c33b8e570baa05442f785010c4e5634ad6403d8d1e32bc0be91cb0a6619d470f842f07d64fd42ee85ef0c4e030c8ce402b820e001c0be8529052e51bc01b86930faa55c425580df0056) (ReplayFast.packedGroup 6 0x3748e5809300720874102894f042a17741c583d91c3e457201cc24b0c56106c313862f0bc21a0421a9297075a428c97094fd01a600e416082150dfa02546c7408d8c5a079c051813d023e51240d7819306aa092c85d81af0efa023202ec05d01220d1c8e580d90eaa03dc06a40d980ba024431681c70146068c13c81d501e90246317809080bb18bc02e8091841605dc0c280dd03aa09dc17b405da3960364048805d01ef067c079c245016f02dc0ea814081b318b409e81c7023e068c0d795350ed202363c98319209501768e5808f0122159402e807b011a01b406c85dd078a07dc6dc40d9842a07f44a740159f16086c12a801480bb3c648e580b7025a074c06c91a10c5601740178d1d1f1644a4725405d80ba483c07b40d9a39602dc2588f1904aa0474113805d042a17741e280f280bb017406c411d84aa472c05b8f19018200bc07b83c51842177207bc4b101e709ac06cd46f01b103061e88c2120d1023e2b28f19051a1de4312862b04aa02bc04792bd050200ba047c56504fe05640b88f49011e24ca05bcf192a6a07543b3828d201a18ac1258255222e050c057c327052a09fc0174091820e0a4401e80bf03c60b9402382cb205202443c981490efa0a34309945e80930a6402440a38c5a06aa03fc5e30bca344400082b71ffd01f668782ed1a1101de13b9304809b0ab4079404ba41e3fca013c1c7022a068a00ac28f089a18aa006c00d004e0cd40068015204a4b7c10684a31a1219ac7f1800d002a409496f820d094637ec61b804b1dc2009c7348133027238c476e8c5909ea13e4722819502de3b7c76a824f061614e41678e04809700340138335001a005402584b309ce0f6c81292df041a128c0338d088097003400a902525be083425180270096405407b404b809a012c2ee404d802a409496f800d035609ec2b5802704bd012e03e8609009601341e2800d002a09ec35c902525be0834316807702ae465c15e8e3c80ef01dc13d407d801a005413d856b204a4b7c0d1819f00ef1ae4039404d8bba0054362856b0d824b7c01383db23fa33fcae18fd90749012e00680150ad6409496f820d0946009c05b4015802a329c057804b1ed6003425993968097005400680af009612cc03b82c2802b0134783800d009a34ec10684a309660054057804b00fe028c770404d809a003405780270baa1374060811d218201f4a4d8302823b491407b40c1801a009c244820d1f0e0cdc1b681e905fa0b6c767404d815e10b400ac00d015e012c00a8027096601dc0018f6b009a0cd4982821d0c42035c2eb84dd05fa04da057d171015d02de19b81f5049a39a2057c0c1001a009c25980af1a7606f408e833501f64c1410e8621016d02be00680af00fe04dc26e85dc81830054006802722e2177426e80c1095a128c1068134818300340604137894608347188edd026e34248028e68826b0afc07bc3351a110306013836d066e07a49228d00816f035c17e40afa2e2003405b95cf085e02bc01380f70bba137405b868d0d86003406081811fc2434c49f830502de22bc18340c19f3e3d8405bc00d076902be00a85dd07aa0f6c026c027210e03dc62c8fe1023a02c4026407f804e003419a404d80ee48ea00ac4df0bba005402580f709b6137c2599264802b003426d84df0bae17742b4827b0ac612cc310868d2c5e09c428691a5193622bc1f98183016e0aa413d878c801b0034344852d004e12cc00a804d127e498c79783d3018a3f84a8b40158a5a00d4013832f0e450036344852d006a009cb23861f026a1b0c369883d24a2175c2ec80150019009e013852d00fe187c44081c926fa45fc928811c80ff009c29680350d2212cca9b86af107a1b04361951326c635bc00a807e804f02bc1ed801b0d22009c25980c10b32175c69393530c4209ec72b8e07115e151a161c0a3194d02be01391cb015e16620e7c2c91535055e18081aa828f01ec08a80be827f437c29f81490079047e31680f481df03541c881c680430084316856d004204fc07a82e5027a06bc1aa820b0326092c85d940b0efa055a010c0ef0ace09f435c813f028e008416181ce804309f42b386b9027e03bc0a38021023e0914161c2af2319047e35c83550722047a010c6b90d7e1e6c362802106f604b40bd82c3100e05820a3c56b027e09f405f8291020e0d5401040ef84fa1ae435f879b105e40342b680f5035e04f47d382e50d8a517c82580ef04ba06ca010c6b9105e3c2c3678661004104fe2b3827d0d7204fc2ba856d03560914316882f201a073c1aa86c5070e3c9c4038fa704ba059a09fc56d027a18b42b3827d027e053c2b6813d0d72485c10a817b0bb20c9418b40218042051c36843398d720abc2c04333855a049432e43318592059a194c68d2c4d0c9e140828b0529003e13b800f05060a144ad4325892a047a18cc1af0596018a183c4a3041a0c1c76d43178c1237b213cc279248d0c4e3178160861b1efc256830c86230e941a395ed058a33f2186c1b703ed0c2e08781a284cf367c75a82671d090c1e76f85391c890c0e46a8336860348d40b342d7a87e49a425540fd81ae0ab450e407d9f9a342c7e682fd2396158c16b8d0508ee0edc7978f5b204a06f425983011a96141407e807d074e05c46838c59193d0c0625981bd204a16dc2e38db7074e03f217ec2fd1f9a)))) (q (q (ReplayFast.packedGroup 6 0xd2436a83a900aa0194684800706921b541d4807d00aa085415e92c90c1216a411e4055800e01f41a486d50746003401a808500aa3dbcb05806d03860c7c0984055800e0214a2486d5001a4b2401a83490752023403e84a307460aac0b28377025213c404892d500e61b6c933800100aa128c6868d091a220a8c6588251080d02460038035094604a427c806c811b02a4042c0070daa0d241d183a900fa0aac00690b50bba4ecc7bd8f1480fb0dcc003407b836e001a038c00d1fc6491400890150cd655c40548d8704ce01c4af64077a34a16ca039c00d27a901c600383490daa3f8c0c58011202a4074930957100ce01a4628827d1c7a006400d80b51c0e3dec3154049800e00d4356852f0946113c024406d800e1b54a7c80110245018e1568d3880bb40545b4404d85924a6a024c007001a1b541c18c7d113e0e4c024804d055a0c42026c00d02420124025c2ad18f50126003800d006a4bdc44f83930242145417f804b05ca01244bd924f23ad012635d8049140e1e8c4bb404b801a0bfc090824512e601260ec8c60808f4e442514043859e34aa01ec07d1a0900c608980308073344c68a82b91a31009e03e8ed88043029c1484015824a37b2009c2c90339001e00680150026051c00a8013000e01ec05f8437040e012a00ec2ad09d50056009800703ee4aa2009c013004e004c00a8207003a51240f3811301dd004e00e80152892001c95482450026081c28d921a802b008401c801d061a0054013c113017d00560138207000e0a647d3817702ce08541c885dd043252441e293470029009e1038007008e05f40388fa7042a01cc10c801505920ce2010c207000e06b200ec021003a079400392a903a500760108007003a081c35f8771011900760038021004e085401e85dd078a10dc00e8240807b00840038207007a01b4001826c807b001c10386bf0ee2009c08a88350fba05d201bc6bf0ee2408c8928036804f02fc35d81070522008401e8007093900860138007004200e60b0812d053205ea010c1f9025a4aa4085814f0696008410386bf0f360e040e58199028632e41258192804f00e435b8007004e03740bb82e50d7e3dc47d3879b0f0a045c0214027804e001c02480bf02b6232a024c0210696009c024835504d1009e0248039004e00840e380f503660d541a584d103962bbc3c9902900c5012600382912556074a01cc0390092074a01cc0070d6e009c1638f2706aa03d435b8007058e3c9c1aa87c3101a0ccc03840278072001c6de87932556009a021c16302da517c3268706804f009c01c810705223e8c0bb40278072001c013403983ce074c06e82c7040e01340384037834e20643af8ff31e2e09d408b829f019a02141b287870de9009e35d8036803b085c0d44015851a028431582b300ee2a7a003c039000e165c5bb40078072165c3168015038e04f40038575003a0f1410693d2803b18b409e85750bba085407a862d039a408c08b87670ede3e343ee87fb06ea2122003c62d002a04f40e3805d0072165c31791cb0122001c2ee8215023e0b9481187670ede1dcc3fd820d0b42169c2bb85790086347400e946f0346025401381bb03b6080c92180ac80870a2c50f86250c560fc41f79622800f005404880390b2e001c049820d0085024e13b862d027a00e42cb83b9076e0a4ca5b811f028602940dd4043878a024400a805d239618b40498d1d003a010a049c007002a017404880390b2e1764049811f04ee18b409e862502e20a4cb0d827d0286174405291830375024e00184a322520a3c31185331df1001e1e2862d002a09dc048813d0072165c31a86410c86204c10e824b023e4c1425182e101261b2419f877f0f62001a049c5331de902462b8801500ba00e42cb91cb0c5a000c142828301220a1c14590ed0d8e1b6449280930496094c08f80c91aea04f404ac02700863e541e2835d0bba09cc0dd4093827a1d8c10a8d1d28de047c81181bb119e1d9a048c2770ae218b400a813d038e00e42cb86250c562a7c08f863304964c1410682e10b421fdc3fa877d1e160d14365814324860a5413e8026802b01748e58f19002a02440a0828d0c4a18ac05780c1005e09fc08281710cee121c194409180ba079c01c8091012602fc0a38f770259024e02e81e70072024c051877f0f061fa409f857501b21f647c0805d03ce00f404a884881b305243b081068147017400a81e71e32028c11380d9007a23c4a37817e81b3017401c80910126079c258915700da07141b740a380720244049805d03ce18ac1259117029200f4258915700d9024e048805d03ce00e4208862b0496024c3c1876f222e052429c803d27a602561e285dd042a0232049c4110c56092c04880390fba1fec2d085750a7214dc88b877f1f0201740f3808d042a17741e284c9020d02461648038811b408c0a382f8802b000c00a405d8072165c31794910c5e0374172808d076a085417987671e16087401c820b06264404340863500ba3fc4146859d120d02363178177041600e42cb831329220cc4046828d056618ac03bc21100ed02362ba84b122ae4f4c20883c52202177202ec075253500e6317805d02ca02340b384ad0c5e058c06e831300721df43c98205209500e631782330626058c06e90bb0496204c01c820526f500e6189824b102618bc11981630416) (q (ReplayFast.packedGroup 6 0x1ce00f8291003e001c165856702360ab403980c903960b640549568817f007c14886b7017e02ba064d56f000d030600f832e817f0ab46f640af804225ea01ac01f01960a440f0805b22861ffc3cd92bf006902b600f90f081531ab476340a5800e007c0528cf92ade0b62053d537000d029600385670da614bc83f40038006007c11580fe8147121431f40a18c3e001a04dc3f5001a4b5204acdcf000e1a848d24093859a032c06a4091855a343a047c0070a2a32f4132407b80f6017e00f80930122017c5398a411152023c52d80b71461024e003801f0d12024408a8165098a290402f8a73141a08a416c80f9072a30a2048c9851b9a017c539809103ce28c41c88a5a8123017c5398a0d0c5e504a047c2af02b609847d98f9d1f59017e03d805f14b6056c04281250c5a022c208843b0f92373441a408b800e1b4cb2386250ef22a7c7ff81f0810b14bc003405f800e14bc00f80070da6159422f8a412c8e29dc06b808b141a08a416c901322b2017c0e58c892ad21734244940320ca413c27f811880bf007c003808b141a18bc11486d32c8e29dc06b8a410aca41f41c0805f09121e4c31985c9010a1f8c312857107aa104414690df14c9022e00f800711522904ab78985011e133c51840858aca07ec22b8fe312ce054203dc00d14c901ce16582ad20f901c606a8079059a475a031c00d006f018c0b280d500e201cc1e293af02b6079c56c80370d76091201bc01f17520b1c35f8e370f3647e4112803680e7018c03888cb01a901c6317862d15b2079c5f8406393e60034010806312c618bc3168ad901e62fc2031c1152552091200ac2ad0c5a005202ad335257d012e003804b18d61ab463b4021803e001c02a806305f60a4416582ad0042187c03880730a5e312403d812505ce0bac04292bf0f261e543b487190e9a45ac123824904420a8410a808b17c60d6cadf810f047e04ea045c01f000e1224369861f1b3a159483490cf1e760534ae4817301130ba42214085803e075c148407b803e001c14882cb055a008430f807300e2075c003801f0092312429786d3069e0a4416582ad0042187c95f907d0f261e5c31687e30dda196c319862525c210444b39195023213fc25784490a7615943648be280e7007c14882cb01aa0b24065906c8043001c00f953701aa00840fa82c91cca2b7c73d4071803e01c414890290f2e1bb43c987e3055a0b2c09080730cb618cc7d886250c4e259c972807b004207d46e48adf2332313203dc01f000e0ac4297874506e101ce00f80070d12122416480d50a5e312402484d9061e0c24b1387d30cee10441c7851080e3007c003829120521e5c37682cb024201c4369852f2c8e2204039866b2ae23f8c8b28d8280e7001c00f8291059601c4369852f2c8e312415692e100e6122426c962712ce465408c8151025e13fc949844b03bd01ce090865b1f6231b2038c01f01aa00840fa82c91cde2b7c72d406380aa018c038801f26ca0a42038c007003e0a4403880d505a62c7489a929680e3007c35b82ad05220b2c0ee853d059257ec3cc8b0f0ff601d42d240639642007c14882cb1999015600f800700aa0a444498a1705fe075c03186d314ca14bcb238a61006a10d2031c01f000e048414881d700c603540fa82c90196309c45d8dc91b9641b407c814309461ab4acf81090289018e003801f1892479202aca65003e001c148805501aa1b4c297964714c206d45144055803e0a441ab82fb03ba489421a87911e164ad431980070d12001c0458a608093001c00f8154806b007c5758290803f001c02486d506923c74038806300e6003400f803517be2f8c0448b52806b001c024803500aa1ab436a8073001a01ec06a85d9042a0d2478e80710c5a12547d38b61000e00d402a86ad065a026c03180490daa0d2478e807b0c1e088c16a401f800e012401a86d5003e0d2478e807100e6003403d80d50a2a29445308a65092a3ae2031c00700e6003403d80d500aa012436a83491e3a0cb45878495142e01c400f8b1d0d72183c0ce808515050126003809100aa0034039807b01aa00d435682c90bbe018c02485d68123001c039800d00f6035402a832d006a145417f8a1712f647cc3b787fb039d0216003807b00aa00d435684a30102018a039c113000e015401a86ad0a2a176499e85d680e3001c02a832d001a05a202ac091000e01540068629061a01e4042925b006a1454164804d0ae201c40398d08812301540068121010a01a663592612ae201a40338df71bf602d400d82f107ea37e2046cc49000d01ce0398007006a170c02a8f5e80e7001c6248007094601cc222808d216a589a046c00700aa128c039844f25ee0d62039c0070946015436a807301ca12ac0638091011a0ea2048c34719ed023607284a31e7a3c648c7407380e6021685a800680e7001c04280730daa362c05980eb0752033c2ee40858342128c02a844702823f5c0af8d4d196d01ce0d084a300aa114c8cc80df1e7e43dc65b829680ab001c02a81eb06921b540348f1d000e01cc006805503de072c01a85151a1200c406a807d892a4f42039c00700aa07bc36a8f1f094501b614e84bf20f5015600383490daa0ea403e805505be01cc251800700aa0d2436a83a900fa0b7c0368073869200348f8406d800e0d2436a83a900fa01540328179000e) (ReplayFast.packedGroup 6 0x128c08d406581c601947f181ac813b342c7f78438812f46c415b820e808f11dc4b3804680a3342c0288d0281130ba468540779a0a0ae4681406b9a1600a602882e91a063cbc68240258282053200cc2c90235000e001802d22b2009401180191e7a02840de81c72a0e041462f85d9042a043c09e40258046006479e802d0052009409d891100ee05142d9814118be19dc0358e21065602b40c64077803200b40128911000602840d9406b800600640168025122206ca001c02300323cf4016802502a24ecc0358097000604ec4888077028215944e585c9028a1754109815727620caa03bc019005a00940358097000624440118f3d02a201dc0828089013a175412b8212813b031c0618019005a0094488813b012e49f407a82630cee09dc15d82a92429025e09b80a10c090226035808924fa4e9c78a408980d601dc082801900463cf40a883c50baa022403d80590592021e0048113006901de0358019005a00a401295071a3a02840018911021901ae62f80a125c2000a02bc123004227944f09297015d000e01180191e7a043c043816d059a008c00c8f3d021e021c0c580032a0e317c08280568007008c00c806b1e7a043c04385d5000601da043cd171a320ba468a400382da0b344508231199e33b467d825d000605ba03bc5d5021e008c00c8f3d276601dc0a18097010e345a04bc10f0046006479e93b3078a025c68c802300323cf40c5816d0112042c15381050426079c1708f75024d025e08782e91a2a021e0c5808902160a9c08290cd1c9501de08d80391a1501ae01180191e7a0542011c0230032019a01cc2e91a09008e0358019005a009401c89110276021c05a8677016618fc011827700ee268c0824077805a02d431285dd1c0e113422280ec80d7021c05a80b30c7e01da01cc039010e02d4014802d01620fd409c806a807300340a080b5005a021c1fa8023012e02c40598109016a00b404383f501d6128448493b30072062c0b6816f013a056c1628cf4813b02740ba8b16812f36749d98150810f028409b8087026e05140a380971bd614041c483e4812f03040a3406b82623d92011c097005a02d406d80e91eb602ec36d83f500d6039c070800d0bf6029c2ec8f530a02085436180231cf2057cad6813d827a06bc66b819700ad06be03d82c9039a03fc9a78a1a827b34d40cb8cd70279065e0d782af02d904f60c58d16817700b405a809707ea028405d40fb8592018a05dc02d016a025c7ad83f518be180204bc0e101d2036c04b80fb04c604e405d814481f7025c0a38deb018102ee00686c102a217649d980bb08b5025e04b80a101d203840a8800d0baa006401293b3078a039c01681391eca04f4488867709fe03ec970808900f601d402cc059051104f60148196812f028405a80b301d203840a8800d0c7e4ecc0a08f1303da025a07dcd371a5e0ba469e4089922e022487940d18042278205dc151009e04e4068891d00ef08243134043801a002609e811b001201dc07b80bb00ee046c07b8009248a03ec0218d2281f7046c060807701ee002427685db223203ec924407780ee04f40de4077801201dc0e9924502a2003496a915883a7046c0d48009001a576a03bc11b001203dc08d800d035201da021c0431a7102eeb0580bb0bb104f6004800d023604f40a18076839f024c69a4059859a035200fc01f00b1073600f8aa48397007c16b415d803e578a015c01f0055027600f815c812f007c04b4083803e020a003c09d000d072600f8850838f001c00f82d282e705cc00341c5803e134a0dfc01f037d061e0c380068387007c7cb41bdac8e001a0ddc01f123106de00f8652836b007c11441b38fa6001a0d7c631000d06b600f88c8835707c400341a9803e33ca0d1c01f2745067e00f84e4833b007c83741999ec6001a0c9c01f1afd062e00f9064830b007c8314183a3de001a0c0c01f205505fe00f8ade82fb413c003417ba08a001a005c00b000d02e600f80b882f3007c34e4177803e0d420bac01f15e5049e00f812682e3007c546416f803e29f20b6c01f242505a600f95dc82cf007c9064165803e3ce20b1d02d000d058600f955c82bf007ca504159803e4b8a0abc01f228d055687c8006829f007c805414da382001a0a4c01f2129051e7a38006828b1abc00341438d52001a0a0c6d3000d04fe3518006827b1a7c003413b8d16001a09cc689000d04de3438006826b007c5c84133803e2e92096c01f1389048e00f8290823f007c5c6411d803e28d208cc01f12e9045e00f8370821f007c1b6410b803e0b72084c01f06d5041e00f81f4820b007c16c40ff803e28ea07cc01f147903de356800681eb1ad400340ef8d66001a072c01f13f9037600f8aaa81b3007c55340cf803e2bfa066c01f121d02fe00f8bac8153007c5d440a58d4e001a039c01f144501ae7a88006801331d4930800880c3001c03580b50c3e3cba004cc7500ce001c0528def00e6385c3ce8e0918ea3f8c00482b91c1a01846f28c2d0036010436d8dd51c3208ec002863500f502960088c7480e740cc6ea901518e900d600f800700e600d406a86d305221adc05485670c5e3c84acf80a48153007c00380af00421b4c14880150c5e27541a1898a80e7001c01a80d50a5e007c003803501aa02fc039811b19e6159c36996470d5e172453086091e65))) (q (ReplayFast.packedGroup 6 0xae17d800a8003061c000402982860002012c13f0001008e07b8000803b0b2c091401b82464dbc00bc8610245003e63b8c69059a064a005c0c100010016090825b000a002c08282c722d631a2005c123000a002c007821705f21dbc3ee8093269a19b400e400f801605a409180ff0a3600c2005c12300160464166805f0d6e18bc6ae400b800a085c17c876f0fba048c1668007a3b60122002c15d000a0bfc92d89bf0c51001612d8e6702c6000417f886b04b606a406091090142055473c86290f761adc6f58a8b028a0504826807880030234000400380422792000c0070002001409d80030142002c27c8604800f0004002800700160c84050801a80170004002822d0142000400291cb02c605541e58f0d0051001e00080170142001c00780010342046c01e85fb0015005e0008007001e02840c295e1001a008a003c01700020094003800500560c6c0028189000500ae002813b000613e430340078002005c01280a1000a001c2d7816707e20f2c6294025804a00ac002801708f604ec00184ab094606840db80df0ada1b1c08184170336373c14e828d08b900ae00086c302f5009600080a1002e0004012800502760c8c00140258002003c2fd803c8037001408b8149045e10c499b4017802e0014007800100060094003803d0d821b0c00d8f2b09f24cdc1778431034606fc00693f280370094007801b007900960508000803713b40014017813e068408b400f800240540b1400b80061454006812104de0b2406a80792436190c701400180164054006801718d600cc002801718d6000c17d800109f213c44b38c8b1a1a341c02980f1036204ac235870f001e436c0db809f1ffe33c465881a51a21003e00280030016005c0bc8001027613b47a9800f1a060bec63584f9191603c42788d0d036204ac38687b912ce341c20a811a801f00341db804f1e1a430a000c00b0036005c6358025094632c42b680011a061114228802f253d00060128cb1013e005c251894321de33c40698fff1a220a6c6828471001e002c8d58001029605641f6802b1a02069c371400f802e002c00d8025094606542b680df23323cfc65b809f001d006e09485d50079005e002800b001a005c88c400b80060014005916b1a0a006c0038d0f007a1b0436182cf004a128c03f8d03196207242288417007e066a00dd16b1992002c682904100060034052801b02424f5404a8129005a128c04f81a11e4609648778fff022e339c6788d111a020a94100825d01a611c40d39016803745ac0068c6b003600ce03c8fb1059234443a0811a803745ac635800d006600e40c08105003633c201cc0790946046c089807c806746c404b862680370414a3e81130385002e00184f109f200cc0058f2f000a0bec04d83f500360eac0338d0319163434635803b00a606c4078812b0e1a090c0ff8201000246c467340339992002c8a8402f800a04ec00184f5025e00cc17a806d0329009600180050372053a005c005018e07140054005804a000c0428005034242240984005804a000c27c8139005e00f4050956709f6040409880c3018a18fc002402fa27e0092016c0030252067c047402982aa003402240278fee4edc3289142804b02340168027004a286c05682e3014200a42eb83c500e100960138025005e05ea01bc00d024500be00186c10d86029480e8090805b009c04680030592046cab8817b014a072c0488082804f023401384a3023600bc00082b511424c4c01b4027811a00940168027143629bc06b807b01fe18d43e88a75098e208c503402d811a009400180270592046c0bf81cb005a027c11b8fff000200e40528f230316259400f8eae807302340bf916b1a1e009406b80fd03ce007c712402d8ada011a013c0250ada02348b58003021e00e411c88a1046e213c11a92270166031c680802d09560fd40b8816f05a202f401380a5031e1b1c0c894f88073079c08780030a2a04146808f4f02de0b140b9403782360b240bb8ecc805f049405682c912822fb2012c00d004900160878004805302846534025811a0094083802900f20b2408d95710a8900a615681211c0202840344025811a008e090810705fe05a46e2401f8056282416380f880333fbc8e98fd122120104011802e800b34040a58170800706640018c91030600149768002800b000c11792e080070534360808d000a000c028811b0306011c03b8d0a8007007c7f1800500ba0534360808d0e1200342ee80410006087a002d2610332023400f85d528fa009400c86b7015a046c2288b69000200a475b8e871b4206ec0028075009900a6006808d012500960cc8089004a00e4678961b0155009676b961b15f1007e046817f0236053400f819d030601aa00fc19d00c9006600f808d00c605fc00c401f830601ec00f80bf03320b2c75b80251d66259c6788fe30bce018422c831d0235009617482b902363ac47e68cf0803f0664051801f018e02cc03d8037013a00a408d80250955028e00f82b72c19007e976807b0002088c05180f50276007c23740a3814600de03d8fe3016a10e4304800d011a2da401b80b1036a0b24ac594d0816b423c08d808d01f5028e68580b51ffe028c01c811a816b01ec00082231a22052c678807b003e04ec0be80ef0d82192c08d80479e62011a058c1050d6e06d461940ad86c6) (q (ReplayFast.packedGroup 5 0xf2004c00d0012001c0028105036a008c0078acd02260b3400cc03f1be1003e00382170c5e003c3b682f30cce2062007c0050c121d7c37681f28013001c00c800d000a009401181050012044c007801b2bb6089200dc00d000a008c08282cd0012003c66793d52212474c3d04019800e0b440068019024618d435b92b91525006600684f30245004600c81650022350200ccec9062a05ca00bc2cb05924acc8a1400b801a0072004c0050046006488f4007801a001403d80090142001c0918a0314c21a0431a81c11451001e00680050142001c004807b0d6e0854012802302260b3400b862f02a6039450485dd0f26210431a95db004e3fc470e8a070ae207440d54009801a01ec004800b015e294409280350192128a005c00b00f6001408982cd0066054c31688410142295c9b08a2680170034091811d02260b34316803280130034003821501720014014842b03ce02bc0058009016e01ca005c00d03ce02bc166812105fe001403d86b70046006c0a98793004e002c0888c76803700340f380af002f044c1668032801725fc006889b01aa18b40798a54800f003403d86b7000e0014304800b0246280c317806e801701ec35b8007002e002c95d9410802f005c072400b800a001c03d800b0046006c08982f9005a1dbc50387dd059a022c8ed828c80371adc00bc62f2821002608c8f230239001e03d80090192003405782ff059a0be43b787dd000d0026006800903ce128c1b1808680130034002802305fe05a409081070126372a001c00d00050016053800d000a0024089812300f2078402086b7002e0b2c17f81e714a2032c6bc4017801a00140048113024601e40f080410d6e4dbc316801700760bfa00bc00d0082002408981230bb2085488295a703ce2d4a002c00d0012044c091807903c2010435b800b027604140028017003618bc96e8a030ada117c01580388083003400481130246299416580a700f24edc3c987690bb20854a3c4005801a0014af6402b801a1454049814102890026053800900560034091851b0bae17641e2821527e100ae006802a807f491401c403d83ae00c201cc2ad02e500b60f0851b005a3c940a9857104ee1c5c70895ee8013002400680a70057175c1e280588013003400486b703c200ac6bc8039276e4afc01381c3015e00ee0f38a50807307843cc87fb0592169a015c00d014e024a013d41302a6009a004c009014e01ec03181e1001a024c02a4009801a029c0158123019e02a428d8039026a12542518008807300340668123006618bc04c80dc8067486c332866723b100be1648125023d008601089ac805b078428d816b0b45) (ReplayFast.packedGroup 4 0xa02840018007006e000400f800c800f001c00280a10c12000c165800d0016004427582e50011002e00280a10006002c35b8021000e079c00a8024801b0014011800702260b340008105003100061668113001a001400380010096032400d400d800a02840038003002604cc006806302261adc007883f002a27bc56a81e717d9004e06580050142182400380030592005c01b80bf02261adc02190ab0026128c0e481e701b1005e00382cb004e0b2406580050c1200742dc805b0d92005a013c2c9019600140118007020a3b14ab88038801b003406a4025801a2f7a010c00d01a1006e006812080230034564400b801a3022004c00d16c1000e00680050046002400581e700060204064802f0035002e008800d0006048c08a8007000a008c00485e1024200840058635009600c400081608043003416681228023003400280230006048c2f0815d024204b41668635001731dc18a8e1c8007003400580090126032400682cd0bc2000c02b83550041002e0068007000a008c30480090bc2009400080c9024231dc0898fb100160042012c0070012001401186090bc2007431a82cb0021007600680050046018c0f0803100060b240f380810037128c0e7400f859a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37894 : (runProg 6 (evenMask 217) (s37894,get4 s37894 0) p37894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h26 h28 h30 h46 h56 h64 h76 h84 h90 h93 h100 h107 h114 h117 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37894 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3784,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z817 1),(R Z5062 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1826,Z5769,Z1826,Z1826⟩,⟨(R Z2661 u113 113),(R Z7135 u28 28),(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨Z267,(R Z4129 u84 84),Z267,Z267⟩,⟨Z1110,Z5211,Z1110,Z1110⟩,⟨(R u71 Z2019 71),(R Z6749 u4 4),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3029 57),(R Z7512 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4439,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1361,(R Z5443 u100 100),Z1361,Z1361⟩,⟨(R u107 Z2230 107),(R (R Z6839 u4 4) u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3382⟩,⟨⟨Z684,(R Z4916 u84 84),Z684,Z684⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5591 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2424 u43 43),(R Z6936 u28 28),(R Z2424 u43 43),(R Z2424 u43 43)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R (R Z5101 u84 84) u127 127),Z917,Z917⟩,⟨(R u117 Z1905 117),(R Z5963 u4 4),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7198,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4182 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1146 7),Z5237,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2071,(R Z6772 u4 4),Z2071,Z2071⟩,⟨Z3105,Z7614,Z3105,Z3105⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4496 u100 100),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1388,(R Z5472 u127 127),Z1388,Z1388⟩,⟨(R u12 Z2258 12),(R Z6856 u4 4),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3443⟩,⟨⟨Z705,Z4959,Z705,Z705⟩,⟨Z1654,Z5630,Z1654,Z1654⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6997 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z983,(R (R Z5126 u84 84) u127 127),Z983,Z983⟩,⟨(R Z1949 u46 46),(R Z6714 u4 4),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 Z2879 56),Z7338,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4313 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u56 Z1191 56),Z5266,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u121 Z2126 121),(R Z6791 u4 4),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3202 126),Z7703,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R u12 (R Z572 u4 4) 12) u28 28),Z4570,(R (R u12 (R Z572 u4 4) 12) u28 28),(R (R u12 (R Z572 u4 4) 12) u28 28)⟩,⟨(R Z1470 u30 30),(R Z5519 u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2320 u46 46),(R Z6880 u4 4),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3500⟩,⟨⟨(R u71 Z746 71),Z4986,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),(R Z5667 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2497,Z7068,Z2497,Z2497⟩,Z3671⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4074 u100 100),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1080,(R Z5152 u84 84),Z1080,Z1080⟩,⟨Z1977,(R Z6733 u4 4),Z1977,Z1977⟩,⟨(R u57 Z2940 57),Z7439,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4378 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1235,(R (R Z5419 u93 93) u100 100),Z1235,Z1235⟩,⟨(R Z2183 u122 122),(R Z6815 u4 4),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3325,(R Z7761 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R Z650 u93 93),(R Z4671 u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1574,(R Z5546 u93 93),Z1574,Z1574⟩,⟨(R u126 Z2384 126),Z6898,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3545⟩,⟨⟨(R u12 Z777 12),Z5016,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1768,Z5715,Z1768,Z1768⟩,⟨Z2613,Z7100,Z2613,Z2613⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R Z5068 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1835,(R Z5782 u127 127),Z1835,Z1835⟩,⟨Z2666,Z7147,Z2666,Z2666⟩⟩,⟨⟨Z271,(R (R Z4142 u84 84) u100 100),Z271,Z271⟩,⟨(R Z1124 u118 118),Z5220,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2030,(R Z6753 u4 4),Z2030,Z2030⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7568 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z436,Z4461,Z436,Z436⟩,⟨Z1368,(R Z5449 u100 100),Z1368,Z1368⟩,⟨(R u107 Z2236 107),(R (R Z6843 u4 4) u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3388⟩,⟨⟨Z690,Z4926,Z690,Z690⟩,⟨Z1639,Z5598,Z1639,Z1639⟩,⟨Z2429,(R Z6949 u28 28),Z2429,Z2429⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,(R (R Z5105 u84 84) u93 93),Z943,Z943⟩,⟨Z1919,Z6127,Z1919,Z1919⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7241,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4188 u84 84) u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1161 71),Z5245,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2080 u120 120),(R Z6776 u4 4),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3115,(R Z7633 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z493,Z4515,Z493,Z493⟩,⟨Z1392,Z5489,Z1392,Z1392⟩,⟨(R u12 Z2262 12),(R Z6861 u4 4),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3452⟩,⟨⟨(R u7 Z714 7),(R (R Z4967 u93 93) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1658,(R Z5637 u127 127),Z1658,Z1658⟩,⟨Z2481,Z7022,Z2481,Z2481⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3907,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z996 u4 4) u28 28),(R (R Z5131 u84 84) u100 100),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z1954,(R Z6718 u4 4),Z1954,Z1954⟩,⟨(R u56 Z2885 56),Z7365,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4322 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u56 Z1198 56),Z5272,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z6796 u4 4) u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3231,Z7729,Z3231,Z3231⟩⟩,⟨⟨Z609,(R Z4586 u127 127),Z609,Z609⟩,⟨(R u126 Z1542 126),(R (R Z5524 u93 93) u100 100),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2332,Z6886,Z2332,Z2332⟩,Z3506⟩,⟨⟨Z754,(R Z4992 u100 100),Z754,Z754⟩,⟨Z1725,(R Z5682 u100 100),Z1725,Z1725⟩,⟨Z2501,Z7077,Z2501,Z2501⟩,Z3677⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4083,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1089,(R Z5167 u84 84),Z1089,Z1089⟩,⟨(R u7 Z1990 7),(R Z6737 u4 4),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),(R Z7448 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4389 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5424 u93 93),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R Z2188 u122 122),(R Z6822 u4 4),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3331,Z7787,Z3331,Z3331⟩⟩,⟨⟨Z654,Z4704,Z654,Z654⟩,⟨Z1585,(R Z5561 u93 93),Z1585,Z1585⟩,⟨(R u126 Z2391 126),Z6911,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3564⟩,⟨⟨Z794,Z5031,Z794,Z794⟩,⟨(R Z1789 u43 43),Z5730,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2635,Z7105,Z2635,Z2635⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R Z5089 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R Z5822 u127 127),Z1871,Z1871⟩,⟨Z2674,Z7159,Z2674,Z2674⟩⟩,⟨⟨Z290,(R Z4151 u84 84),Z290,Z290⟩,⟨(R Z1128 u118 118),(R Z5224 u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2041,(R Z6757 u4 4),Z2041,Z2041⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7590 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4470 u100 100),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1375,Z5456,Z1375,Z1375⟩,⟨(R u107 Z2240 107),(R (R Z6847 u4 4) u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3427⟩,⟨⟨Z695,Z4935,Z695,Z695⟩,⟨Z1643,(R Z5607 u127 127),Z1643,Z1643⟩,⟨(R u107 Z2438 107),Z6965,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5114 u84 84) u93 93) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1930,Z6359,Z1930,Z1930⟩,⟨(R u62 Z2792 62),(R Z7252 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4210,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),(R Z5250 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),(R (R Z6783 u4 4) u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3119 u122 122),(R Z7689 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z540 u76 76),Z4535,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5502 u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2280,(R Z6867 u4 4),Z2280,Z2280⟩,Z3458⟩,⟨⟨(R u7 Z723 7),(R Z4972 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),(R Z5653 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2486,Z7027,Z2486,Z2486⟩,Z3654⟩⟩,⟨⟨⟨Z88,Z3947,Z88,Z88⟩,⟨(R Z1049 u53 53),(R Z5138 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1963,(R Z6723 u4 4),Z1963,Z1963⟩,⟨(R u56 Z2894 56),Z7391,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u7 Z338 7),Z4342,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1203,Z5290,Z1203,Z1203⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6804 u4 4),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z3235 u64 64),(R Z7740 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z625,Z4643,Z625,Z625⟩,⟨Z1554,(R (R (R Z5531 u93 93) u100 100) u127 127),Z1554,Z1554⟩,⟨(R Z2342 u125 125),Z6890,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3515⟩,⟨⟨(R u12 Z764 12),(R Z5000 u100 100),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u114 Z1744 114),(R Z5691 u100 100),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2505,Z7082,Z2505,Z2505⟩,Z3692⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4095,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1100 u30 30),(R Z5176 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1996 7),(R Z6741 u4 4),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2956 121),Z7457,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4414 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5431 u100 100),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2220 107),(R (R Z6829 u4 4) u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3339,Z7812,Z3339,Z3339⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4906 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5570 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2401,Z6923,Z2401,Z2401⟩,Z3570⟩,⟨⟨(R Z805 u76 76),Z5040,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u107 Z1805 107),(R Z5737 u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2646,Z7124,Z2646,Z2646⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z887 u50 50),(R Z5094 u84 84),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1899,Z5845,Z1899,Z1899⟩,⟨(R u56 Z2684 56),Z7166,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨Z295,(R Z4163 u84 84),Z295,Z295⟩,⟨(R u7 Z1137 7),(R Z5233 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u56 Z2047 56),(R Z6761 u4 4),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7594 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z473,(R Z4485 u100 100),Z473,Z473⟩,⟨Z1379,Z5465,Z1379,Z1379⟩,⟨Z2254,(R Z6852 u4 4),Z2254,Z2254⟩,Z3434⟩,⟨⟨Z701,(R Z4954 u100 100),Z701,Z701⟩,⟨Z1650,Z5615,Z1650,Z1650⟩,⟨Z2459,Z6986,Z2459,Z2459⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,(R Z5119 u84 84),Z969,Z969⟩,⟨Z1940,(R Z6555 u28 28),Z1940,Z1940⟩,⟨(R u56 Z2834 56),(R Z7297 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u71 Z325 71),Z4227,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),(R (R Z5257 u100 100) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),(R Z6787 u4 4),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7694 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4551 u127 127),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5511 u93 93),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2310,(R Z6876 u4 4),Z2310,Z2310⟩,Z3488⟩,⟨⟨(R u71 Z739 71),Z4980,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),(R Z5661 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2490,Z7053,Z2490,Z2490⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4065 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1070 u93 93),(R Z5146 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1973 u118 118),(R Z6727 u4 4),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7434 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4367 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5297 u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2173,(R Z6810 u4 4),Z2173,Z2173⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7752 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z638,Z4655,Z638,Z638⟩,⟨Z1562,(R Z5540 u93 93),Z1562,Z1562⟩,⟨(R Z2347 u125 125),Z6894,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3524⟩,⟨⟨(R u12 Z771 12),Z5010,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u114 Z1757 114),(R (R Z5707 u100 100) u127 127),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z7096,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4115,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1104,(R (R Z5192 u84 84) u127 127),Z1104,Z1104⟩,⟨(R u71 Z2012 71),(R Z6745 u4 4),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3018,Z7475,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z418 65),(R Z4424 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5436,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2224 107),(R Z6834 u4 4),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3375,Z7845,Z3375,Z3375⟩⟩,⟨⟨Z679,(R Z4910 u84 84),Z679,Z679⟩,⟨Z1614,(R (R Z5586 u93 93) u127 127),Z1614,Z1614⟩,⟨Z2411,Z6928,Z2411,Z2411⟩,Z3579⟩,⟨⟨(R Z809 u76 76),(R Z5056 u127 127),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1820,Z5761,Z1820,Z1820⟩,⟨Z2657,(R Z7130 u28 28),Z2657,Z2657⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3786,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R Z5063 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1829,Z5772,Z1829,Z1829⟩,⟨(R Z2662 u113 113),(R Z7136 u28 28),(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨Z268,(R Z4131 u84 84),Z268,Z268⟩,⟨Z1114,Z5212,Z1114,Z1114⟩,⟨(R u71 Z2021 71),(R Z6750 u4 4),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3031 57),Z7517,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4440,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1363 u28 28),(R Z5444 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2232 107),(R (R Z6840 u4 4) u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3384⟩,⟨⟨Z685,(R Z4919 u84 84),Z685,Z685⟩,⟨Z1633,(R Z5593 u100 100),Z1633,Z1633⟩,⟨Z2425,Z6937,Z2425,Z2425⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,(R (R Z5102 u84 84) u93 93),Z926,Z926⟩,⟨(R u117 Z1909 117),(R (R Z5991 u4 4) u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2761 117),(R Z7217 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4183 u84 84),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u7 Z1148 7),Z5239,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z6773 u4 4),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3106,Z7623,Z3106,Z3106⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4506 u100 100),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1389,Z5481,Z1389,Z1389⟩,⟨Z2259,(R Z6858 u4 4),Z2259,Z2259⟩,Z3445⟩,⟨⟨(R u7 Z707 7),Z4964,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1655,(R Z5631 u127 127),Z1655,Z1655⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7000 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z992 u28 28),(R (R Z5127 u84 84) u100 100),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1950 u46 46),(R Z6715 u4 4),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 Z2881 56),Z7348,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4315 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1193,(R Z5267 u127 127),Z1193,Z1193⟩,⟨(R u121 Z2128 121),(R Z6793 u4 4),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3203 126),Z7719,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z599,Z4571,Z599,Z599⟩,⟨(R Z1471 u30 30),(R (R Z5520 u93 93) u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2323,(R Z6881 u4 4),Z2323,Z2323⟩,Z3501⟩,⟨⟨(R u71 Z748 71),Z4989,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1706 u113 113),(R Z5670 u100 100),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2498,Z7071,Z2498,Z2498⟩,Z3672⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4079,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1082,(R Z5155 u84 84),Z1082,Z1082⟩,⟨(R u7 Z1981 7),(R Z6734 u4 4),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),Z7440,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4379 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5420 u93 93),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2185 u122 122),(R Z6816 u4 4),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3326,(R Z7763 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z651 u93 93),(R Z4672 u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1578,(R Z5549 u93 93),Z1578,Z1578⟩,⟨(R u126 Z2386 126),Z6899,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3546⟩,⟨⟨Z782,Z5019,Z782,Z782⟩,⟨Z1771,(R Z5716 u127 127),Z1771,Z1771⟩,⟨Z2619,Z7101,Z2619,Z2619⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3826,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R Z5071 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1839,(R Z5788 u127 127),Z1839,Z1839⟩,⟨(R u56 Z2671 56),Z7148,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z287,(R (R Z4143 u84 84) u100 100),Z287,Z287⟩,⟨(R Z1125 u118 118),(R Z5221 u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u56 Z2033 56),(R (R Z6754 u4 4) u28 28),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u121 Z3048 121),(R Z7578 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z440,Z4463,Z440,Z440⟩,⟨Z1369,(R Z5452 u100 100),Z1369,Z1369⟩,⟨(R u107 Z2237 107),(R (R Z6844 u4 4) u28 28),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3390⟩,⟨⟨Z691,Z4927,Z691,Z691⟩,⟨Z1640,Z5600,Z1640,Z1640⟩,⟨Z2431,Z6954,Z2431,Z2431⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z954,(R (R Z5107 u84 84) u93 93),Z954,Z954⟩,⟨Z1924,(R Z6131 u28 28),Z1924,Z1924⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z7243,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4199 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R Z5246 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z6779 u4 4),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3116,Z7674,Z3116,Z3116⟩⟩,⟨⟨(R Z519 u43 43),Z4523,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1393,Z5492,Z1393,Z1393⟩,⟨(R u107 Z2269 107),(R Z6864 u4 4),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3454⟩,⟨⟨(R u7 Z716 7),(R Z4968 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,Z5645,Z1659,Z1659⟩,⟨Z2482,Z7023,Z2482,Z2482⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3923,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,(R (R Z5133 u84 84) u100 100),Z1023,Z1023⟩,⟨Z1955,(R Z6719 u4 4),Z1955,Z1955⟩,⟨(R u56 Z2888 56),Z7366,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z334,(R Z4323 u100 100),Z334,Z334⟩,⟨(R u56 Z1200 56),Z5275,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6799 u4 4),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z3232 u64 64),(R Z7734 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z615,(R Z4587 u127 127),Z615,Z615⟩,⟨(R u126 Z1546 126),(R (R Z5525 u93 93) u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2334,Z6887,Z2334,Z2334⟩,Z3509⟩,⟨⟨Z758,(R Z4994 u100 100),Z758,Z758⟩,⟨Z1734,(R Z5685 u100 100),Z1734,Z1734⟩,⟨Z2502,Z7078,Z2502,Z2502⟩,Z3689⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z4084,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1095,(R Z5170 u84 84),Z1095,Z1095⟩,⟨(R u7 Z1992 7),(R (R Z6738 u4 4) u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),(R Z7449 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4391 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1248 57),(R Z5426 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2216 107),(R Z6824 u4 4),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3333,Z7804,Z3333,Z3333⟩⟩,⟨⟨Z657,(R Z4707 u127 127),Z657,Z657⟩,⟨(R Z1600 u93 93),(R Z5564 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2393 126),Z6919,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3566⟩,⟨⟨Z798,Z5034,Z798,Z798⟩,⟨(R Z1790 u43 43),(R Z5731 u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2637,Z7114,Z2637,Z2637⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z859 u113 113),(R (R Z5090 u84 84) u100 100),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1893,Z5830,Z1893,Z1893⟩,⟨Z2675,Z7163,Z2675,Z2675⟩⟩,⟨⟨Z291,(R Z4152 u84 84),Z291,Z291⟩,⟨Z1129,(R Z5225 u93 93),Z1129,Z1129⟩,⟨(R u56 Z2042 56),(R Z6758 u4 4),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3071,(R Z7591 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R Z4471 u100 100),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨Z1376,Z5457,Z1376,Z1376⟩,⟨(R u107 Z2241 107),(R Z6848 u4 4),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3428⟩,⟨⟨Z696,(R Z4936 u127 127),Z696,Z696⟩,⟨Z1644,Z5609,Z1644,Z1644⟩,⟨(R u107 Z2440 107),(R Z6972 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z966 u84 84),(R (R Z5115 u84 84) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1931,(R Z6495 u28 28),Z1931,Z1931⟩,⟨Z2825,(R Z7255 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),Z4215,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R Z5251 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6784 u4 4),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z3120 u122 122),(R Z7690 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u12 Z547 12),Z4546,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5508 u127 127),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6869 u4 4),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3469⟩,⟨⟨(R u7 Z725 7),(R Z4977 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1674 1),(R Z5655 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2487,Z7039,Z2487,Z2487⟩,Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3967,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1053 117),(R Z5140 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1965,(R Z6724 u4 4),Z1965,Z1965⟩,⟨(R u56 Z2897 56),Z7407,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u7 Z342 7),Z4343,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1210,(R Z5291 u127 127),Z1210,Z1210⟩,⟨Z2164,(R Z6807 u4 4),Z2164,Z2164⟩,⟨(R u126 Z3302 126),(R Z7742 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z626,(R Z4647 u127 127),Z626,Z626⟩,⟨Z1555,(R Z5532 u93 93),Z1555,Z1555⟩,⟨(R Z2344 u125 125),(R Z6891 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3519⟩,⟨⟨(R u12 Z765 12),(R (R Z5001 u100 100) u127 127),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u114 Z1746 114),(R (R Z5692 u100 100) u127 127),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2506,(R Z7085 u28 28),Z2506,Z2506⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4096,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z5177 u84 84) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1997 7),(R Z6742 u4 4),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),Z7463,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4415 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5432,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2221 107),(R Z6830 u4 4),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3341,Z7833,Z3341,Z3341⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4907 u84 84) u93 93),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1604 u127 127),(R (R Z5571 u93 93) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2403,Z6925,Z2403,Z2403⟩,Z3572⟩,⟨⟨(R Z806 u76 76),(R Z5041 u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u107 Z1808 107),Z5745,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2647,Z7127,Z2647,Z2647⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u114 Z897 114),(R Z5095 u84 84),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u117 Z1900 117),(R Z5852 u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u56 Z2685 56),Z7167,(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨Z296,(R Z4164 u84 84),Z296,Z296⟩,⟨(R u7 Z1139 7),(R (R Z5234 u93 93) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u56 Z2049 56),(R Z6762 u4 4),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7595 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z484,(R Z4486 u100 100),Z484,Z484⟩,⟨Z1381,Z5466,Z1381,Z1381⟩,⟨(R u12 Z2255 12),(R Z6853 u4 4),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3437⟩,⟨⟨Z702,Z4955,Z702,Z702⟩,⟨Z1651,(R Z5616 u127 127),Z1651,Z1651⟩,⟨Z2461,(R Z6993 u28 28),Z2461,Z2461⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z971,(R Z5120 u84 84),Z971,Z971⟩,⟨(R Z1945 u46 46),Z6675,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2863 117),Z7298,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z326 71),Z4235,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1177,Z5258,Z1177,Z1177⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6788 u4 4),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7695 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R u12 (R Z567 u4 4) 12) u28 28),Z4559,(R (R u12 (R Z567 u4 4) 12) u28 28),(R (R u12 (R Z567 u4 4) 12) u28 28)⟩,⟨Z1458,(R Z5513 u93 93),Z1458,Z1458⟩,⟨(R Z2316 u46 46),(R Z6877 u4 4),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3489⟩,⟨⟨(R u71 Z740 71),Z4981,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),(R (R Z5662 u100 100) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2491,(R Z7058 u28 28),Z2491,Z2491⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4067 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R (R Z5147 u84 84) u127 127),Z1076,Z1076⟩,⟨(R Z1974 u118 118),(R Z6729 u4 4),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R u56 Z2903 56) u64 64),Z7435,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4371 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5305,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2175,(R Z6811 u4 4),Z2175,Z2175⟩,⟨Z3317,(R Z7754 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z646 u93 93),Z4666,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1563,(R (R Z5541 u93 93) u127 127),Z1563,Z1563⟩,⟨(R u126 Z2377 126),Z6895,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3528⟩,⟨⟨Z773,(R Z5011 u127 127),Z773,Z773⟩,⟨(R u114 Z1758 114),Z5709,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R Z7097 u28 28),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4116,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R Z5208 u93 93),Z1105,Z1105⟩,⟨(R u71 Z2013 71),(R Z6746 u4 4),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3019 57),Z7481,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4427,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,Z5438,Z1341,Z1341⟩,⟨(R u107 Z2225 107),(R Z6835 u4 4),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3376,Z7851,Z3376,Z3376⟩⟩,⟨⟨Z680,(R Z4911 u84 84),Z680,Z680⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5587 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2415,Z6929,Z2415,Z2415⟩,Z3589⟩,⟨⟨(R Z810 u76 76),(R (R Z5059 u84 84) u93 93),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1821,Z5763,Z1821,Z1821⟩,⟨Z2658,(R Z7132 u28 28),Z2658,Z2658⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3787,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z828 1),(R Z5065 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1830,(R Z5773 u127 127),Z1830,Z1830⟩,⟨(R Z2663 u113 113),Z7138,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨Z269,(R (R Z4135 u84 84) u93 93),Z269,Z269⟩,⟨Z1116,Z5214,Z1116,Z1116⟩,⟨(R u71 Z2022 71),(R Z6751 u4 4),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3033 57),(R Z7526 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4443,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1364 u28 28),(R Z5446 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2233 107),(R (R Z6841 u4 4) u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3385⟩,⟨⟨Z686,(R (R Z4920 u84 84) u127 127),Z686,Z686⟩,⟨Z1637,(R Z5596 u100 100),Z1637,Z1637⟩,⟨(R Z2426 u43 43),Z6940,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3862,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z938,(R (R (R Z5103 u84 84) u93 93) u100 100),Z938,Z938⟩,⟨(R u117 Z1911 117),Z6079,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z7238 u28 28),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4186 u84 84) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1149 7),Z5240,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2078 u100 100),(R Z6774 u4 4),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3107,Z7625,Z3107,Z3107⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4510 u100 100) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1390,Z5486,Z1390,Z1390⟩,⟨(R u12 Z2260 12),(R Z6859 u4 4),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3446⟩,⟨⟨(R u7 Z710 7),(R Z4965 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1656,Z5633,Z1656,Z1656⟩,⟨(R (R Z2478 u46 46) u64 64),Z7003,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z994 u4 4) u28 28),(R (R Z5128 u84 84) u100 100),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z1951,(R Z6716 u4 4),Z1951,Z1951⟩,⟨(R u56 Z2882 56),(R Z7357 u28 28),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u71 Z331 71),Z4319,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 Z1195 56),Z5269,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2136,(R Z6794 u4 4),Z2136,Z2136⟩,⟨(R u126 Z3209 126),Z7723,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z602,Z4582,Z602,Z602⟩,⟨(R Z1472 u30 30),(R (R Z5521 u93 93) u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2325,Z6884,Z2325,Z2325⟩,Z3503⟩,⟨⟨(R u71 Z749 71),(R Z4990 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,(R (R Z5671 u100 100) u127 127),Z1712,Z1712⟩,⟨Z2499,(R Z7072 u28 28),Z2499,Z2499⟩,Z3674⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4081,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1083,(R (R Z5156 u84 84) u127 127),Z1083,Z1083⟩,⟨(R u7 Z1984 7),(R Z6735 u4 4),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2943 57),Z7442,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4382 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5421 u93 93),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2186 u122 122),(R Z6818 u4 4),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3327,(R Z7764 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z652,Z4702,Z652,Z652⟩,⟨Z1579,(R (R Z5550 u93 93) u127 127),Z1579,Z1579⟩,⟨(R u126 Z2388 126),Z6900,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3547⟩,⟨⟨Z787,(R Z5020 u127 127),Z787,Z787⟩,⟨(R Z1787 u43 43),Z5725,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2623,Z7102,Z2623,Z2623⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3827,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R (R Z5072 u84 84) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1843 u4 4),Z5818,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u56 Z2672 56),Z7153,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z288,(R (R Z4144 u84 84) u100 100),Z288,Z288⟩,⟨(R Z1126 u118 118),(R Z5222 u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u56 Z2036 56),(R Z6755 u4 4),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7588 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4467 u127 127),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1370,(R (R Z5453 u100 100) u127 127),Z1370,Z1370⟩,⟨(R u107 Z2238 107),(R (R Z6845 u4 4) u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3424⟩,⟨⟨Z692,Z4929,Z692,Z692⟩,⟨Z1641,Z5601,Z1641,Z1641⟩,⟨(R u107 Z2432 107),(R Z6961 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z958,(R (R Z5108 u84 84) u93 93),Z958,Z958⟩,⟨Z1925,Z6151,Z1925,Z1925⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7244,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4203,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R Z5247 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z6780 u4 4),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3117,Z7683,Z3117,Z3117⟩⟩,⟨⟨(R u107 Z535 107),Z4526,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1427,(R Z5493 u127 127),Z1427,Z1427⟩,⟨(R u107 Z2271 107),(R Z6865 u4 4),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3455⟩,⟨⟨(R u7 Z719 7),(R Z4969 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),(R Z5646 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2484,Z7024,Z2484,Z2484⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3927 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1044,(R (R Z5136 u84 84) u100 100),Z1044,Z1044⟩,⟨Z1957,(R Z6720 u4 4),Z1957,Z1957⟩,⟨(R u56 Z2890 56),Z7383,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4324 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u56 Z1201 56),(R Z5276 u127 127),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R Z2160 u58 58),(R Z6801 u4 4),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R Z3233 u64 64),(R Z7736 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z620,Z4623,Z620,Z620⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5527 u93 93) u100 100),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2336,Z6888,Z2336,Z2336⟩,Z3510⟩,⟨⟨(R u12 Z759 12),(R Z4995 u100 100),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R Z1735 u50 50),(R (R Z5686 u100 100) u127 127),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2503,Z7079,Z2503,Z2503⟩,Z3690⟩⟩,⟨⟨⟨Z194,Z4091,Z194,Z194⟩,⟨(R Z1098 u30 30),(R (R Z5171 u84 84) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1993 7),(R Z6739 u4 4),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),(R Z7451 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z386,(R Z4396 u93 93),Z386,Z386⟩,⟨(R u121 Z1276 121),(R Z5429 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2217 107),(R Z6825 u4 4),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3335,Z7808,Z3335,Z3335⟩⟩,⟨⟨Z663,(R Z4730 u127 127),Z663,Z663⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5565 u93 93) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u126 Z2394 126),Z6920,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3568⟩,⟨⟨Z799,(R Z5035 u127 127),Z799,Z799⟩,⟨(R Z1791 u43 43),Z5733,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2644,(R Z7118 u28 28),Z2644,Z2644⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3831,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R Z5091 u84 84),Z864,Z864⟩,⟨(R Z1894 u53 53),(R Z5831 u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2676,Z7164,Z2676,Z2676⟩⟩,⟨⟨Z293,(R Z4159 u84 84),Z293,Z293⟩,⟨(R u7 Z1132 7),(R Z5227 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2044 56),(R Z6759 u4 4),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7592 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4474 u100 100),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1377,Z5462,Z1377,Z1377⟩,⟨Z2242,(R Z6849 u4 4),Z2242,Z2242⟩,Z3430⟩,⟨⟨Z699,(R Z4952 u93 93),Z699,Z699⟩,⟨Z1646,Z5610,Z1646,Z1646⟩,⟨(R Z2451 u127 127),Z6976,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3876,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z967 u84 84),(R Z5116 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1934,(R Z6535 u28 28),Z1934,Z1934⟩,⟨(R u56 Z2830 56),Z7288,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z322 71),Z4224,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R Z5253 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),(R Z6785 u4 4),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3121 u122 122),(R Z7692 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u12 Z550 12),Z4547,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5509 u93 93) u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2295,(R Z6874 u4 4),Z2295,Z2295⟩,Z3472⟩,⟨⟨(R u71 Z733 71),(R (R Z4978 u93 93) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1675 1),(R Z5656 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2488,(R Z7043 u28 28),Z2488,Z2488⟩,Z3658⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3971 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1056 117),(R Z5141 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1968,(R Z6725 u4 4),Z1968,Z1968⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7413 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4350,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1222,Z5293,Z1222,Z1222⟩,⟨Z2166,(R (R Z6808 u4 4) u28 28),Z2166,Z2166⟩,⟨(R u126 Z3303 126),(R Z7749 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z629,(R Z4648 u127 127),Z629,Z629⟩,⟨Z1557,(R Z5534 u93 93),Z1557,Z1557⟩,⟨(R Z2345 u125 125),Z6892,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3521⟩,⟨⟨(R u12 Z769 12),Z5002,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u114 Z1755 114),(R Z5700 u100 100),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u114 Z2602 114),Z7090,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4103,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1102 u30 30),(R Z5185 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2007 71),(R Z6743 u4 4),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),Z7464,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4419 u93 93) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5433,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2222 107),(R Z6831 u4 4),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3372,Z7843,Z3372,Z3372⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4908 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5579 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2404,Z6926,Z2404,Z2404⟩,Z3574⟩,⟨⟨(R Z807 u76 76),Z5049,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1814 u100 100),(R Z5746 u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2649,(R Z7128 u28 28),Z2649,Z2649⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u114 Z909 114),(R Z5097 u84 84),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1902,(R Z5868 u127 127),Z1902,Z1902⟩,⟨Z2686,Z7169,Z2686,Z2686⟩⟩,⟨⟨Z297,(R Z4170 u84 84),Z297,Z297⟩,⟨(R u7 Z1141 7),(R Z5235 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2052,(R Z6764 u4 4),Z2052,Z2052⟩,⟨Z3102,(R Z7596 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4494 u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1384,Z5468,Z1384,Z1384⟩,⟨Z2256,(R Z6854 u4 4),Z2256,Z2256⟩,Z3439⟩,⟨⟨Z703,Z4956,Z703,Z703⟩,⟨Z1652,Z5625,Z1652,Z1652⟩,⟨Z2463,(R Z6995 u28 28),Z2463,Z2463⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z974,(R Z5122 u84 84),Z974,Z974⟩,⟨(R Z1946 u46 46),Z6683,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2864 117),Z7303,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z327 71),Z4247,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,Z5260,Z1182,Z1182⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6789 u4 4),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 Z3181 62),Z7700,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4562,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1461,(R Z5514 u93 93),Z1461,Z1461⟩,⟨(R Z2318 u46 46),(R Z6878 u4 4),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3491⟩,⟨⟨(R u71 Z742 71),Z4983,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),(R Z5664 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2493,Z7059,Z2493,Z2493⟩,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4071,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R Z5149 u84 84),Z1077,Z1077⟩,⟨(R Z1975 u118 118),(R Z6731 u4 4),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R u56 Z2904 56) u64 64),Z7436,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4374 u93 93) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5312 u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2177,(R Z6813 u4 4),Z2177,Z2177⟩,⟨Z3319,(R Z7759 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z647,Z4667,Z647,Z647⟩,⟨Z1566,(R Z5543 u93 93),Z1566,Z1566⟩,⟨(R u126 Z2380 126),Z6896,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3530⟩,⟨⟨Z774,Z5013,Z774,Z774⟩,⟨(R Z1760 u100 100),Z5710,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z7098,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4119 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1107,Z5209,Z1107,Z1107⟩,⟨(R u71 Z2016 71),(R Z6747 u4 4),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),(R Z7491 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4431,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,Z5441,Z1358,Z1358⟩,⟨(R u107 Z2226 107),(R Z6837 u4 4),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3378⟩,⟨⟨Z681,(R Z4913 u84 84),Z681,Z681⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5588 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2417,Z6931,Z2417,Z2417⟩,Z3591⟩,⟨⟨Z811,(R Z5060 u84 84),Z811,Z811⟩,⟨Z1823,Z5766,Z1823,Z1823⟩,⟨Z2659,(R Z7133 u28 28),Z2659,Z2659⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3789,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R Z5066 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1832,Z5781,Z1832,Z1832⟩,⟨(R Z2665 u113 113),Z7141,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨Z270,(R Z4139 u84 84),Z270,Z270⟩,⟨Z1119,Z5215,Z1119,Z1119⟩,⟨(R u71 Z2023 71),(R Z6752 u4 4),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3046 121),(R Z7527 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4451,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1365 u28 28),(R Z5447 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2234 107),(R (R Z6842 u4 4) u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3386⟩,⟨⟨Z687,(R Z4925 u100 100),Z687,Z687⟩,⟨Z1638,(R (R Z5597 u100 100) u127 127),Z1638,Z1638⟩,⟨(R u107 Z2428 107),Z6942,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z940,(R (R Z5104 u84 84) u93 93),Z940,Z940⟩,⟨(R u117 Z1914 117),Z6111,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z7240,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4187 u84 84) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1158 71),Z5242,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6775 u4 4),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3114,Z7628,Z3114,Z3114⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4511 u100 100) u127 127),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1391,(R Z5487 u127 127),Z1391,Z1391⟩,⟨(R u12 Z2261 12),(R Z6860 u4 4),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3451⟩,⟨⟨(R u7 Z713 7),(R Z4966 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1657,Z5636,Z1657,Z1657⟩,⟨(R (R Z2480 u46 46) u64 64),Z7012,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z995 u4 4) u28 28),(R (R Z5130 u84 84) u100 100),(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨Z1952,(R Z6717 u4 4),Z1952,Z1952⟩,⟨(R u56 Z2884 56),(R Z7358 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4321 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u56 Z1197 56),Z5270,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2151,(R Z6795 u4 4),Z2151,Z2151⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z7725,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨Z605,Z4583,Z605,Z605⟩,⟨(R u126 Z1541 126),(R (R Z5522 u93 93) u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2328,Z6885,Z2328,Z2328⟩,Z3505⟩,⟨⟨(R u71 Z751 71),(R Z4991 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1723,(R Z5680 u100 100),Z1723,Z1723⟩,⟨Z2500,Z7073,Z2500,Z2500⟩,Z3675⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4082,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1088,(R Z5165 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1986 7),(R Z6736 u4 4),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2944 57),(R Z7444 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4383 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5423 u93 93),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R Z2187 u122 122),(R (R Z6819 u4 4) u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3328,(R Z7765 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z653,Z4703,Z653,Z653⟩,⟨Z1584,(R Z5559 u93 93),Z1584,Z1584⟩,⟨(R u126 Z2390 126),Z6906,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3563⟩,⟨⟨Z788,Z5029,Z788,Z788⟩,⟨Z1788,Z5727,Z1788,Z1788⟩,⟨Z2632,Z7103,Z2632,Z2632⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3828,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R (R Z5088 u84 84) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1844 u4 4),Z5821,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u56 Z2673 56),Z7154,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨Z289,(R Z4150 u84 84),Z289,Z289⟩,⟨(R Z1127 u118 118),(R (R Z5223 u93 93) u100 100),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u56 Z2038 56),(R Z6756 u4 4),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z3059 121),(R Z7589 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R Z4468 u127 127),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1373,Z5454,Z1373,Z1373⟩,⟨(R u107 Z2239 107),(R (R Z6846 u4 4) u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3425⟩,⟨⟨Z693,Z4930,Z693,Z693⟩,⟨Z1642,Z5606,Z1642,Z1642⟩,⟨(R u107 Z2434 107),Z6962,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z961,(R (R Z5113 u84 84) u93 93),Z961,Z961⟩,⟨Z1928,Z6155,Z1928,Z1928⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7248 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4206 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),(R Z5248 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,(R Z6782 u4 4),Z2083,Z2083⟩,⟨(R Z3118 u122 122),(R Z7688 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u107 Z538 107),Z4527,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5501,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2274 107),(R Z6866 u4 4),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3456⟩,⟨⟨(R u7 Z722 7),(R Z4971 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),(R Z5652 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2485,Z7026,Z2485,Z2485⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3931,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1046 u53 53),(R (R (R Z5137 u84 84) u100 100) u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1961,(R (R Z6721 u4 4) u28 28),Z1961,Z1961⟩,⟨(R u56 Z2891 56),Z7390,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u7 Z337 7),Z4330,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u56 Z1202 56),Z5285,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6802 u4 4),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3234 u64 64),(R Z7737 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z621,Z4631,Z621,Z621⟩,⟨Z1553,(R (R Z5530 u93 93) u100 100),Z1553,Z1553⟩,⟨Z2339,Z6889,Z2339,Z2339⟩,Z3512⟩,⟨⟨Z762,(R Z4997 u100 100),Z762,Z762⟩,⟨Z1743,(R Z5688 u100 100),Z1743,Z1743⟩,⟨Z2504,Z7080,Z2504,Z2504⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4094,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1099,(R Z5173 u84 84),Z1099,Z1099⟩,⟨(R u7 Z1995 7),(R Z6740 u4 4),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7456,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z387,(R Z4403 u93 93),Z387,Z387⟩,⟨(R u121 Z1277 121),(R (R Z5430 u93 93) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2219 107),(R Z6827 u4 4),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3337,Z7809,Z3337,Z3337⟩⟩,⟨⟨(R Z673 u30 30),(R Z4731 u127 127),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5567 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2396,(R Z6922 u28 28),Z2396,Z2396⟩,Z3569⟩,⟨⟨Z800,Z5037,Z800,Z800⟩,⟨(R u107 Z1802 107),Z5736,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2645,Z7123,Z2645,Z2645⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3832,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z875 26),(R Z5092 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1897 u53 53),(R Z5837 u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u56 Z2683 56),Z7165,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z294,(R Z4162 u84 84),Z294,Z294⟩,⟨(R u7 Z1135 7),(R Z5228 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2046 56),(R Z6760 u4 4),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7593 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z460 26),(R Z4482 u100 100),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1378,(R Z5463 u127 127),Z1378,Z1378⟩,⟨Z2253,(R Z6851 u4 4),Z2253,Z2253⟩,Z3433⟩,⟨⟨Z700,Z4953,Z700,Z700⟩,⟨Z1649,Z5612,Z1649,Z1649⟩,⟨Z2454,(R Z6982 u28 28),Z2454,Z2454⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z968 u84 84),(R Z5117 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1937,(R Z6551 u28 28),Z1937,Z1937⟩,⟨(R u56 Z2833 56),Z7296,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 Z324 71),Z4226,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),(R Z5256 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),(R Z6786 u4 4),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7693 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4550 u127 127),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5510 u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2306,(R Z6875 u4 4),Z2306,Z2306⟩,Z3475⟩,⟨⟨(R u71 Z736 71),(R Z4979 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),(R Z5658 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2489,Z7049,Z2489,Z2489⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4055,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1062 117),(R Z5143 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1971 u118 118),(R Z6726 u4 4),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R u56 Z2900 56) u64 64),Z7419,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4362,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1229 u84 84),Z5296,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2171,(R Z6809 u4 4),Z2171,Z2171⟩,⟨(R u126 Z3306 126),(R Z7750 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z632,Z4654,Z632,Z632⟩,⟨Z1560,(R Z5535 u93 93),Z1560,Z1560⟩,⟨(R Z2346 u125 125),Z6893,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3522⟩,⟨⟨(R u12 Z770 12),Z5004,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1756,(R (R Z5701 u100 100) u127 127),Z1756,Z1756⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z7091,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4114,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R (R Z5186 u84 84) u127 127),Z1103,Z1103⟩,⟨(R u71 Z2010 71),(R Z6744 u4 4),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z7465,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4422 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5435,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u107 Z2223 107),(R Z6832 u4 4),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3373,Z7844,Z3373,Z3373⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4909 u84 84) u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1606,(R (R Z5580 u93 93) u127 127),Z1606,Z1606⟩,⟨Z2409,Z6927,Z2409,Z2409⟩,Z3575⟩,⟨⟨Z808,(R Z5050 u127 127),Z808,Z808⟩,⟨Z1819,(R Z5752 u127 127),Z1819,Z1819⟩,⟨Z2656,(R Z7129 u28 28),Z2656,Z2656⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5100 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u117 Z1903 117),(R Z5959 u4 4),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u114 Z2694 114),Z7184,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z298,(R Z4171 u84 84),Z298,Z298⟩,⟨(R u7 Z1143 7),Z5236,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2058,(R (R Z6769 u4 4) u28 28),Z2058,Z2058⟩,⟨Z3104,Z7613,Z3104,Z3104⟩⟩,⟨⟨(R Z488 u76 76),(R Z4495 u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1386,Z5471,Z1386,Z1386⟩,⟨(R u12 Z2257 12),(R Z6855 u4 4),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3441⟩,⟨⟨Z704,Z4958,Z704,Z704⟩,⟨Z1653,Z5627,Z1653,Z1653⟩,⟨Z2472,(R Z6996 u28 28),Z2472,Z2472⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z977,(R Z5125 u84 84),Z977,Z977⟩,⟨(R Z1948 u46 46),(R Z6713 u4 4),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7322 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4251 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1184,Z5261,Z1184,Z1184⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6790 u4 4),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z7701,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R (R u12 (R Z570 u4 4) 12) u28 28),Z4564,(R (R u12 (R Z570 u4 4) 12) u28 28),(R (R u12 (R Z570 u4 4) 12) u28 28)⟩,⟨(R Z1469 u30 30),(R Z5516 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2319 u46 46),(R Z6879 u4 4),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3498⟩,⟨⟨(R u71 Z745 71),Z4984,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),(R Z5665 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2495,Z7064,Z2495,Z2495⟩,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4072,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,(R Z5150 u84 84),Z1079,Z1079⟩,⟨(R Z1976 u118 118),(R Z6732 u4 4),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z2938 57),Z7437,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4375 u93 93) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5418 u93 93),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2180,(R Z6814 u4 4),Z2180,Z2180⟩,⟨Z3322,(R Z7760 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z649 u93 93),(R Z4670 u127 127),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1568,(R Z5544 u93 93),Z1568,Z1568⟩,⟨(R u126 Z2382 126),Z6897,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3531⟩,⟨⟨(R u12 Z775 12),Z5014,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1765,Z5712,Z1765,Z1765⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z7099,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,Z3715⟩⟩,⟨⟨⟨Z247,(R Z4123 u84 84),Z247,Z247⟩,⟨Z1108,(R Z5210 u100 100),Z1108,Z1108⟩,⟨(R u71 Z2018 71),(R Z6748 u4 4),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),(R Z7502 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4432,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1360,(R Z5442 u127 127),Z1360,Z1360⟩,⟨(R u107 Z2228 107),(R Z6838 u4 4),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3380⟩,⟨⟨Z683,(R Z4914 u84 84),Z683,Z683⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5590 u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2423 u43 43),Z6935,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3593⟩,⟨⟨(R u1 Z814 1),(R (R Z5061 u84 84) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1824,(R Z5767 u127 127),Z1824,Z1824⟩,⟨(R Z2660 u113 113),(R Z7134 u28 28),(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37894 ok37894)
