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
private def s41364 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 8560289168072744091736) (lf 57349)) (node (lf 14966579355) (lf 819740898920677404) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 792723702625468452) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212113) (lf 7969786154746709934100) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 79174032212100) (lf 3375481) (lf 79174032212100) (lf 79174032212100)) (node (lf 57727649128485) (lf 116553870278696) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410416455883) (lf 8191047997842755108872) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040681643) (lf 7969786155846221561878) (lf 16040681643) (lf 16040681643))) (node (node (lf 3288604689) (lf 123154631229480) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 1008900882987483180) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556881) (lf 8560262102494514708488) (lf 123709085556881) (lf 123709085556881)) (node (lf 136905775456441) (lf 7674728328156437577760) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1261056275651919880) (lf 126453166161992) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 136352328261814) (lf 1008922871206674504) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120901717) (lf 7969849200743446724620) (lf 8120901717) (lf 8120901717)) (node (lf 3522841) (lf 8560262121186212380714) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335429) (lf 3440973) (lf 1335429) (lf 1335429)) (node (lf 123705863938193) (lf 1035913683047874588) (lf 123705863938193) (lf 123705863938193)) (node (lf 11953868503918561476612) (lf 5682227753418909384712) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 8302034753247350751392) (lf 8560145015501272629268) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 42334217805837) (lf 3359103) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433771) (lf 116556688949288) (lf 1433771) (lf 1433771)) (node (lf 12249124496039062568972) (lf 7305649318299359805448) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449976937) (lf 8560181045397803286550) (lf 7449976937) (lf 7449976937))) (node (node (lf 1812111379) (lf 954857684640038923) (lf 1812111379) (lf 1812111379)) (node (lf 864788446912544912) (lf 7822338321638029361206) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728659) (lf 7969660049559096819724) (lf 1728659) (lf 1728659)) (node (lf 1810621) (lf 828755800930730020) (lf 1810621) (lf 1810621))) (node (node (lf 18143888236557) (lf 1008922873824018516) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581245) (lf 9150539935839179931724) (lf 1581245) (lf 1581245)) (node (lf 104576584825607806998102042) (lf 828744804740546580) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195173) (lf 8560226095687728234544) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 2483101701) (lf 2483101701)) (node (lf 12013854883) (lf 8486511165991677591580) (lf 12013854883) (lf 12013854883)) (node (lf 12027736546106338197510) (lf 6272559592575707807752) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029808136231) (lf 8781623037976501747732) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7527046280383705464964) (lf 819740897712504843) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511147) (lf 9150404810258172526636) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436465227) (lf 7305703361494888349704) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 936849887898239002) (lf 974931) (lf 974931))) (node (node (lf 5704491029) (lf 954863185621057590) (lf 5704491029) (lf 5704491029)) (node (lf 20669939732) (lf 9150620988537844842550) (lf 20669939732) (lf 20669939732)) (node (lf 990910679573217476) (lf 7453178237092054122508) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3285391) (lf 828759099599880230) (lf 3285391) (lf 3285391))) (node (node (lf 103914386186381) (lf 119856096591962) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575583) (lf 9150593983432754987092) (lf 12953575583) (lf 12953575583)) (node (lf 14832853197) (lf 6125039689778361270292) (lf 14832853197) (lf 14832853197)) (node (lf 3260715) (lf 1044943977549987910) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 100060390408232) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874309) (lf 6272568599774962565128) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108013067185733798) (lf 6272631657866327261206) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 1695883) (lf 94567060045864) (lf 1695883) (lf 1695883)) (node (lf 7449485359) (lf 94566456295468) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 7969849198544423469064) (lf 16040714443) (lf 16040714443)) (node (lf 8523800679) (lf 7305703374689027883040) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256632915856606773254) (lf 981890277923356683) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802102669479) (lf 9150539929242110165056) (lf 135802102669479) (lf 135802102669479)) (node (lf 14161600663) (lf 7305658327697637818380) (lf 14161600663) (lf 14161600663)) (node (lf 3260685) (lf 7969876236634862157862) (lf 3260685) (lf 3260685))) (node (node (lf 2214846491) (lf 85766739132444) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744817) (lf 101164197568520) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025195727) (lf 8191093040436098662420) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424567) (lf 7969885260326791331908) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548869) (lf 3260743) (lf 548869) (lf 548869)) (node (lf 8191210140627843104918) (lf 9150404801462079504412) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6644359235) (lf 101166881923120) (lf 6644359235) (lf 6644359235)) (node (lf 123710025179297) (lf 882806691967041556) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 9664798854) (lf 3473785) (lf 9664798854) (lf 9664798854)) (node (lf 10920940888539839889416) (lf 136347495497768) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14698520779) (lf 828750301493461000) (lf 14698520779) (lf 14698520779)) (node (lf 1654954) (lf 936849887629803542) (lf 1654954) (lf 1654954))) (node (node (lf 10805715085) (lf 136348502523944) (lf 10805715085) (lf 10805715085)) (node (lf 35737416622125) (lf 864791188845625398) (lf 35737416622125) (lf 35737416622125)) (node (lf 1008921229322190992) (lf 5682263784414951669772) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303956054201) (lf 7969885240535582031904) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 85232590831888008332066826) (lf 9060728904) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819341483) (lf 1035947767908483144) (lf 12819341483) (lf 12819341483)) (node (lf 8120901705) (lf 7674737324360576057356) (lf 8120901705) (lf 8120901705)) (node (lf 3277083) (lf 909828291610361904) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335431) (lf 3178833) (lf 1335431) (lf 1335431)) (node (lf 1008911880453079196) (lf 8265060165114212745244) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14295867589) (lf 6272523563778688778248) (lf 14295867589) (lf 14295867589)) (node (lf 9445746396616225063072) (lf 7453376399873705295892) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 81000834017453136398098442) (lf 3506559) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055131661) (lf 119855223881768) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849541) (lf 6494001586253917896712) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449944113) (lf 8191327228716233981974) (lf 7449944113) (lf 7449944113))) (node (node (lf 12013707411) (lf 1008900880973791243) (lf 12013707411) (lf 12013707411)) (node (lf 105564995960976) (lf 918834387998048310) (lf 105564995960976) (lf 105564995960976)) (node (lf 1531272257522516036) (lf 5903633720499123699724) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 14093884496544902529086) (lf 7674638258362913259556) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10477894764999764770828) (lf 1117009264881107028) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953559197) (lf 9150566957436944203852) (lf 12953559197) (lf 12953559197)) (node (lf 121510733439131) (lf 7674521155976508391444) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227943) (lf 891817192172601406) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3539291) (lf 4630618117) (lf 4630618117)) (node (lf 3020234789) (lf 1116978477951549468) (lf 3020234789) (lf 3020234789)) (node (lf 1035941177349128326) (lf 7231790284410349322248) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777095) (lf 7453178242589612261398) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 647185) (lf 918820090991050763) (lf 647185) (lf 647185)) (node (lf 97318390243469) (lf 7822284272944942678060) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 8781442887394336833544) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 6493992592248802672672) (lf 811091) (lf 811091))) (node (node (lf 5704425477) (lf 1008906378532012043) (lf 5704425477) (lf 5704425477)) (node (lf 34638307581975) (lf 954868679756546112) (lf 34638307581975) (lf 34638307581975)) (node (lf 990910679573102740) (lf 6272613637970259607564) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3449251) (lf 8560081975002093977638) (lf 3449251) (lf 3449251))) (node (node (lf 121506840682645) (lf 1117015860944044043) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581121) (lf 1117009264277127252) (lf 1581121) (lf 1581121)) (node (lf 15101304989) (lf 7231844334202947633172) (lf 15101304989) (lf 15101304989)) (node (lf 3457325) (lf 972891881070067792) (lf 3457325) (lf 3457325)))) (node (node (node (lf 319495) (lf 3424615) (lf 319495) (lf 319495)) (node (lf 819750800901554310) (lf 1008906378532012072) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259970569) (lf 7231799291609604079624) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274569) (lf 7969732112650693017622) (lf 7047274569) (lf 7047274569))) (node (node (lf 1433759) (lf 105562176487464) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 9150503889449974857772) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 7969876220142187741192) (lf 1712209) (lf 1712209)) (node (lf 2040055) (lf 855785095008075808) (lf 2040055) (lf 2040055))) (node (node (lf 2214780949) (lf 1116998268757737483) (lf 2214780949) (lf 2214780949)) (node (lf 105015642742935) (lf 9150566950839874437184) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568621060294) (lf 828755799320117260) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3244303) (lf 7969930279830390702118) (lf 3244303) (lf 3244303))) (node (node (lf 2080595991) (lf 1008892084880736284) (lf 2080595991) (lf 2080595991)) (node (lf 106115557105825) (lf 792710508485935116) (lf 106115557105825) (lf 106115557105825)) (node (lf 14967070927) (lf 7231871355800711905300) (lf 14967070927) (lf 14967070927)) (node (lf 3309887) (lf 7969930296323065118788) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548875) (lf 3457353) (lf 548875) (lf 548875)) (node (lf 6509830173) (lf 8043645193033766928412) (lf 6509830173) (lf 6509830173)) (node (lf 13624729795) (lf 936856482887630916) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961617) (lf 972878684514615316) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 221195) (lf 3219847) (lf 221195) (lf 221195)) (node (lf 10994466657705893576714) (lf 1008918473160097832) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1679437) (lf 7453205256490795139080) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 7305766419586253045782) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456905) (lf 9329164328) (lf 11879456905) (lf 11879456905)) (node (lf 3288703017) (lf 864791192469504054) (lf 3288703017) (lf 3288703017)) (node (lf 6107603027) (lf 6272559594774731063308) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410315055288) (lf 8560226086891635212320) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10537361555) (lf 981896874993221643) (lf 10537361555) (lf 10537361555)) (node (lf 12819259547) (lf 1117015860944044104) (lf 12819259547) (lf 12819259547)) (node (lf 136904298930389) (lf 8560199054298754662412) (lf 136904298930389) (lf 136904298930389)) (node (lf 3440925) (lf 1044936280431722544) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597579) (lf 3342673) (lf 1597579) (lf 1597579)) (node (lf 2617548835) (lf 8265096193911231774748) (lf 2617548835) (lf 2617548835)) (node (lf 954875284410613892) (lf 7453115184498247565320) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15570862244) (lf 8560181044298291658772) (lf 15570862244) (lf 15570862244))) (node (node (lf 112710479126669) (lf 105562176487435) (lf 112710479126669) (lf 112710479126669)) (node (lf 59926672416781) (lf 1117019159478976552) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510062301325) (lf 7674593206973476683784) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315529777) (lf 6125039693076896153626) (lf 7315529777) (lf 7315529777))) (node (node (lf 14161207443) (lf 1116987274916986924) (lf 14161207443) (lf 14161207443)) (node (lf 417827) (lf 9150539923744552026166) (lf 417827) (lf 417827)) (node (lf 1531272257522401300) (lf 7305586270103599759372) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 17249018049) (lf 972878685588357156) (lf 17249018049) (lf 17249018049))) (node (node (lf 1279039888305586188) (lf 1008926169741606919) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 69823350956063) (lf 1008918475173527628) (lf 69823350956063) (lf 69823350956063)) (node (lf 120410684874907) (lf 6051225691885624573972) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375401) (lf 891820490707484740) (lf 3375401) (lf 3375401)))) (node (node (node (lf 10000343173) (lf 3277151) (lf 10000343173) (lf 10000343173)) (node (lf 94569074278532) (lf 918828887084204072) (lf 94569074278532) (lf 94569074278532)) (node (lf 40136939708425) (lf 7969660047360073564168) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608413863) (lf 828750302432985110) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81605370723245044590002182) (lf 981870486713761803) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 792728653582860428) (lf 9150449846254446313516) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731143) (lf 909828288926007304) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 828753601639006240) (lf 2023635) (lf 2023635))) (node (node (lf 954848892909928580) (lf 1116992771199516683) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437512780695877238806) (lf 105561572573248) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967054535) (lf 7453205258689818394636) (lf 14967054535) (lf 14967054535)) (node (lf 3383707) (lf 909828290939273254) (lf 3383707) (lf 3383707))) (node (node (lf 121506572181645) (lf 1117019159478976523) (lf 121506572181645) (lf 121506572181645)) (node (lf 175926222913568) (lf 9150621008329054142554) (lf 175926222913568) (lf 175926222913568)) (node (lf 8265136760400524181660) (lf 8191075026037589147668) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3244337) (lf 1071975470918910040) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1368199) (lf 3375473) (lf 1368199) (lf 1368199)) (node (lf 8486322024707295297670) (lf 105557948629032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745161) (lf 7969669054559328321544) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731273269289) (lf 7674593214670058078230) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1187857) (lf 9328721960) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 8486457131592242069548) (lf 11879702695) (lf 11879702695)) (node (lf 5436448841) (lf 7969885227341442498568) (lf 5436448841) (lf 5436448841)) (node (lf 2023607) (lf 936849888300892192) (lf 2023607) (lf 2023607))) (node (node (lf 5972959255) (lf 116557292929096) (lf 5972959255) (lf 5972959255)) (node (lf 9076653869361651925158) (lf 9150620994035402981440) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568620961942) (lf 8560054939110678544396) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3162391) (lf 8781695105466144456742) (lf 3162391) (lf 3162391))) (node (node (lf 6375596055) (lf 7084324429206577840156) (lf 6375596055) (lf 6375596055)) (node (lf 141300197630113) (lf 936825696562053132) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332690018385) (lf 7969741118750436147220) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440961) (lf 7969930297422576746566) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677910173) (lf 918820090991411228) (lf 106113677910173) (lf 106113677910173)) (node (lf 1613893) (lf 999913474740699216) (lf 1613893) (lf 1613893)) (node (lf 123709622460577) (lf 7305766418486741418004) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1269899) (lf 3441021) (lf 1269899) (lf 1269899)) (node (lf 11611234467) (lf 981901273039798312) (lf 11611234467) (lf 11611234467)) (node (lf 44535388872717) (lf 8560009900915381501960) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735087) (lf 7969876227838769135638) (lf 8523735087) (lf 8523735087))) (node (node (lf 14027202705) (lf 94567328710700) (lf 14027202705) (lf 14027202705)) (node (lf 4362477585) (lf 1008906378532159542) (lf 4362477585) (lf 4362477585)) (node (lf 14295916739) (lf 7231790286609372577804) (lf 14295916739) (lf 14295916739)) (node (lf 1007725) (lf 828753601907441700) (lf 1007725) (lf 1007725))) (node (node (lf 14698111123) (lf 1117004865827602443) (lf 14698111123) (lf 14698111123)) (node (lf 104466222563482) (lf 136347898544200) (lf 104466222563482) (lf 104466222563482)) (node (lf 12765696389844703002698) (lf 5903633724897170210836) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178785) (lf 7969885249331675054128) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7158066364012550996100) (lf 3473749) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 8265123215508996046876) (lf 11208532131) (lf 11208532131)) (node (lf 12027628456416746422278) (lf 5682263782215928414216) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61029942616135) (lf 8560226080294565445652) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112711552835717) (lf 136348502523915) (lf 112711552835717) (lf 112711552835717)) (node (lf 11068532859376786292748) (lf 7527091331768779194412) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 990906280989769868) (lf 828755799051681800) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1657385143260282928) (lf 7969714100451206758426) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1220629) (lf 100064618414134) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 9150566945342316298294) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237829) (lf 6125012663782550487052) (lf 121510599237829) (lf 121510599237829)) (node (lf 3187075) (lf 7969885242734605287460) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682651) (lf 1117012563415990362) (lf 121506840682651) (lf 121506840682651)) (node (lf 96114251527134608588390430) (lf 8486484175180238897236) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 990912328639266970) (lf 7305604288900155785236) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3522857) (lf 1044942878038360132) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 11074117765) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 1035922479140667432) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57730333745223) (lf 5682272789415183171592) (lf 57730333745223) (lf 57730333745223)) (node (lf 135805189808295) (lf 7674566193072293806102) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433745) (lf 1035913683047514123) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 981879282807144492) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 1044936277747367944) (lf 14966989007) (lf 14966989007)) (node (lf 2023543) (lf 828755800662294560) (lf 2023543) (lf 2023543))) (node (node (lf 116558702747780) (lf 918839882200645643) (lf 116558702747780) (lf 116558702747780)) (node (lf 105015777091751) (lf 918839885556187200) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564253847) (lf 7969732107153134878732) (lf 14564253847) (lf 14564253847)) (node (lf 3326217) (lf 1044936279760633894) (lf 3326217) (lf 3326217))) (node (node (lf 8117414157133615939724) (lf 136347898544139) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691389105) (lf 1117015861346893920) (lf 106115691389105) (lf 106115691389105)) (node (lf 105785658228184424664121374) (lf 7010501419716539875348) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3473717) (lf 7674737351848366751806) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2751602697) (lf 3506545) (lf 2751602697) (lf 2751602697)) (node (lf 26940786663433) (lf 1035933474257109032) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 828747002958528520) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 828759098526138390) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5435957261) (lf 116557561364520) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 9150566939844758159404) (lf 12819226795) (lf 12819226795)) (node (lf 53331750363153) (lf 7969930263337716285448) (lf 53331750363153) (lf 53331750363153)) (node (lf 206716307161176) (lf 1071957877122252832) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5972860937) (lf 123151745351687) (lf 5972860937) (lf 5972860937)) (node (lf 9076653868811560468630) (lf 981896874993221704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769429) (lf 909828289194442764) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293463) (lf 936849888971980842) (lf 3293463) (lf 3293463))) (node (node (lf 12819112095) (lf 8043555121041219354652) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933595480224) (lf 101165002874900) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1585320401457315872) (lf 828759098391920660) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3547567) (lf 8560262136579375169606) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90117) (lf 3162439) (lf 8781695132953935151192) (lf 90117)) (node (lf 12819095703) (lf 7822239228152575868956) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 101166076616740) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212065) (lf 8560081965106489327636) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 79174032212100) (lf 3408249) (lf 79174032212100) (lf 79174032212100)) (node (lf 57727112224777) (lf 119852807815208) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893214411) (lf 6051252706886319079432) (lf 13893214411) (lf 13893214411)) (node (lf 1949898) (lf 855785094336987158) (lf 1949898) (lf 1949898))) (node (node (lf 5436088337) (lf 126452897726504) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715651750) (lf 9150620983040286703660) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123159329751244) (lf 8781623031379431981064) (lf 123159329751244) (lf 123159329751244)) (node (lf 136905775325369) (lf 7969876233336327274528) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1261056276323008520) (lf 136348502523976) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 16644513974) (lf 1035944469373550664) (lf 16644513974) (lf 16644513974)) (node (lf 66526963769417) (lf 7674728317161321299980) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162395) (lf 855785096081817648) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597573) (lf 3457357) (lf 1597573) (lf 1597573)) (node (lf 123708011454621) (lf 1116978477548503068) (lf 123708011454621) (lf 123708011454621)) (node (lf 117111747289283) (lf 5903588682303826657288) (lf 117111747289283) (lf 117111747289283)) (node (lf 9445746397716005191840) (lf 7305793440084505690132) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 80999653353768227677749252) (lf 3383707) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400995) (lf 1008926169741606952) (lf 1400995) (lf 1400995)) (node (lf 12249124497688531337228) (lf 7674584199774221926408) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7449976913) (lf 7969930271034297679894) (lf 7449976913) (lf 7449976913))) (node (node (lf 1812127763) (lf 981879282806915083) (lf 1812127763) (lf 1812127763)) (node (lf 105564995961004) (lf 8043699250522946633782) (lf 105564995961004) (lf 105564995961004)) (node (lf 14698569923) (lf 8191020978444014092300) (lf 14698569923) (lf 14698569923)) (node (lf 17181671612) (lf 7969759141945038684196) (lf 17181671612) (lf 17181671612))) (node (node (lf 15944730714125) (lf 1008922874092453972) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548461) (lf 954875279644983372) (lf 1548461) (lf 1548461)) (node (lf 122610379350219) (lf 7010438369321756573716) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227941) (lf 8191327243009885143088) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3440987) (lf 4630585349) (lf 4630585349)) (node (lf 12013887651) (lf 9150593952646429409308) (lf 12013887651) (lf 12013887651)) (node (lf 13893165251) (lf 6493920521460625080328) (lf 13893165251) (lf 13893165251)) (node (lf 108203214782563847118798886) (lf 8560289130689348747284) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7527046286980976582794) (lf 864776894657298443) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390292621) (lf 819749698637578284) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 7674638242969750470664) (lf 5436465223) (lf 5436465223)) (node (lf 974899) (lf 1044936278955327514) (lf 974899) (lf 974899))) (node (node (lf 172037) (lf 954863182198259723) (lf 172037) (lf 172037)) (node (lf 169328146415636) (lf 1035927978309894198) (lf 169328146415636) (lf 169328146415636)) (node (lf 990910679573217428) (lf 7969687071156861091852) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3318163) (lf 7305703377987562766374) (lf 3318163) (lf 3318163))) (node (node (lf 121506572230797) (lf 1035951068658057312) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819292335) (lf 1008922873220038740) (lf 12819292335) (lf 12819292335)) (node (lf 14832853149) (lf 6493974571253223391252) (lf 14832853149) (lf 14832853149)) (node (lf 3309867) (lf 1071965575314260038) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3539297) (lf 1105927) (lf 1105927)) (node (lf 100617059360931) (lf 918834384642424872) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535120437257) (lf 6493929528659879837704) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108016365720617126) (lf 6493992586751244533782) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1302663) (lf 94560953106443) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 7822338316140471222316) (lf 3154468903) (lf 3154468903)) (node (lf 14966972615) (lf 8191210127429340741640) (lf 14966972615) (lf 14966972615)) (node (lf 8523800631) (lf 7674638256163890004000) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282159251) (lf 981890281211904064) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669463) (lf 954868682575216704) (lf 135802102669463) (lf 135802102669463)) (node (lf 14966907031) (lf 7453232280287582666764) (lf 14966907031) (lf 14966907031)) (node (lf 3326221) (lf 7674737338654227218470) (lf 3326221) (lf 3326221))) (node (node (lf 2214846487) (lf 918820090991149084) (lf 2214846487) (lf 2214846487)) (node (lf 141300197744801) (lf 936823497538797576) (lf 141300197744801) (lf 141300197744801)) (node (lf 123710025195679) (lf 6494001592850987663380) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522871) (lf 8191246189211708604484) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548871) (lf 3293511) (lf 548871) (lf 548871)) (node (lf 1318945) (lf 864776895194464284) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 114361558327376) (lf 13356277955) (lf 13356277955)) (node (lf 141302345490641) (lf 891813891221798932) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 9664798852) (lf 3506553) (lf 9664798852) (lf 9664798852)) (node (lf 10920940892388331929608) (lf 8456306728) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14698537163) (lf 7010483398720960593928) (lf 14698537163) (lf 14698537163)) (node (lf 15973564586) (lf 972878684648833046) (lf 15973564586) (lf 15973564586))) (node (node (lf 11879456909) (lf 136347495235595) (lf 11879456909) (lf 11879456909)) (node (lf 3288719401) (lf 7822284278442500816950) (lf 3288719401) (lf 3288719401)) (node (lf 123159329751184) (lf 5903624713299868942348) (lf 123159329751184) (lf 123159329751184)) (node (lf 136904835801273) (lf 8560181050895361425440) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10404368998033136959498) (lf 8456306699) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819341467) (lf 1117012562409111624) (lf 12819341467) (lf 12819341467)) (node (lf 15101272277) (lf 8560181039900245147660) (lf 15101272277) (lf 15101272277)) (node (lf 3326235) (lf 936849889374634032) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597575) (lf 3211601) (lf 1597575) (lf 1597575)) (node (lf 1008911880453079184) (lf 9150503880653881835548) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 117111747289221) (lf 828739306377019400) (lf 117111747289221) (lf 117111747289221)) (node (lf 15637979301) (lf 7674737328758622568468) (lf 15637979301) (lf 15637979301))) (node (node (lf 86321394720901) (lf 3539327) (lf 86321394720901) (lf 86321394720901)) (node (lf 24741897609229) (lf 1035951066443415592) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 828753600028393480) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449747505) (lf 8560262110191096102934) (lf 7449747505) (lf 7449747505))) (node (node (lf 14161191059) (lf 1008900883859898412) (lf 14161191059) (lf 14161191059)) (node (lf 105564995944592) (lf 8043735279319965663286) (lf 105564995944592) (lf 105564995944592)) (node (lf 1531272257522515988) (lf 6051207673089068548108) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 14093884496544902398014) (lf 7969786163542802956324) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1279039888305635348) (lf 1117009263874179083) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12684992669) (lf 981896877409255500) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066955) (lf 7969669061156398088212) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260711) (lf 909831590682116158) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483200005) (lf 3162463) (lf 2483200005) (lf 2483200005)) (node (lf 10773096719422698307588) (lf 819749693805658152) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535120453701) (lf 7305577260705321746440) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777063) (lf 6051252714582900473878) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 385055) (lf 954848891969896476) (lf 385055) (lf 385055)) (node (lf 103915728511117) (lf 8043645201829859950636) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989323) (lf 855785093397463048) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 828752502127362080) (lf 811059) (lf 811059))) (node (node (lf 117108525670547) (lf 1035927978913873974) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633159703) (lf 1008911876090298432) (lf 65424633159703) (lf 65424633159703)) (node (lf 14967054547) (lf 6493974566855176880140) (lf 14967054547) (lf 14967054547)) (node (lf 3482023) (lf 855785095410728998) (lf 3482023) (lf 3482023))) (node (node (lf 103914654638221) (lf 123154363039840) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738356162593) (lf 8486511200076538052698) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832804045) (lf 7305631310497920057364) (lf 14832804045) (lf 14832804045)) (node (lf 3506477) (lf 999913478834339920) (lf 3506477) (lf 3506477)))) (node (node (node (lf 581639) (lf 3457383) (lf 581639) (lf 581639)) (node (lf 1035923583015338118) (lf 1035927976698888232) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333810761) (lf 7305586267904576503816) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274537) (lf 6494001593950499291158) (lf 7047274537) (lf 7047274537))) (node (node (lf 1695903) (lf 105557411561483) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 918828890439909420) (lf 7449468967) (lf 7449468967)) (node (lf 5436465229) (lf 8191237149027105013768) (lf 5436465229) (lf 5436465229)) (node (lf 16712130743) (lf 882806692772347936) (lf 16712130743) (lf 16712130743))) (node (node (lf 1543675913) (lf 105561572507659) (lf 1543675913) (lf 1543675913)) (node (lf 135802505322663) (lf 981890280339488832) (lf 135802505322663) (lf 135802505322663)) (node (lf 999917878626533526) (lf 7305676342096147333132) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3260687) (lf 8560226090190170095654) (lf 3260687) (lf 3260687))) (node (node (lf 4228112411) (lf 1035913683047612444) (lf 4228112411) (lf 4228112411)) (node (lf 106115288670369) (lf 101164466003980) (lf 106115288670369) (lf 106115288670369)) (node (lf 14967070879) (lf 7305658332095684329492) (lf 14967070879) (lf 14967070879)) (node (lf 3350935) (lf 8560226106682844512324) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3490121) (lf 286739) (lf 286739)) (node (lf 53330676293661) (lf 8265006121918684200988) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161600707) (lf 936857582399258694) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961569) (lf 999900282278887444) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 352267) (lf 3375485) (lf 352267) (lf 352267)) (node (lf 1342097980676988938) (lf 1035940071326973992) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 44535388921925) (lf 7674566185375712411656) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 7969849206241004863510) (lf 1957999) (lf 1957999))) (node (node (lf 14026940553) (lf 819749693805658123) (lf 14026940553) (lf 14026940553)) (node (lf 4362477613) (lf 918834384642572342) (lf 4362477613) (lf 4362477613)) (node (lf 6107586627) (lf 6493920523659648335884) (lf 6107586627) (lf 6107586627)) (node (lf 1121531562716496056) (lf 8191327234213792120864) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 120407060603027) (lf 1008918475777507404) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819194011) (lf 123153758814280) (lf 12819194011) (lf 12819194011)) (node (lf 136354476007636) (lf 7969930265536739541004) (lf 136354476007636) (lf 136354476007636)) (node (lf 3473693) (lf 1071957878195994672) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335443) (lf 3375445) (lf 1335443) (lf 1335443)) (node (lf 2885984291) (lf 8486457122796149047324) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 7674476113383164837896) (lf 1630279) (lf 1630279)) (node (lf 1605796) (lf 7674755343157132083220) (lf 1605796) (lf 1605796))) (node (node (lf 112711552868493) (lf 9060286475) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926403915789) (lf 126452293746728) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793800333) (lf 7969741112153366380552) (lf 121509793800333) (lf 121509793800333)) (node (lf 7047094321) (lf 6493974574551758274586) (lf 7047094321) (lf 7047094321))) (node (node (lf 12013756563) (lf 94566456066059) (lf 12013756563) (lf 12013756563)) (node (lf 417811) (lf 954863185017077814) (lf 417811) (lf 417811)) (node (lf 119311307530437) (lf 7674521151578461880332) (lf 119311307530437) (lf 119311307530437)) (node (lf 17248821441) (lf 999900283352629284) (lf 17248821441) (lf 17248821441))) (node (node (lf 88521223397525) (lf 1008926169741606923) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823216672815) (lf 9150621000632472748108) (lf 69823216672815) (lf 69823216672815)) (node (lf 999920078253867210) (lf 6125012668180596998164) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3408169) (lf 909834889216999492) (lf 3408169) (lf 3408169)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 954857684640038952) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 8191020976244990836744) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805726941383) (lf 7010483406417541988374) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187979) (lf 981870490002604060) (lf 1187979) (lf 1187979)) (node (lf 846773498580123788) (lf 864785694911365164) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449862223) (lf 936849886690279432) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 7674593220167616217120) (lf 2023603) (lf 2023603))) (node (node (lf 116558702747794) (lf 100064014286859) (lf 116558702747794) (lf 116558702747794)) (node (lf 105015777091763) (lf 7822338327135587500096) (lf 105015777091763) (lf 105015777091763)) (node (lf 16577716441) (lf 7969714092754625363980) (lf 16577716441) (lf 16577716441)) (node (lf 3178761) (lf 936849888703545382) (lf 3178761) (lf 3178761))) (node (node (lf 6936696433977169445004) (lf 1117019160754192486) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691421881) (lf 1035947769519194202) (lf 106115691421881) (lf 106115691421881)) (node (lf 1826911) (lf 8560009907512451268628) (lf 1826911) (lf 1826911)) (node (lf 3375413) (lf 1044957171689521246) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1630343) (lf 3408241) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 954868679756480552) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485877828) (lf 8191029983444245594120) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8121032777) (lf 7969741119849947774998) (lf 8121032777) (lf 8121032777))) (node (node (lf 1140957193) (lf 112155286634507) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 9150539918246993887276) (lf 12819243183) (lf 12819243183)) (node (lf 6510223437) (lf 8191246156226359771144) (lf 6510223437) (lf 6510223437)) (node (lf 2039929) (lf 972878685319921696) (lf 2039929) (lf 2039929))) (node (node (lf 5972877321) (lf 116557561364552) (lf 5972877321) (lf 5972877321)) (node (lf 9076653869361651925142) (lf 1035933475868033088) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568218308758) (lf 7453277316283856453644) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3211543) (lf 828759099868315690) (lf 3211543) (lf 3211543))) (node (node (lf 6375858207) (lf 774704902646890524) (lf 6375858207) (lf 6375858207)) (node (lf 7121298999747529801888) (lf 1071933685383413772) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 53332689952801) (lf 8191102047635353419796) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473729) (lf 8191291226307494019142) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1106053) (lf 3260747) (lf 1106053) (lf 1106053)) (node (lf 123705863954589) (lf 954848888547246108) (lf 123705863954589) (lf 123705863954589)) (node (lf 46734412161093) (lf 1044949471014486096) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345441441) (lf 7674701299961603538964) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1400971) (lf 3473789) (lf 1400971) (lf 1400971)) (node (lf 1417387) (lf 1008922871206674472) (lf 1417387) (lf 1417387)) (node (lf 12249124497688531386436) (lf 6125057697579801018376) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040911055) (lf 7674737329858134196246) (lf 16040911055) (lf 16040911055))) (node (node (lf 7674638256168252833928) (lf 918828891043889196) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 91880723694654925561987088) (lf 1035927976699035702) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14295916691) (lf 7305577262904345001996) (lf 14295916691) (lf 14295916691)) (node (lf 25502367852) (lf 7305658340891777351716) (lf 25502367852) (lf 25502367852))) (node (node (lf 8043492070650799079562) (lf 112158642372619) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 104466222497946) (lf 8043735291414593568844) (lf 104466222497946) (lf 104466222497946)) (node (lf 12765696389844703002650) (lf 6051207677487115059220) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3277089) (lf 8191246178216592326704) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1089541) (lf 3490133) (lf 1089541) (lf 1089541)) (node (lf 11476967587) (lf 8486484144393913319452) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 5903624711100845686792) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029942616103) (lf 8781587009179482718228) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112711552966797) (lf 9060728843) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068532857727317475340) (lf 7822239236948668891180) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 990904631520952460) (lf 7674611221371986198536) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1657385142991847472) (lf 828753601236353050) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 172051) (lf 100060390408203) (lf 172051) (lf 172051)) (node (lf 1466531) (lf 981884782781349942) (lf 1466531) (lf 1466531)) (node (lf 121510599237781) (lf 6272586616372495335436) (lf 121510599237781) (lf 121510599237781)) (node (lf 3195139) (lf 7969930278730879074340) (lf 3195139) (lf 3195139))) (node (node (lf 86322065875085) (lf 1117012562409111563) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732696719070564040734) (lf 9150566961834990714964) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 999919527894007962) (lf 7453178241490100633620) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162411) (lf 1071964475802632260) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3440993) (lf 13221601413) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 1116987273641295912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166964745) (lf 5903633718300100444168) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108016365787996358) (lf 7969714098252183502870) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 1695889) (lf 1116978478555529244) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 1008900880974020652) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 1071957875511640072) (lf 16040730831) (lf 16040730831)) (node (lf 8523817079) (lf 828759099197227040) (lf 8523817079) (lf 8523817079))) (node (node (lf 1237015) (lf 954868679756480519) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 8043735284817523802176) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577667223) (lf 8560027917512914272268) (lf 16577667223) (lf 16577667223)) (node (lf 3178765) (lf 1071957877524906022) (lf 3178765) (lf 3178765))) (node (node (lf 8117414155484147122316) (lf 774704900767809564) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691389089) (lf 1117019159881777254) (lf 106115691389089) (lf 106115691389089)) (node (lf 12913288357932668928030) (lf 7305649324896429572116) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3506485) (lf 7969885257028256448574) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4899086345) (lf 3539313) (lf 4899086345) (lf 4899086345)) (node (lf 57727649128487) (lf 1116998268757737512) (lf 57727649128487) (lf 57727649128487)) (node (lf 99739700883462732043010058) (lf 7305604282303086018568) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282196222757367775272) (lf 7231916392896497319958) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 2214731785) (lf 119852807553035) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 981879285223211052) (lf 16040452267) (lf 16040452267)) (node (lf 5436416017) (lf 8191291192222633558024) (lf 5436416017) (lf 5436416017)) (node (lf 206716307046488) (lf 7674701306558673305632) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 5972959241) (lf 123154362794056) (lf 5972959241) (lf 5972959241)) (node (lf 136902151184567) (lf 1035940071326974024) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510288981) (lf 936849886958714892) (lf 6510288981) (lf 6510288981)) (node (lf 3326231) (lf 972878685991010346) (lf 3326231) (lf 3326231))) (node (node (lf 14966595743) (lf 8264916049926136627228) (lf 14966595743) (lf 14966595743)) (node (lf 9445602264933327044768) (lf 936830094608564244) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1585320401457250336) (lf 7010555462912068419604) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178821) (lf 7969930299621600002122) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 155653) (lf 155653)) (node (lf 14966579351) (lf 8043600157037493141532) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 101166210834470) (lf 5033746499) (lf 5033746499)) (node (lf 123710025179345) (lf 8781442893991406600212) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 79174032212100) (lf 3424633) (lf 79174032212100) (lf 79174032212100)) (node (lf 57727649128457) (lf 123151745351720) (lf 57727649128457) (lf 57727649128457)) (node (lf 120410282221763) (lf 6125039683181291503624) (lf 120410282221763) (lf 120410282221763)) (node (lf 1949866) (lf 882806692101259286) (lf 1949866) (lf 1949866))) (node (node (lf 5436219409) (lf 126450682626059) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 1035922480751755308) (lf 1450033) (lf 1450033)) (node (lf 1008921229322190992) (lf 8560289124092278980616) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303956185305) (lf 8560172043696106668064) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1269787) (lf 136348770959432) (lf 1269787) (lf 1269787)) (node (lf 136352328261814) (lf 1117009263874179144) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510288969) (lf 7969876222341210996748) (lf 6510288969) (lf 6510288969)) (node (lf 3195163) (lf 882806693846089776) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1138823) (lf 3490125) (lf 1138823) (lf 1138823)) (node (lf 864779649745649808) (lf 85770363273244) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13758931139) (lf 6051162634893771505672) (lf 13758931139) (lf 13758931139)) (node (lf 9445746397716005126304) (lf 7674728321559367811092) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 81000833945388945089052676) (lf 3408255) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 1035947767908483112) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 7969732104954111623176) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976881) (lf 8191291199919214952470) (lf 7449976881) (lf 7449976881))) (node (node (lf 10134659219) (lf 981879286095626284) (lf 10134659219) (lf 10134659219)) (node (lf 97318457409680) (lf 8265060179407863906358) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698569875) (lf 8559955859918876213260) (lf 14698569875) (lf 14698569875)) (node (lf 69826438225983) (lf 828759099465662500) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143888187405) (lf 1035944471588290644) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548445) (lf 8265123241897275113548) (lf 1548445) (lf 1548445)) (node (lf 122610379350171) (lf 7231799298206673846292) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162407) (lf 8781623053369664536624) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3473755) (lf 1409392645) (lf 1409392645)) (node (lf 801734203301724323) (lf 1008892086894460956) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 15503777987) (lf 828743704423596040) (lf 15503777987) (lf 15503777987)) (node (lf 108203214755541699262988326) (lf 5903651740395191353366) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 7527046286980775231620) (lf 85770967253020) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 95119232770189) (lf 864785691287486508) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 7969786148149640167432) (lf 6376005711) (lf 6376005711)) (node (lf 1007699) (lf 7305793443383040573466) (lf 1007699) (lf 1007699))) (node (node (lf 696341) (lf 981884780365135883) (lf 696341) (lf 696341)) (node (lf 20669825044) (lf 1116992771602710582) (lf 20669825044) (lf 20669825044)) (node (lf 972894631594852500) (lf 6051252709085342334988) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3326211) (lf 7674638259462424887334) (lf 3326211) (lf 3326211))) (node (node (lf 88521223348365) (lf 1035951066443415563) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819292319) (lf 9150621005030519259220) (lf 12819292319) (lf 12819292319)) (node (lf 15101305045) (lf 828750302298767380) (lf 15101305045) (lf 15101305045)) (node (lf 3391789) (lf 936859785516154954) (lf 3391789) (lf 3391789)))) (node (node (node (lf 73735) (lf 3359079) (lf 73735) (lf 73735)) (node (lf 127005875298467) (lf 954863182198259752) (lf 127005875298467) (lf 127005875298467)) (node (lf 57730333745221) (lf 828744803935240200) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 7305649325995941199894) (lf 1908841) (lf 1908841))) (node (node (lf 1433735) (lf 100064618266664) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 8043699245025388494892) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 7305793433487435923464) (lf 16040714439) (lf 16040714439)) (node (lf 7986798647) (lf 7969786161343779700768) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282224791) (lf 1008911876090232843) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841239) (lf 8265123235300205346880) (lf 105015642841239) (lf 105015642841239)) (node (lf 16577716375) (lf 8560036924712169029644) (lf 16577716375) (lf 16577716375)) (node (lf 3162383) (lf 7969885243834116915238) (lf 3162383) (lf 3162383))) (node (node (lf 4228128799) (lf 954848888546983964) (lf 4228128799) (lf 4228128799)) (node (lf 106115557171377) (lf 666609718919331852) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321423) (lf 828753600833699860) (lf 15101321423) (lf 15101321423)) (node (lf 3162431) (lf 8560181070686570725444) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 155659) (lf 155659)) (node (lf 6509830175) (lf 7527136358968959959068) (lf 6509830175) (lf 6509830175)) (node (lf 13624713411) (lf 118759604838488) (lf 13624713411) (lf 13624713411)) (node (lf 123710025113761) (lf 909828289731313684) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1138699) (lf 3539321) (lf 1138699) (lf 1138699)) (node (lf 10920940892388331913224) (lf 954875276826345512) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14698504387) (lf 7231844327605877866504) (lf 14698504387) (lf 14698504387)) (node (lf 893005) (lf 1044936278686892054) (lf 893005) (lf 893005))) (node (node (lf 14026940557) (lf 9060728872) (lf 14026940557) (lf 14026940557)) (node (lf 4362477615) (lf 8043645207327418089526) (lf 4362477615) (lf 4362477615)) (node (lf 123159329734800) (lf 6051198665889813790732) (lf 123159329734800) (lf 123159329734800)) (node (lf 1153058410315186392) (lf 7969930276531855818784) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10671595675) (lf 9329164360) (lf 10671595675) (lf 10671595675)) (node (lf 12684976283) (lf 119855223881800) (lf 12684976283) (lf 12684976283)) (node (lf 16711885013) (lf 8781541968785162420236) (lf 16711885013) (lf 16711885013)) (node (lf 3375389) (lf 972878686393663536) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204363) (lf 3244369) (lf 1204363) (lf 1204363)) (node (lf 1008911880453062800) (lf 918820094346887196) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13758931077) (lf 7231754255613330292744) (lf 13758931077) (lf 13758931077)) (node (lf 1900740) (lf 7969885233938512265236) (lf 1900740) (lf 1900740))) (node (node (lf 95117487743109) (lf 9060024331) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055082509) (lf 1117015860944044072) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 7231871349203642138632) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315726417) (lf 8560289131788860375062) (lf 7315726417) (lf 7315726417))) (node (node (lf 10403111059) (lf 1035922479140667403) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 8265096208204882935862) (lf 1466419) (lf 1466419)) (node (lf 12544182333624451366932) (lf 6272568601973985820684) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 14093884496544365527102) (lf 8560081973902582349860) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1279039888305635340) (lf 116557293273172) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1564735) (lf 8486511192379956658252) (lf 1564735) (lf 1564735)) (node (lf 122610245066907) (lf 8191029990041315360788) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309863) (lf 972881985465417790) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3211615) (lf 4630683653) (lf 4630683653)) (node (lf 11611185315) (lf 864785690750451752) (lf 11611185315) (lf 11611185315)) (node (lf 48933166964805) (lf 7453151213295266594824) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805324288199) (lf 6125039690877872898070) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 647199) (lf 954848888546885643) (lf 647199) (lf 647199)) (node (lf 103915460010125) (lf 8265006130714777223212) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731147) (lf 882806691161735176) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 7969732118148251156512) (lf 679987) (lf 679987))) (node (node (lf 117108525670533) (lf 1035927976698888203) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512784544503578662) (lf 1035933474257174592) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564352199) (lf 828750301761896460) (lf 14564352199) (lf 14564352199)) (node (lf 3514795) (lf 882806693175001126) (lf 3514795) (lf 3514795))) (node (node (lf 121506840682637) (lf 123153758814219) (lf 121506840682637) (lf 121506840682637)) (node (lf 175926223028272) (lf 9150593986731289870426) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832803997) (lf 7674566191972782178324) (lf 14832803997) (lf 14832803997)) (node (lf 3178801) (lf 1044949475108126800) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122439) (lf 3342697) (lf 1122439) (lf 1122439)) (node (lf 1035927981061849222) (lf 1116992771199516712) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852041) (lf 7453160220494521352200) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500755017) (lf 828753600967917590) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695919) (lf 9060286504) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 8043735273822407524396) (lf 7449600047) (lf 7449600047)) (node (lf 5436465225) (lf 8560172030501967134728) (lf 5436465225) (lf 5436465225)) (node (lf 2023655) (lf 891813892027105312) (lf 2023655) (lf 2023655))) (node (node (lf 5972877333) (lf 105562445430848) (lf 5972877333) (lf 5972877333)) (node (lf 135802505322647) (lf 8486511185782886891584) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568621060246) (lf 7453250294686092181516) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3293455) (lf 8191327237512327004198) (lf 3293455) (lf 3293455))) (node (node (lf 6375596059) (lf 1116978477548240924) (lf 6375596059) (lf 6375596059)) (node (lf 141300197695665) (lf 855760903269236748) (lf 141300197695665) (lf 141300197695665)) (node (lf 1008928926708908190) (lf 7453232284685629177876) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375425) (lf 8191327254005001420868) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548883) (lf 3162443) (lf 548883) (lf 548883)) (node (lf 6510092321) (lf 8486367050803601473564) (lf 6510092321) (lf 6510092321)) (node (lf 14161633475) (lf 936859781422514250) (lf 14161633475) (lf 14161633475)) (node (lf 123709890896033) (lf 1044936278552674324) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 614411) (lf 3391869) (lf 614411) (lf 614411)) (node (lf 1342097980609806346) (lf 1117004865827602472) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 44535388921869) (lf 7969714090555602108424) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735143) (lf 7305793441184017317910) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879587985) (lf 864785690750451723) (lf 11879587985) (lf 11879587985)) (node (lf 3288702993) (lf 954863182198407222) (lf 3288702993) (lf 3288702993)) (node (lf 1745107) (lf 828743704692031500) (lf 1745107) (lf 1745107)) (node (lf 1040507) (lf 8560262115688654241824) (lf 1040507) (lf 1040507))) (node (node (lf 14698127515) (lf 1035940071326973963) (lf 14698127515) (lf 14698127515)) (node (lf 12013887643) (lf 1117019159478976584) (lf 12013887643) (lf 12013887643)) (node (lf 1794139) (lf 8191327223218675843084) (lf 1794139) (lf 1794139)) (node (lf 3490077) (lf 7674728336952530599984) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 2886000675) (lf 9150539909450900865052) (lf 2886000675) (lf 2886000675)) (node (lf 56629748359235) (lf 8559919828922833928200) (lf 56629748359235) (lf 56629748359235)) (node (lf 15570862244) (lf 7969930269934786052116) (lf 15570862244) (lf 15570862244))) (node (node (lf 95118293049477) (lf 123154362793995) (lf 95118293049477) (lf 95118293049477)) (node (lf 11068262641749675245580) (lf 136347898544168) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 990906280989769924) (lf 8191102041038283653128) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1657385143260479568) (lf 828750302701420570) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 14161240211) (lf 864791188308672523) (lf 14161240211) (lf 14161240211)) (node (lf 1499315) (lf 8265123229802647207990) (lf 1499315) (lf 1499315)) (node (lf 119311307530389) (lf 7969669056758351577100) (lf 119311307530389) (lf 119311307530389)) (node (lf 141303889002688) (lf 1044936279626416164) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 88521223397517) (lf 1008926172627337306) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823216672799) (lf 1035940072937799756) (lf 69823216672799) (lf 69823216672799)) (node (lf 999920078253867162) (lf 828747003763834900) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3424553) (lf 936856486981271620) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221568645) (lf 3342687) (lf 13221568645) (lf 13221568645)) (node (lf 56628540153895) (lf 981879282806915112) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729796874311) (lf 8559955857719852957704) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805726941351) (lf 7231844335302459260950) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187975) (lf 1008892087498440732) (lf 1187975) (lf 1187975)) (node (lf 846771849111306380) (lf 918828887084433452) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027448523) (lf 972878683709308936) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 7969741125347505913888) (lf 1728691) (lf 1728691))) (node (node (lf 116558232961156) (lf 105562176553024) (lf 116558232961156) (lf 116558232961156)) (node (lf 101717107957927) (lf 8265060184905422045248) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967054487) (lf 6125057699778824273932) (lf 14967054487) (lf 14967054487)) (node (lf 3211529) (lf 972878685722574886) (lf 3211529) (lf 3211529))) (node (node (lf 8117288054694580748428) (lf 126452293746699) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691421873) (lf 1117012562812010586) (lf 106115691421873) (lf 106115691421873)) (node (lf 69825498701915) (lf 6125057704176870785044) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391797) (lf 1071984267011932264) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122313) (lf 3457393) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 981890277923356712) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877768) (lf 8559964864919107715080) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8121032745) (lf 8191102048734865047574) (lf 8121032745) (lf 8121032745))) (node (node (lf 2214731789) (lf 116557292929064) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 954857687458938924) (lf 16040468655) (lf 16040468655)) (node (lf 5436448785) (lf 8560181037701221892104) (lf 5436448785) (lf 5436448785)) (node (lf 1693419988264484952) (lf 999900283084193824) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 2214764553) (lf 119855827861576) (lf 2214764553) (lf 2214764553)) (node (lf 9076626847213796245654) (lf 1116998269160849472) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 7969786150348663422988) (lf 1777753) (lf 1777753)) (node (lf 3227927) (lf 7969786166841337839658) (lf 3227927) (lf 3227927))) (node (node (lf 10805829787) (lf 7527046286976412385308) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933595545776) (lf 720657312494387220) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 53332287299617) (lf 8560036929110215540756) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506497) (lf 8560226107782356140102) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 1138821) (lf 1138821)) (node (lf 123708011454623) (lf 981870486714122268) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926090784102505085681668) (lf 5460866824533992112136) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 141302345375905) (lf 7969849205141493235732) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1663115) (lf 3506557) (lf 1663115) (lf 1663115)) (node (lf 11745452195) (lf 1035944469373550632) (lf 11745452195) (lf 11745452195)) (node (lf 12248998395249496195084) (lf 6493992579054663139336) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16040911023) (lf 7969885235038023893014) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 918828887084204043) (lf 1204243) (lf 1204243)) (node (lf 106114751783085) (lf 1116992771199664182) (lf 106114751783085) (lf 106114751783085)) (node (lf 1794259) (lf 7453151215494289850380) (lf 1794259) (lf 1794259)) (node (lf 2105565) (lf 7969741127546529169444) (lf 2105565) (lf 2105565))) (node (node (lf 1286173) (lf 981901276059746388) (lf 1286173) (lf 1286173)) (node (lf 103366039781530) (lf 8265096220299510841420) (lf 103366039781530) (lf 103366039781530)) (node (lf 12765696389844702937114) (lf 6124994653782087483412) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326241) (lf 7969903263730184568880) (lf 3326241) (lf 3326241)))) (node (node (node (lf 872488965) (lf 3539285) (lf 872488965) (lf 872488965)) (node (lf 12013838499) (lf 9150566931048665137180) (lf 12013838499) (lf 12013838499)) (node (lf 12027736542807803314182) (lf 6051198663690790535176) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 57731273252903) (lf 8191327227616722354196) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 6346382602072256233604) (lf 85771235426332) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068532859376786243596) (lf 8043600165833586163756) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 990906280989720716) (lf 828759097586614280) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1657384043480219696) (lf 7453250302382673575962) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1946329107) (lf 100064886849590) (lf 1946329107) (lf 1946329107)) (node (lf 1466515) (lf 9150593966940080570422) (lf 1466515) (lf 1466515)) (node (lf 119311307415701) (lf 828747003226963980) (lf 119311307415701) (lf 119311307415701)) (node (lf 3219847) (lf 8191327236412815376420) (lf 3219847) (lf 3219847))) (node (node (lf 103914386186389) (lf 1117012563684425818) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953575607) (lf 981901275455766612) (lf 12953575607) (lf 12953575607)) (node (lf 15101305051) (lf 7969687075554907602964) (lf 15101305051) (lf 15101305051)) (node (lf 3195179) (lf 936857586492899398) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 3473761) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120682653817520134) (lf 94566456066088) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259986953) (lf 6051207670890045292552) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108016365787996326) (lf 8191075027137100775446) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1302667) (lf 1116978477548142603) (lf 1302667) (lf 1302667)) (node (lf 3288719399) (lf 1035922479140896812) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 7305766411889671651336) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 7010555469509138186272) (lf 8121147495) (lf 8121147495))) (node (node (lf 3691175955) (lf 954868679756480523) (lf 3691175955) (lf 3691175955)) (node (lf 135802505339063) (lf 8265096213702441074752) (lf 135802505339063) (lf 135802505339063)) (node (lf 14967005383) (lf 6272640659568023879692) (lf 14967005383) (lf 14967005383)) (node (lf 3195149) (lf 7305793449980110340134) (lf 3195149) (lf 3195149))) (node (node (lf 8117414157133615890572) (lf 819740897712603164) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 141300197744825) (lf 666607519896076296) (lf 141300197744825) (lf 141300197744825)) (node (lf 12913288357382577569822) (lf 7674584206371291693076) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3522869) (lf 7969930293024530235454) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4899282953) (lf 3359091) (lf 4899282953) (lf 4899282953)) (node (lf 57727112241161) (lf 105561572507688) (lf 57727112241161) (lf 57727112241161)) (node (lf 12175202411205714526218) (lf 7453178234893030866952) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16712016103) (lf 7305703369191469744150) (lf 16712016103) (lf 16712016103))) (node (node (lf 3288473609) (lf 123154362794024) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 8486511174787770613804) (lf 12819226791) (lf 12819226791)) (node (lf 101553310987325458780586000) (lf 8560226073697495678984) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141303956299961) (lf 7969849211738563002400) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1261025489326342152) (lf 126452897726536) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 12886417590) (lf 1117004865827602504) (lf 12886417590) (lf 12886417590)) (node (lf 66526426865737) (lf 972878683977744396) (lf 66526426865737) (lf 66526426865737)) (node (lf 3408153) (lf 999900283755282474) (lf 3408153) (lf 3408153))) (node (node (lf 10671579287) (lf 9150359765465805717532) (lf 10671579287) (lf 10671579287)) (node (lf 9445602263833815416992) (lf 972858891627593748) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1585320401054597152) (lf 7305703368091958116372) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195205) (lf 8191327260602071187536) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 286725) (lf 286725)) (node (lf 14966841503) (lf 8264961085922410414108) (lf 14966841503) (lf 14966841503)) (node (lf 5570617411) (lf 936839990213214246) (lf 5570617411) (lf 5570617411)) (node (lf 141302345490649) (lf 855785094202769428) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 9195012228) (lf 3449251) (lf 9195012228) (lf 9195012228)) (node (lf 10920940892388331929636) (lf 126450682888232) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 13758980291) (lf 6493974564656153624584) (lf 13758980291) (lf 13758980291)) (node (lf 15973564586) (lf 891813891356016662) (lf 15973564586) (lf 15973564586))) (node (node (lf 9731940489) (lf 126453166161960) (lf 9731940489) (lf 9731940489)) (node (lf 26941189365801) (lf 1116987274044571692) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912791199888) (lf 5534689831825006821388) (lf 114912791199888) (lf 114912791199888)) (node (lf 141303956185273) (lf 7674737335355692335136) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10404098780955983101962) (lf 8456306695) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 16644571321) (lf 116556688949320) (lf 16644571321) (lf 16644571321)) (node (lf 8120967257) (lf 7453376395475658784780) (lf 8120967257) (lf 8120967257)) (node (lf 3244315) (lf 891813893100847152) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1204359) (lf 3539277) (lf 1204359) (lf 1204359)) (node (lf 1008894837821505680) (lf 7822338307344378200092) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14295802051) (lf 6124949611188743929864) (lf 14295802051) (lf 14295802051)) (node (lf 9445746397715736690848) (lf 7969876226739257507860) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 81000834017446539126980612) (lf 3441023) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 1117012562409111592) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 8560027915313891016712) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449944145) (lf 8560226081394077073430) (lf 7449944145) (lf 7449944145))) (node (node (lf 10403094675) (lf 1008900883591462956) (lf 10403094675) (lf 10403094675)) (node (lf 864788446912544912) (lf 9150503894947532996662) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1744981) (lf 8781316788803793485836) (lf 1744981) (lf 1744981)) (node (lf 14093884496544902529118) (lf 7305703376888051138596) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10477894764999764770828) (lf 1035944469373550603) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953559213) (lf 8486484170782192386124) (lf 12953559213) (lf 12953559213)) (node (lf 121510733439179) (lf 7305586274501646270484) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211559) (lf 8781695110963702595632) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 9150620974244193681436) (lf 1351717) (lf 1351717)) (node (lf 15503843527) (lf 7010429355525432049672) (lf 15503843527) (lf 15503843527)) (node (lf 135805726957799) (lf 7305604289999667413014) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 253969) (lf 85766739034123) (lf 253969) (lf 253969)) (node (lf 103915728511141) (lf 7527136367765052981292) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449747535) (lf 8560081958509419560968) (lf 7449747535) (lf 7449747535)) (node (lf 1007667) (lf 6125057710773940551712) (lf 1007667) (lf 1007667))) (node (node (lf 5704491029) (lf 1008906381149601846) (lf 5704491029) (lf 5704491029)) (node (lf 1499191) (lf 918839882200711232) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 6125039685380314759180) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3350935) (lf 7969786164642314584102) (lf 3350935) (lf 3350935))) (node (node (lf 103914654638229) (lf 1117015861950873696) (lf 103914654638229) (lf 103914654638229)) (node (lf 864796144030826654) (lf 1035944470984310868) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305037) (lf 7010483405318030360596) (lf 15101305037) (lf 15101305037)) (node (lf 3440941) (lf 1044946176573243466) (lf 3440941) (lf 3440941)))) (node (node (node (lf 188423) (lf 3408231) (lf 188423) (lf 188423)) (node (lf 127005875364007) (lf 981884780365135912) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166948361) (lf 7010438362724686807048) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121032807) (lf 7674584207470803320854) (lf 8121032807) (lf 8121032807))) (node (node (lf 1695879) (lf 100059182333963) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 8265060173910305767468) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 7674728314962298044424) (lf 16040845519) (lf 16040845519)) (node (lf 16712130791) (lf 8560081971703559094304) (lf 16712130791) (lf 16712130791))) (node (node (lf 819742003734659206) (lf 1035933474257109003) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 100617327796375) (lf 8486484164185122619456) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577519767) (lf 8781397853597086302220) (lf 16577519767) (lf 16577519767)) (node (lf 3211535) (lf 8560181054193896308774) (lf 3211535) (lf 3211535))) (node (node (lf 6375612447) (lf 981870486713860124) (lf 6375612447) (lf 6375612447)) (node (lf 106115557171361) (lf 693631316683603980) (lf 106115557171361) (lf 106115557171361)) (node (lf 15101321375) (lf 7010510426915794632724) (lf 15101321375) (lf 15101321375)) (node (lf 3277119) (lf 7969903274725300846660) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 286731) (lf 3408201) (lf 286731) (lf 286731)) (node (lf 4362346525) (lf 7822284264148849655836) (lf 4362346525) (lf 4362346525)) (node (lf 14161584323) (lf 936853184352747582) (lf 14161584323) (lf 14161584323)) (node (lf 141302345490593) (lf 936849887495585812) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 106507) (lf 3187075) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 981896874993221672) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 7305631303900850290696) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 892973) (lf 1071957876451164182) (lf 892973) (lf 892973))) (node (node (lf 10805715081) (lf 8456044555) (lf 10805715081) (lf 10805715081)) (node (lf 35737416605737) (lf 9150449851752004452406) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728595) (lf 6124985642184786214924) (lf 1728595) (lf 1728595)) (node (lf 1153058410315186360) (lf 8191291205416773091360) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 120407194837147) (lf 954875276826345483) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819259563) (lf 1035951066443415624) (lf 12819259563) (lf 12819259563)) (node (lf 16711950553) (lf 7969903243938975268876) (lf 16711950553) (lf 16711950553)) (node (lf 3391773) (lf 999900284157935664) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335435) (lf 3260753) (lf 1335435) (lf 1335435)) (node (lf 1335331) (lf 8043735265026314502172) (lf 1335331) (lf 1335331)) (node (lf 14295801989) (lf 7305541231908302716936) (lf 14295801989) (lf 14295801989)) (node (lf 1900708) (lf 8191246162823429537812) (lf 1900708) (lf 1900708))) (node (node (lf 95118293082253) (lf 100064618266635) (lf 95118293082253) (lf 95118293082253)) (node (lf 59926672416805) (lf 123153758814248) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724033677) (lf 7305658325498614562824) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315726385) (lf 6051252716781923729434) (lf 7315726385) (lf 7315726385))) (node (node (lf 12013723795) (lf 1116987273641295883) (lf 12013723795) (lf 12013723795)) (node (lf 450611) (lf 8486457137089800208438) (lf 450611) (lf 450611)) (node (lf 1531270608053633044) (lf 6493929530858903093260) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17249018081) (lf 936849888569327652) (lf 17249018081) (lf 17249018081))) (node (node (lf 1279038238836817932) (lf 116556688949259) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823350956087) (lf 9150593979034708475980) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245001371) (lf 8559964871516177481748) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326247) (lf 1071961177267748926) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9463472261) (lf 3244383) (lf 9463472261) (lf 9463472261)) (node (lf 11611185285) (lf 94562832187432) (lf 11611185285) (lf 11611185285)) (node (lf 57729259987013) (lf 7674512142180183867400) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805324288167) (lf 6493974572352735019030) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 647215) (lf 954848892238331932) (lf 647215) (lf 647215)) (node (lf 846773498580123812) (lf 8486367059599694495788) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6375989319) (lf 891813890416492552) (lf 6375989319) (lf 6375989319)) (node (lf 13651140118577370775602) (lf 6494001599448057430048) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 85771907383428) (lf 1116992772206690358) (lf 85771907383428) (lf 85771907383428)) (node (lf 11437512784544503578646) (lf 1116998268757803072) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564352151) (lf 7010483400919983849484) (lf 14564352151) (lf 14564352151)) (node (lf 3547567) (lf 891813892429758502) (lf 3547567) (lf 3547567))) (node (node (lf 103914386137229) (lf 1117019160485757030) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926223028256) (lf 1008926171754922074) (lf 175926223028256) (lf 175926223028256)) (node (lf 14832738461) (lf 7969714097152671875092) (lf 14832738461) (lf 14832738461)) (node (lf 3211569) (lf 1044953873154637912) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1237127) (lf 3285391) (lf 1237127) (lf 1237127)) (node (lf 1035927981531652230) (lf 100064014286888) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729796874249) (lf 7674521149379438624776) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500754985) (lf 7305658333195195957270) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7600842271574581133446) (lf 4832165899) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 8265096202707324796972) (lf 11879702699) (lf 11879702699)) (node (lf 53331750395977) (lf 7674737322161552801800) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781943) (lf 909828290536620064) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214780937) (lf 112159246352456) (lf 2214780937) (lf 2214780937)) (node (lf 7010591510958326464662) (lf 1008911878103760960) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108004269683425430) (lf 7969759128750899150860) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3326223) (lf 8560262118987189125158) (lf 3326223) (lf 3326223))) (node (node (lf 4228112407) (lf 85770363011100) (lf 4228112407) (lf 4228112407)) (node (lf 141300197695649) (lf 891789700288266252) (lf 141300197695649) (lf 141300197695649)) (node (lf 1843297) (lf 7674593213570546450452) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 8560262135479863541828) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548899) (lf 3195211) (lf 548899) (lf 548899)) (node (lf 87046201075363972919820304) (lf 9150449837458353291292) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 945866985711370435) (lf 972891876976427088) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 141302345441489) (lf 1071957876316946452) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1155211) (lf 3416479) (lf 1155211) (lf 1155211)) (node (lf 11611234467) (lf 112158642372648) (lf 11611234467) (lf 11611234467)) (node (lf 42336231399437) (lf 8191075019440519381000) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927727) (lf 7674728322658879438870) (lf 7449927727) (lf 7449927727))) (node (node (lf 14027071633) (lf 94567060275244) (lf 14027071633) (lf 14027071633)) (node (lf 4362477609) (lf 981884780365283382) (lf 4362477609) (lf 4362477609)) (node (lf 14698586323) (lf 7010429357724455305228) (lf 14698586323) (lf 14698586323)) (node (lf 1007707) (lf 6494001601647080685604) (lf 1007707) (lf 1007707))) (node (node (lf 14698143899) (lf 1117004866834595916) (lf 14698143899) (lf 14698143899)) (node (lf 104466222563498) (lf 126452293746760) (lf 104466222563498) (lf 104466222563498)) (node (lf 52232909840411) (lf 8781695091172493295628) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522845) (lf 7674737344151785357360) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597603) (lf 3424597) (lf 1597603) (lf 1597603)) (node (lf 3422904355) (lf 954848891365916700) (lf 3422904355) (lf 3422904355)) (node (lf 56630151028807) (lf 5534689829625983565832) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892455) (lf 8191291198819703324692) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093893) (lf 126452897726475) (lf 112710479093893) (lf 112710479093893)) (node (lf 11068532859376786292772) (lf 819749695013699628) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 936861435992506508) (lf 8560036922513145774088) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1657385143260479536) (lf 7010483408616565243930) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 7748434236364146507923) (lf 100060390408199) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 8486484158687564480566) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 6051225687487578062860) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162371) (lf 7674737337554715590692) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638235) (lf 1035947767908483083) (lf 103914654638235) (lf 103914654638235)) (node (lf 11732417495893667069982) (lf 1117004866230616140) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 999920078253801626) (lf 7010456383720266088468) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3457321) (lf 972885284000301124) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 10000375941) (lf 10000375941)) (node (lf 56628540137507) (lf 1008900880973791272) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535120453641) (lf 8781316786604770230280) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143297191) (lf 7305631311597431685142) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302673) (lf 1008892084880637963) (lf 1302673) (lf 1302673)) (node (lf 846773498580074636) (lf 954857684640268332) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448519) (lf 999900281473581064) (lf 14027448519) (lf 14027448519)) (node (lf 16510501042) (lf 8560036935707285307424) (lf 16510501042) (lf 16510501042))) (node (node (lf 954848892909928580) (lf 105562444988480) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957911) (lf 9150503900445091135552) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577667271) (lf 7674584201973245181964) (lf 16577667271) (lf 16577667271)) (node (lf 3227913) (lf 999900283486847014) (lf 3227913) (lf 3227913))) (node (node (lf 8117414157133615939732) (lf 136348502573176) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691421857) (lf 9150621011627589025888) (lf 106115691421857) (lf 106115691421857)) (node (lf 12913153249393756454942) (lf 6493992585651732906004) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3424565) (lf 7305793463174249873470) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4899020805) (lf 3482023) (lf 4899020805) (lf 4899020805)) (node (lf 57727112241189) (lf 1008911876090232872) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485861384) (lf 5903651732698609958920) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047028777) (lf 6494019608349008805910) (lf 7047028777) (lf 7047028777))) (node (node (lf 3288473613) (lf 116553870016523) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 8265123224305089069100) (lf 11745452199) (lf 11745452199)) (node (lf 6510223433) (lf 7674755336560062316552) (lf 6510223433) (lf 6510223433)) (node (lf 206716307161192) (lf 1044936279357980704) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5972959253) (lf 119852807815179) (lf 5972959253) (lf 5972959253)) (node (lf 9076653869361651826838) (lf 954875276826345544) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332425) (lf 882806691430170636) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277079) (lf 909828291207708714) (lf 3277079) (lf 3277079))) (node (node (lf 10805829783) (lf 7822194192156302082076) (lf 10805829783) (lf 10805829783)) (node (lf 9445602264933595545760) (lf 792714906532446228) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1585320401457315920) (lf 828755799856988180) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522881) (lf 8191327255104513048646) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 1204357) (lf 1204357)) (node (lf 106113677893777) (lf 1008892084880998428) (lf 106113677893777) (lf 106113677893777)) (node (lf 11953832472922519257092) (lf 5534653800828964536328) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9445746397716005191888) (lf 8191210134026410508308) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1155085) (lf 3539325) (lf 1155085) (lf 1155085)) (node (lf 11745452195) (lf 1117009263874179112) (lf 11745452195) (lf 11745452195)) (node (lf 12249124497688531386380) (lf 828752500516749320) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 131407076245678) (lf 8191246163922941165590) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1543675923) (lf 954857684640038919) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766673) (lf 100064014434358) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728707) (lf 7674512144379207122956) (lf 1728707) (lf 1728707)) (node (lf 2105533) (lf 8560036937906308562980) (lf 2105533) (lf 2105533))) (node (node (lf 18143888236565) (lf 981901273039798283) (lf 18143888236565) (lf 18143888236565)) (node (lf 104465551409306) (lf 8486457149184428113996) (lf 104465551409306) (lf 104465551409306)) (node (lf 12765696388194831515674) (lf 6493929535256949604372) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178789) (lf 7969930285327948841008) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 1409359877) (lf 1409359877)) (node (lf 11476983971) (lf 981870489130188828) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106405347334) (lf 6124985639985762959368) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 56631493189671) (lf 8560262109091584475156) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 7526974222789667537028) (lf 774704900767711243) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390292645) (lf 8264961094718503436332) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 7231916385199915925512) (lf 1695823) (lf 1695823)) (node (lf 1007735) (lf 909828290133966874) (lf 1007735) (lf 1007735))) (node (node (lf 237589) (lf 918834384642424843) (lf 237589) (lf 237589)) (node (lf 20669939748) (lf 1008906380545622070) (lf 20669939748) (lf 20669939748)) (node (lf 121510330671253) (lf 7010456379322219577356) (lf 121510330671253) (lf 121510330671253)) (node (lf 3252619) (lf 828755801064947750) (lf 3252619) (lf 3252619))) (node (node (lf 121506572230805) (lf 119855223881739) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953575599) (lf 8486511196778003169364) (lf 12953575599) (lf 12953575599)) (node (lf 14832853205) (lf 6051252713483388846100) (lf 14832853205) (lf 14832853205)) (node (lf 3244331) (lf 972886383511928902) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3490145) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952419553286) (lf 864791188308672552) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933703852101) (lf 6124994647185017716744) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071984270166769830) (lf 8560009908611962896406) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1433739) (lf 85770362912779) (lf 1433739) (lf 1433739)) (node (lf 4228259887) (lf 1116987273641525292) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 7674701293364533772296) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 7231916398394055458848) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691241495) (lf 954868683447631936) (lf 3691241495) (lf 3691241495)) (node (lf 101717107859607) (lf 8486457142587358347328) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967005335) (lf 828753600296828940) (lf 14967005335) (lf 14967005335)) (node (lf 3244301) (lf 7674728331454972461094) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 864776894657396764) (lf 1302559) (lf 1302559)) (node (lf 106115691323553) (lf 675614719150833672) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101321435) (lf 7969732111551181389844) (lf 15101321435) (lf 15101321435)) (node (lf 3359031) (lf 7674737355146901635140) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79791760605864921497911300) (lf 3252619) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 112155286896680) (lf 26940786647049) (lf 26940786647049)) (node (lf 12175256455500754599946) (lf 7674539163777948139528) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16644907238) (lf 7674638250666331865110) (lf 16644907238) (lf 16644907238))) (node (node (lf 5435957257) (lf 123151745089547) (lf 5435957257) (lf 5435957257)) (node (lf 16040452263) (lf 9150593961442522431532) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573325) (lf 8781587002582412951560) (lf 123709085573325) (lf 123709085573325)) (node (lf 136905775456473) (lf 7305793446681575456800) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1261056276323024916) (lf 126450682888203) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 136352328261814) (lf 112158642372680) (lf 136352328261814) (lf 136352328261814)) (node (lf 5973385289) (lf 7453340366678639755276) (lf 5973385289) (lf 5973385289)) (node (lf 3424537) (lf 7969903260431649685546) (lf 3424537) (lf 3424537))) (node (node (lf 12819095707) (lf 774704906270769180) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 101165808181280) (lf 1597507) (lf 1597507)) (node (lf 123710025212121) (lf 7674638249566820237332) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227973) (lf 8560262142076933308496) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p41364 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c417880eea3271d5444887fd083d464623184fca31707ac048918aa31f036c8c6c0ed0649462e0919189869243ca87fc0d10ed221fc40390fea30f03443b2888f0ff6107a8c2c03d014d460e06d8328a2db03f4264916ca2ff1304032840522fd4606032917f88ae10ea8bec0fd099e18f48b65179a2f203428bdc06508ae10fa8bcc7690eae01fa3b7c76f01a145de39285dca2eb1c941dd51738a7a164a8b8c0d722df03a4192516d850a117439fc0650e7d45ae3a1843ea2d3109431951678eca03428b2d0d704b5458e3858380a2c31864285515f80ba053a1dcc1df01ae03a439283b907920ca287ad0f504bd1f9e43787e6a2bb035c0748328a2b70a94190473d8032034439e873a8f87214c3e1515981da142a3ffc87f0ffd455e11d82d2a2ab049486d480d8fd620328a9c3d9065145460e2907a8f4b1e94068514f80b20b148a6c23b04a1452e3b380d08e8303443a08186a293042c19050ef847243ba88cc05d2231451e3ab875ea1a301c4868429181260a428a2c2870f6e22228a1c30f07a1450643787c0a27f19f4387513d8e160e1a89dc115065144e641887eb0ec544de17883288fc71b6c2ea87e2a203025c08582c9220144d644287f0a2670bc413451318dee44be38d8883112e2252896c7d90f6f21dc3db50bf8a22160485f474d8e9a20ea868c2f121a1143628685f8a2571994894c2470c5d449e36d86f6a24b2294420c8971081448e33e862ea2430c5c1e64885910e22123b6c76d01a120d644b8834a23f162c2a150d38212434a88ec4db01dd446e27385ec8e8f041c3a351198472094286dc06f0406436a3ddc88f0f75445e0298086a22b08d432082608f5321fc3d4475790fe1d5a889c34721e7019c8795111822e1864115510f867e443685a86f6a2170144829475d91221d72395c7510e5542e63a890b8a203016405e47bd91221ef287ad0f50f5143c603491008f5b07840d080d1014a1e963b2888f0eb51d1e04b804f01791d0e40680d10e8e1dba39cc7a50f5a1ce43a18753101643c2884c76901a11cfe06887650ed21ce439f8753100e43c6878807ea20f21fc40351058bda15a2881c7ad10a6202a880c23504b543fe32090fd880a110287dc053209d1f3e051831b0eba22443e750f9813a43de26a80ee8eeb21fc3ba50f590fe1da2879c0d10ed21cfc3ba8160a1e3002421d50d3812e07148694771911e1dc2877c2fd00e20d6413450ed90de1e2286fd0df0f4943ae17e8374a1d3223c3d2478591221e12401c88f1005439e06887690e7e201c21c481b81a21d063c2873d91221d9a005c1890f0a1e2439e87410ece206c068800b08f543963c4886f1035438e0838080a1c304940b347778eee21bc3d550df911e1d4a86ec7430f59436e1ad8166a1b30bcc0858324a1af1eb406887430ed9435611a8258a1a7015c05e50d1847209a2867c53d02a921d635b874b8e9621d2866c6db0e52432e80a86f4a193008c863c03704a1431602a808291431ca43a8c8a10ea2224e449871aa11310cc2b750178db6405a3f1c58309ee19cc844474f8e9e1f8a861c58d0e21430612086d6a1230ea42e79090a17f14ac41d86f90e9b1d3444550bd842217e285dc0b1097942e636d90a2a16f13dc2fb50b591061f5644b87d48e9322143a487f1079942ce375873106f61c42858c85f0e9a1fd41e750afa0c200e2856c6e30e5542ae10a83ce8fbf228c3ef50a98bee429e41a889710b1429610983cea1471c5439547d78fae0f3c3a487f0a143228445187d2a13f0d04831c71b20c61f5a84ec445082d20de4438836907f20fc451878ca137228c41f5099844618a284bc7490fc20d3a84ac7912127221c3eb5091843e02c40ec508f87521c8a846c5c1091212d2845c7150e4e1ad445088a310e1422637a90878bee1436442888710b5140e28180db0a19421637183af0699420e00f80350861420611e823b073941fe2b1855d026d021e0368086a0fb04a40a74571882215c283dc125029d41e683c8cf908aa33c283cd06f19fa1164677507787460e7283ac6e90e251f9644787e4a0e70e9c391507181b603ac113506f88d6114c67a506d80e61bb4224506b901241a64378776a0cf1124832c64d0dad418e4438898a0c308f436b505f8dd21c3282ec70b0b25416e27380eea0b3171c25c50578dce1c4a82ac1f7044d414e087904e9097223c425422d8b8e12f2114c22d01ae08a2828c60d09b2142a042c06d02220212827c06d0109413608a8326a09704541f58328a09313f4401888f1051411e17a869e8ae3027426e848e8ad715c4368856aa08b187430a8722a087182c30087228c0707ec11282270e66180c39150418ada15ac376903ea06f02742069036a07f135c81ec0730816112281dc1fb0c1a13642f6503980da135c224408380da044c0415037894a135424750358e360f3444a88970fdd40ce36f85870df140c62e7902f87561c8a816c3a92057173c39150298b32409e38d883f1146224a812c2b720471c6c3e48877113540862e38722a03f1b5436881fd03fe0dca80ec6572015406e095813503ad406636d87150cc2198c3328693202f1bdc39490159102404e45188a0a02304d40cd500f8dbe1be228dc5190a3600e2806c68f06261af2805c23f05ee09c2804c68d0935401e189868f056d401627884f7175d) (q (ReplayFast.packedGroup 6 0x16b480846218c4e1c7431052858222022a941c1fd02cd4a0628e85bd0bbe16ca93fc0f900921264053527d83ee0f7c115527b82f2363a93cc613240149de0fc822aa4eb0464192527386ca0db493652718ca61b5a937c35724db153c36b526b822a071402b80bf02b2172c92f5269839a072c90052678b9a1c8a932c72f0e450d8e1ab83630827104c36b50df901a10e23a0c09305ca1d02165d0df04b5074602b90d3038a0744165904524be08a2931c2f307b24952930d1e70861497e1f883e90e45497626b8448a4b705542e681d8a4b314542a052578a2216628cbc115232d495608c8328a4a7131440a525180de080c077524f910e4936019814ea4970f94391519783ee465a924c20502cd48de1e383a5246d491e17a8320a48b0bd4192476b80de1daa921c0e9044949061ef923f85e644ea343c6490d0d48f62e58722a4771d543d0c7a1049548e60f58186a46f0cd41ce523587b20bcc1945233878203ba918c2f3040e46ca917c20720b548b62fa84fca457100421c522980c210c2913c4e7241148961a3825ea0b70c0482d52238dd21b5a6c8c4990149361e6c3863d1b21488619f87d50fde0f32258c10904490b36166872283a304340e884b1017d476e098812f23b5487e31b867ea43b0d1c1bf521b881610c290bc8150ede1d4c4069216a4330f74391521780fe48560048438a4271ebc406843ca4231814285520fa1020942906c19d02ad482e0ce814ea4130c0434f437783d2048c1bb520780520942902c2350f760a52901c75700fd480630d8722a3ff139481e51fd868e0df28fdc401087547e6822822aa3ef0f6c1be51f5840643828f9c4e501dd47c608684af018147be3e18290a3db045c11351eb8e3647a63fb83cea3cf103c36b51e583da20528dac301078d46be3a88726a353072439151a39132464642f85f68f9f03dc02382ad0f9d462e4128898a30b1eac8348160a3031c2c33f517d8de20dc21bbc77502c10dbe1b786d306ed45de12f916da20610ea8b3c12302c11f063e091658fce0eda005c09500151f3e04787cea22b023c8d750fd80d2459287ac06921e91cae38a872a8f5b03d43d6506780e6419a866c09522d942e616e917ca15b13248d4473980d61ce23c4c2e50f1141e607f9190a0df02548d1501789a645da804c2e92315228e0359114913f132c87e489d8e2a42e244dc715202d225e3329078912b01cc8da489189864602447c08f2309221e02e825090ff1c5486648778e2a42b2437c46d20dd01fe032807e8b431c5c2d0459d8e2e16722ccc7170b31061e048818684b301a412c40a7811e029a0c4c0910311062e048818a887b01ac21e443b80d610ea051c08f014511f604a847c887301ac21c444180d6110221fc06b087d0976034825c84c301a4130425b80d2096a12fc06904bd0586033816088f7025423d40a5811e0292054c08f015121b62799008852b024c14a447f812a11fa393c7150e4d167e38b859e8b371c5c2cd47298e2a1ca2396c7150e590a4e049829290d3221c43447e1910e1f823dac8870f691dfe443877e90c3225c44a481f912e207a3e2c8970f891e3e44b878e8f4721fc3d14815911e459a39bc88f0e6d1fe644788148fef1fe43fb47dd8ff21f723dcc7f90f711e5e3fc87968f031fe43c0485f90c2217a423c861108d20ee430883a904b2184412481390c2204a3cac8610f2921ae43b886a904721dc411481190ee2042367c8a30d9d219645188648fd71fac43648558fd62152418c7eb106120063f5880090a321bc428479b90de1e6a39dc8910e751ff644887fc8f4322443d0471b913e1c6a44cc89d0e35225644a871a90fb226c38d474591321c6a367c87d0d9d00663a280188e771cec00c47378e6e006286ac06921a9475e0f091d6a26701c489950c38dd2430a8f1c05d20f9414608b9050891f027424740c5812e0312060c09701814076038901c84d301c4134427180e209c2136c07104d909ae038826a84df01c4137444980e611220b3c06f02cd02260368088817f025c05f40bd812e02f2061c0970185404604c9010833702640cd51e1822643ea8efc05520a5402e038900aa3bb159436b51db8ab61b5a8ecc1f721c301bc87051d7812204840cf8186a3ab12bc28351d38fb21f2643b87c8a3a30fbc39151cf8e6640820eac06f03ee059a0e9c1d50e42074a8e6c2df02020f2c18d4789812607ac3c48186a3971ccc1d39020a393036434f51c7804e00d422451c583f6182411351418a7605623c4c7890529214e2f6851d0b711e268a087888fd3214c3f443fb8e3a1c841fa43f387f61c7c1f9481d8fd620728e1c75b0f07223c3c151c1811e03dc1568047014546fe0858328a37b01c40fb835f02cd1dae0fb80ee81a303443b5886f10a2175a8ddc053010946e63b580d0a1c7013c03690e2a36f014c82951b58232135c07751b3823246c626c80ee810300a40108080a35f1e94053408b80aa022a8d6c2f50651201e04990f28ed303443b4887f100e45ea8d5c8030ea546a603280950e8645fa8d3c87b0ff21fdc1e851a58922141a3b3c0d1102e1d9a8d1c40508fd46862738572a1eb43d406850d585c643528cfc1192335467640288179122205a8cdc09b05de03ba3b2c06501a21d94447875300fe001c8b25199822a089a8cbc3eb044945ae320916aa32b) (ReplayFast.packedGroup 6 0x22744e8897f104e04e424088210e3a1cbc4e28905134e15dc97189b712ce216441a85310836265431984890976453c3444967913a2744410872f138a24144d38827027225fc2bb92e3136e13dc975873112ce1c7404785fd0bee084c2e988d90b6a16cc0dd86e91b2615a426a892d88221122482c8210e3a120492c4821904e04e44bf89d501220254047892d138a241441089a70b9a16fc46c89b725ce21246c7c797035d24b64bf892d120b2414391492d8b8a20844d34905904e04e40478093120a363c3ec87c9074624b434782490575363e1a28249258512067bf84810852269a240cf7f090224b4413813912fe3e744e2857725c6363c24489b69f3b208444e89d10e5e4b12240c97f104e04e420c8f7f0852269c3478f9d138a22744e892b90a5e144424089b69f3b15dc95c85309eff10640478095132a1a34250882313aa361638a887c904f36144bf92d1134e209c4e28577011e3dfc96384f71b2612942814f7f9b0a25fc96889a7104e27142bb80951b1e265427785031ff536164bf92d1134e209c4e292ad074615dc410889d13a202540498d85083626547f38f7f09761c8c16187311f3a259c18b89049fcf25fc96889a71042209c4e28577255a0e8c6c284f70836265444e89d1011e3f9c25e872309aa1cc44b3850b022e07746a9821311b13f9e05d84a711b2051c71a4d8592fe4b444d38827138a15dc04a808f1fce361427b8fe92627129c281531190fa1d2c35e52ada55a24b26c7c095011e363c25784f71ff54c3608680c0a58f016c25592b1881a10c2956c9d50e2a023c049868f255a21f285bc32f0fba0cfa413c97f25a2269c410889d13a21cbc391882707464ac2413c89d13a21cbc4bf92d1134e208404a8091216e4a7c4db8723104e12044ca52b993aa1c54242c83b11311206374851d0bbe4a042b4848509021122413c821113a27443978091012a023c20d84a1104e1e5c1d288d90bbe06b495bc20b0c4542de96889a7104222744e8872f108a1f2496348219042271495b85c70b7a17244218995136e236441b841b0a22051c2974821812202540478577216e4a7c95c89b711b217044ca84ef0836127441088372613051c29850b7812a023c4228823216e26dc2e0899509de106c24e50b7908221642bb89d50baa42da968c9d50122025404792bb136e4b5c2e585c5132a271427792e7108a208c96852e58baa17e295dc5bf0a2e150a88fc515223d227644e89d52576220c440884120264b944e292b72612265498689b7261f1474981530d8122025494f859f134e143c980530b8a2e151a984d2bb110a275438a93078d1a1d12972d2bb1106207c9728995254b1a3495252e5a576220c4ea871510c24ac404a92bb11062104048889d103e4b944d3929f136e1e3c1d19309260e2362984c091011e4af2983c5c101764c160ca81daa607170436d84890b664be697c8682a5cb27540488095011e4b9497389b70b7e151c20c842912fe2654277849ca60310a42a352ff8de215ca97ec6f106e5151628a8544a5f71ccc30f52bb93aa1b6c95d86f6a5f31a4c2e98726a5ef0cbc979c3af069d4bc6317862d00c2103c21852d78a2a150a69dc4290c6522de2449280913b04e4048808f25ae2714979889d035e23642e488b7011a02440478093074a1c8c346868f132a34ec496489d913a26dc09c8091012a1e44978878ca5e722744db813913aa1c54048809511261d14978d09b2126167c974c6cd0681227628e92e925ae271409c889c929b0a6c83b489d93aa1c5444c87950b7a2754048808f035e23644a68195113a174c2da52e98a3a4b5c4e285bd0bbe16cc3468489132925361d685bd13aa0e940ca8399066a1c8c4a68733075e259a96ec22307ed4b5e96e89a70af204e496b813925d24b744d3857925d64b8c4db85f70ba64bc4441878f25e54bd62e084890b654bce048808f035e2364976c5c325d94bc64ea92dd134e15e496d52ef8f2a2262975d2e30a3a26da96ec5150272024404792ef11b206bc3c8888525d64b72977d2e913aa1b6c2e685870df2222c42f85f70ba617544db92ed832a16d2975c58312fd4ba627b897ea5cf17542ce52e58122025428785170b3e26da971c091012a4a7c28892e190864b7e41b852aa5bb275496dc6db0df14b662e08722a5af216442d8835110a14ac36086f8a5ab08542fe52d389e64b46346849e9a7702ec38f829b0d120b5469d8487049e09340c88038a59f05342a352cd8a2e16ca965c195259314742da52c7a58e1a3c962892ca58f023c0498723074624b415c83130742259a962c3a30e454b0e1d1892ca58344d41e7421b8442086c07752bf86260ae295ec147035d4aee33a8904a56f024404a85bd0b8a4ada95cc091012a17342e192b7936e4a7c4d352b5875a0f3a959c29b0d094ac6347892ca55f1c6c35f86f8a55b1f2415d824912094aae89786f4a5530a6c1cb52a5812a023c95252a7a25e1be2952c4f3093d4a8e048808f042606b2950c7330e454a7e288859ea53b01a4405910721ba4424007825aa537025c08480eea533007c12852978e4212d294ac5c10b714a4e02d80bea5231d74402528f880a1174946c43b235746ac03f51b183f6045c8d8506b80ce227c8358160a5170b7c1e583b6a513010c07e828508d201fa943c5c903b9189e09681d48b5b))) (q (ReplayFast.packedGroup 6 0x314a671c06f00da31cc1a48ce2a8b301c4037806d004e006c65a8e7502d605546f954578dc2515a4d3c9a710ad5146a2890a2a8af17dc42b9455a026514e34a8726a8a34644454544f875e21dca26c3cd28971fdc455544984e6331a4e2c3ab1389511e2e1819503ad51163ea8340a88725ec10a8954a88305bc0ba8da8a87f3c042348f10a87b424c42d543b9d361174753543980e6009c00d88f502aa0514715845d1c7150de039807100da33bc67e8cb10c7a504c4814e21828a3152472c37b11ca1c2c013801b02de05ac1a4858d02aa374c1ed8e209e8b01cc038806d28263d146778cfd196218f433b897c9e8b01c4037807d127225f412a8f6b1ce20a140b78f4507d65092a1ac7230b9a173c2185433990a09ec643543181ca0354194542f84fa0a14767542d87420fe2a15c5c30e4550a6038806d1ba6370413e8c3a9c07380c621827d1bc5509e19a8378a84b01c40368c931da609f4788542380e601bc0368e87199e50860b78eeca83f09e413a8f24a83b23b4a0dc93904aa25f2a0cd0fd282f005c220541580de01b47448cd302de3bc2a09c07300e21982a08c2791f0d503e07380d50a155036827802104d14a2e0f2928aa8171bc4209540985ba43f239cc73904b5501e099812903ad501619a93e987460e628e1c0f903da068c2cb8d9123864fa2a01c401089a10e2a00c23127ff0bac12d53fd82aa053c9fdc5cd0a81480e27e920310594fe602a8086a7ef1ffc40c53f589ca11229f9c65126a53b5e77382791dad4fc607580db04554fbe34d865aa7db12ac9f5c40d091d4fa609081a303114f9e8608268a7cb0e9481553e38b2e062a8bac1f305da45d28b3c1e922cd4f8603381f10ed94f7e28f86d6a7bb0b8c13053db83de05829ecc42f27af017431953d5a5821bea9e2c21b278927461d089d0919704fc0a288caa7a701c4135802f01dd20fe41f81aca7a30e8439153cf8a2a4f3637886d6a7971ccc83953c980a2021a9e3c6c10d864df29e2c5c90c494f0e36d86f4a78307640eb805701814efe24484baa77b18bc316806125614eee34880a110fa208c25153b98de215a29dbc5d50b31462e8c5886ca76b0eac05d82d2a7670ebc1e753b180b603129d7cfbb19b611447e153ad99563d342288f4ea74b091c9d253ab8dce4ea6398870ea74f1f541a153a58e8a424c19f42cb859601fa73cce791e820d247c153a389e21ad29b6c0e101a6027404b936ca743163c9b4539fa2561bda9cec6650c5d4e6e8098728a7331a3c43053979b8a36d40d08d14a72b0d043ee888d0df14e4e04b809b05a54e46197813f06814e3e1978340a7170924197938b067d447e2e2911ea71b36fc0d08d0c9b1f363c38d538b8fba22349c253898dbe4e1e89793858cea1bda9c1c14506824de49c0c57b26ff144429548cf827e05144674dc79b8230ec6cc834904f2371c1ec8dc2a6fb14ac9bdc34126f31f7441e525b812e00b400e809924b6074a9bbc5170b714dd600e802f04a14dce19482d0a6bf21f43a586b490eb21d443e528f85a6037c0698328a12f13249474d4f90fa1d2c35c4d3f9a7e4d7c6e381a31a9d3ade84b88a69a7f34fc75b53718d1a22629b7c09d01361a229b6c50b09714dae3a6852aa6d31ba43885367860a1ae29b2c74b10f94b7e96f8744a6c7121429453618e2e21826dbc88d0ded34fe6db81a51a7d4d7e0cf81a11a2d4d760d18d52a6b70bdc11f826aa6b30bc49a9535780b60302159c7d510c20acc1a2535584861b5a9a9c23904d54d4698683ab017d4d3e26484050882467423f534d823214229a5c06904621cda9a4c11507d60c829a3c4cd080a190422053458c8210fa9a1c2851eb14d0617481f322114cfe07b810118454cee02b933aa67b17c42ed533b82160b0c06053398dc21ca299bc11503f203ba99ac11503f603ba999cfb708c63f22998c2ef06494cbe26b8506a65b14442cd531d80de4c72995c4950926346298fd31f07094ca61899034a64f1adc992c74b11114c7e37481f9263d4c8e69081731a0d4c7e115858f0e5e4c7a990c72f0dd2163c98fc37d0e214c76039856aa637045c0848d1ea35746ac21f51fd87b647f298cc03d092a029298bc59708f54c5602e8154a5d71d6c05152e3a1da1d8405252d1899a0b9c07c8495014a1d6c3dd87f908fa005c14a52c790be2262961c09b05f203ba95cc11f02463422956c06100713fee37786d69fcf0c7c1d380b305a508ce16d8233054e0a427cec4d10c7210ea040c0ed01b60204135492d89ba24b27bfc3ad051e0e5a75ec58b08610cae08580c086470cac06c83229b27424c3f849d5a3520fda4e8c3bd066a0e5a4e2c5cf017607724dbc4e7208d269e809872692ff13cc84548d98bf2217c454489d8e621c8a24fc5c50a81054e0ac801f02a512064db89a7090222744e8849f0b1e271224fc49f11b2024404792bd093e2364108879710c61e4441b877f0aea127c46c85fd12fe05042988463030526de44e89d10b1a12024b3c78f10b1127e240849f136e22744e889670aea26560a292e292cf16344d3449f874a127a482c2f9078d209e28b8540893f170c39185c3113a274439789c5032a127a410c08f01260ae6347831320460ae224fc091012a024c24f84890b6e3af434182fb09ce1a7a24fc9d50e2a025404789950d1a13cc8c5849e8903) (q (ReplayFast.packedGroup 6 0x528c2858f631e0e09d48259497044e07147cb83c9033a3624a57c2dd0f9d52b60a794a587520e1aa51c0e701aa01cc037850b02de3a6aa49d4550e063f5c2c9857509ee17dc1c18859279e1f541968342a8ab528c33284f728aa116ca49945508b61144a5184f70e06039c06a80710a163da47f4862b1e7609d448454558e0652b4a5285830aee273c4d4946313ae1b64378894f271e51543e954a589ee5292a56c4f70e065294a55c5830aee26a4a53c6ed28c5529607380d500e652a2a51d49509ee039c06a8073294652942388469294e52a62858ff0a94f1c0c07380d500e645cc2858fdea94b039c06a80730a163fd2a51c4f701ce0354228845d2946142c7f554a388b61174a4a84f70e06039c06a91732943142c7ff549ba926273aa4ac4f701ce0354a4a949b08ba527e2858e38a93b1f541a2549b89ee039c06a80732935525627b80e701aa01cca4a949b8a1638aaa4cc5cb25ad525627b845108b6503ca4a8e24a92f038c06a822aa92b01c46f786650e0618ac6ee82751212524e84386fa9faf13dc07380d51fae142c7074fd789ee524c27b80e701aa525403984f701ce035422d8fd6a923503ca484e859d0a05bc77554958a163f22a49c70301ce035403985930a7a142ca48cfbd291f11447da41cf839e02f27ebc50b1f793b167eb90091d895236039806f1caf395c0b58dcaa60314542e59300a9171bb4a0954898db61c9aa43c4890d05521605d84bc8e871d0c220548387b608aaa40c40508f550a6071802727ca066aa11c0e501c60f4c1e34ee991061f5419f4c7798ee30ec60e81a1187131de7748c23034631da774c1a5033e30824a5c0e301aa08aca0d4703929650ec38194291dd21c2c03680e301aa009c00d822b2836508c22b844b219e3332a3fd291199d45ae27b89469dd350eca1486ff0e1601c40378ee9066a0dd2774c0e30e060354115943b28521c2c4a5807300e201bc03680631166510c49c8eed1da2322472884c3069203fc0af8ee9236a3be4175916aa8531c0ca1d894b0b1a50a2a3cc07300da51faa14c0e301aa08ac039806d004e006c0aa942928f24ea4a3e816928ff315422a8c4aa853009c00d815501c60354115944312e250a4476528d802e001c9465429828a50a2a3ec07300de01b463a845518d551e6039806f08de115ca23cea102de3c2a9d4c07300da326422a8c8e9ecf0e94a234dc788c63a52381c7312876039c07180d500e601c4037802700361c0c38586ff1b8e0dd436a8f6702aa15cc2f693a92835517e0368ccca86f01cca1b845708c6388aa1bc07300da312c2258c48a83701bc0369436a753089c756942a9ecf1634a1d4dc7a8761634381894b1ece371a0aec15f02ba1cf2948c45708c63ec27b3d41b28f223f26e3d43b0e061c2c6e3807100de009c00d8e6d02d605546f24e218ea6200c21c4dc780e201b465548f5a5220292381c70311cb1bac1bd93a88e071cc4a1d894b00da009c00d8dc728b2239422b84550e0616340aa8e2111e91c0e381941300da239422a807108ae517c65b48e580e601b44728cf50cee01b40398027003616340aa88f5028a312a472c07300e201bc237807d1ece239475054598dd21c3a6e3d43b1272371c038806f004e006c374858d12e205540a294591b39371e038806f00da009c00d86e90b1a4ea44b888ed02aa0514a2c8df5187e0a140b78de307d6371aa2cc8ed04aa5162a3dc1450a6151e627b88eca4430cbc91054778faa51d63f79473862e0f42a0dc67d2836517e27b945e9e8701cc038806d195e3c6e78d827f1e8551c6039807100da114c2368caea8df0c5c4aa541b8cfa506aa36c27304ea33128c8d19110f15186a319460a8bb039c071807300de5172a35c27902f2375aa34cc6302da310aa33c6e928c53b56038806f00da32cc739816f1da95196038806f00da519462f81791b395196038806d02e605b461f546380e601bc28a856ea8c351842bf857b12f551864d0858512e1517e4a38255138551762b7851d0bd9516e0a288f49f4749547d1543f928e270c12a88fc9297252ca1dd31d01ce038c039806f0bda1ba428e856e9c3f1cc49b44dd199aa05c4632494b80de01b44a5858d1ba23ab470f8ed3286f4614a1b8c4500de01b4a1cc16918c950de037918500da32228c2d18502de05d46d051859b8a05ac7284e1f81ce252c2a9858d1ba203547568ed30a16387a7a2d18504c1387e385806f00da3d1470f8c93284b31bc0b48c4e9da7009c00d81549c3f01cca1d8f111e0e509470f4dd181ce038c2f6858d0aa650dc6e8870b0e12503c7a292d900e601c4015801b086250e4a1d8f111e0e3b4ca1f863d28b3504c4be543b80e601bc0b7943b288550e6039806d192633f46778ce7089e510aa1bc0e30b1a154c06a8027003608aca078f45286e0554707543780de01b4669941582d63a227a2c70b06f63d14a1b943911d9252e2c6894a9d5b038c06a822b0752089a4a5c94b281e3f2a6e8c0e701aa142ca0a494b8dd201cc038870b0cc2252c6e894589c3f11744764dd1804e006c0aa8ce31d5a34160b5816f1ba1338e037806d18e6516c64b494ba8b2038c06a807300da009c00d822b07b60dec0aa8e1f19e63414671894a9c3f01cc756816b1c3e390c7178349129718f44a54ead80e601bc7568e9f08ba09f4476545b82d2) (ReplayFast.packedGroup 6 0x33e4680844b098633a492c862b194a5154038806d196608c40378c7101ca038c03187330e5e183ca188c95198a078c08182dd04e622c467083c7068e09643d49109117222ec355887e91630b740f1806306920f2c12c88b121ad51c6036931d00de114c2268c6f19ce518c30781711925518e92c94558c5250fe3919427804e006c0e3814ea4b300ac00d853f243f171c2184c3981ce035461c85069a0b33d42268cec9873152c1a588fd263a30e4682521185ba08c41569210839f035400d81cea423445405384370ebe1ea412d4fd78756053a7b1c027003633da682cd050c653cee1f292549b5b09cca044d05804e006c014888720860eac0ab8c7f8a2a127a61cc34b0a9623f498e80270036410c1d2842902ad270e886938e932700ac00d84ad0a7e10c24a3c195066a0e6247ec34b0cda152a45aceff08ae3c023c4c53d1da519b62c58ed28a9731fc45a8c7f18721e244e18703138e19b42a5834b01ce035403688fd22e6251a47ec7890e0619fa3c4c54b0e060d2c8b98c7f187222d407380d500da1e24666844b28a91e2663f834b0a9622d4381806d0b2614ec3c4940f1326339a3c4c54b0e060d2c03986ed18fe30e46828665116a15d44e380e701aa01c4036844b0a1632c437d88890e9623f433186930f1209cc35d4d05916a1c0c4e380e701aa01b48b98673128f33b4225850b19f917fe13a8f2e8a97152c63f8703138e529c4e1866d128d152e61c8c7f0e06271c07380d500da26842be854b0bfe33a422594948bff31fc38189c7134215f4036854b00e61064a0788970bfe1bea2a5cc7f0e06271c4d0857d1872039c06a845708ba3414a5080e701aa01c4315850b1ed2152c79d4d0588a2115c07380d50a163fa261ccc7f0e06271c07380d500e601b46828c39134215f46d68cf11fc2118ca544dad8e06164a61ccc391b593ce61d589269c5b1bc4a134dad869636b46828c7f00e601b429d80e701aa142c677899389e2264c013801b005218cc1289485029d36b6682807300da36b46788ce508ca251a6d6cd0501ce03540398dad1fc2118c7f885050b9649626d6c471128d341663f834b1c5a341421484e90e06271c039806d134215f48b98dad1b05341663f834b01ce0354381850b1a09272e3618340928f31fc38189c728c6272c3789127128e3cde4418e438faa4e3a682c07300e201b47b18cef22e63412716c0e701aa00ac00d8505086214f46c194630de21bb4a1f4dad99e23416204862b0a9634126c1c07300e23d94a388f629a0b3ce42368f3688131024236846f1ff110267f884711fe90d2e204834b00e601b46258c3998fe22d2204c34b00e601b462584091c5611b40368073189601bc6d38e2f1c5a18245eec16f1b9517fe44188350a611026039834b1c5e503c0368073189601bc6d3860502e638b21a5c0e701aa0d2c22b845d08b6102471f8e392422390a204c34b18fe1024a07845108ae17fc71248b580fa23f22ffc5ff0f5b18ac6ee45ff80e237bc2a5c27511f910261a5845b08ae01bc2048e3d1c6e36b430c8d04881301bc2048e350c1251046e6440980de18143068dab02de373a1a5c06d188a314c1a587030dd2163c3978c510e1a114c2268407189e1024624434b80da314c63f806d188a0d2c2298459089a313c62a8c49080e10242c489c6881301b4031802b0036177c88f8d830c1640dc31584311876313461e8491095e50a404a84c9183a1eb461c434b80da01c461f806f186e3114015801b18a2152c2a9834b0bbe360c2ff86050c0e30ec62781e3020650dc2618ebd080e50a43918c390122048c80490f3188e0d1ca11434b80da31144e3940f189e51e4261845508122f7490f88b506952f7607180d500da040c0828c3b18860fac115440980de01b461b80e301aa07bc0f18c47290630ea1a5c06d188a101c5ee8071187e01bc61b806306960cb436b440780da01c461f80e501aa0ba416e8c4722a6310a1a5d109220e110400a8409080e43cc1a586f50d9e22026c1c6090c1a31442298c4e98ff01b42f784f71b0631fc67fd40f189d31fe2f78d8309ee039c06a807300da31fc2858cee99ef0ea40a74c7f9b061c0c7eb8c7f0aea160c22c8577295626a44e794630de2253c484834504aa32ee3ec87b7051131fe7eb8d8309ee1c0ca49878918fe528c320949a98ff1a4c03980710cca18e432f89cf0cf2240a3c4c70301ce038c06a807100de01b4013801b0a1633ec6588c6f194633e467f931522e614d40a78ce70aa606742278cfd070619fc31b86d70bda0d4c2ca8cdf269e33dc2d7868118fe32ec09182350f1152be2278ce6a95b52b439154a381ce0354038806d0a1632c2a4dc6930e0613dc6c180e701aa01cc038806d2936142c67d8cf90cfe154c331549b8d261c0c27b807300e2197ca4d54958a1633e2a49c0e701aa01b46c184f728ab142c6694fd79b06039c06a850b1fad1eb602387aca893512465b4fd789ee1c0c07380e500e201b46588fd719f2160ca5589cf0c821a7c67f4fd7848e1c0c8b9863282bb0b74031876d21ba057412c4d898b5e17b26c1c4f70e0601bc7eb949528aa45cca498d8908a2360c7cad40f02de3a5a783c0910f59360e381917301ce039407180d500e2142c7808f5f2096525c11381c504ea3e541e4819d295e360a6c4c0e701ca038c06a807300e2)))) (q (q (ReplayFast.packedGroup 6 0x21546d2816f1b91215647e866d0f5b115c228807700de21543d68f9501c60354a078f01284e33dc8e8822a90ab01cca48425784ae38923d6d40f1c491e262e98535a30201cc03786ed0ae614d476945db874a1c8a299c5930a6a15cc376918084af19b447e407791fa039c06a802b00361e2403b84310a7a095c2ed845708ba14cc71c45db80da00ac00d84310a7a039c06a9479189e14ce75e850484af006c015807711fa3a7c38584310a660d2c2e9807300de15cc378838280ef23f4013801b219e01da0aec06f00da079c0f88c5a80ef0d2c3c48e9f11fa21540ae825700ee176c22e8e390c3205bc6e945db8922133c038806d00c6313c61f8c55094a18f4626889f080a2014203c81708f901de1a5878911fa3a7c42a815d0bde133c0368077189e176c2578619183a30ec07a84070c5630f203bc8fd1d3e0d2c3c4885502ba095c0f885c7099e01c46dc87ad18ae12bc2558def1bfe38cc04a840500ed315e68f861917bb05bc68547ad8922171c12b81f11b721eb430c80f3007a07c403880630c562f7403e816f1b8248446df4bdd82de370a3d6c7ad1bfd095e2e3849101ca01bc6d484af0c32185c6838d990e46079c12b8f3b1b3d095e037806d186e03cc01e845d1b5e01c46ce806304f248443158d9a82bb21541a58789099e3a7c47e807100de2f7422e8c57281e36a46f781f119fe347c25984ab1c6610146dc8dff012a01de16e827901fa018c8848077220e0574220801304ae43ca67fd40f09221eb46ff8cff1b7350c41f6c3ed249533fe29c905c8f5b03cc01e80711bde018c13c92110f59315e07380d5293d2f760368cfe90ab0d2c3c484cf1d3e23f4036845708aa315421488550bde417242ac06d0bb618ac61e84fb080d176e0478095183a12ac626440780da01c461f8231080e01bc61b81f100c644243b787a910aa176c5ee90fd04c209cc1a48c431f2e311a5eec0e701ca01b431b86950d3e315a3c4ce9f11fa0d2c0398f3d0f1238ac27b807300da312c2378e311bfa1c2c0378da703e2131407f80711bd6018c5ee8f6d22121ea43158ddb04ea08c40b782591b960d1c1a4838107b638625eec07300da312c0378da717ba1654039806d189637f40378da703e2131407f80631b7203427ccc8550bad38a611882589b730354039801b011e02540488d1b1c5236e40da84ab017d37f603880731bd60b741748dfd1c323e5e1ec94309edb039c039808f012a346c9f68e288f131e2447e474d8e9a1bea7b1c695075e4ce279ec8fd281e1e24039806d0c3201bc6258bdd1b4d3c561d2819a9e071f741a24e9f9d3e3c0c7694e9f9d3e23f407380d50a161864a0d4db58b2e36d2781ce9f11fa14f47814f138c32503a781c0e701aa447c2854e9f91fa01cc0368e9f0a7a311470584571c1d3a7e47e8e9f0f12383a74fcf0300da115c74f4f0391fa01cc3c48e0a9d3f3b4c6224e998daa365636985729a6b34d466784671f6134d622d844d199933de07180d50392089a47ec34b11c3174c98e48b98dee42d41a0445988b2119467248b188ae3f2243fc46d1f79182e3058fe108e23f92305c46708d23fe2300c45108ba116c7f7454b88b6115c22e8ffe86970d2c2a588fd10fe22c422b845108b6180445c845708a2116c300860b01ca0354013801b0e4630e467b83268c0349647f686011fd122e643f834b0a9623f430588b911c2509c31448e18696152c47e887f116222e422d845100de509c4708f0302de3a62474c23521f923861a5854b11fa21fc458845b1172509c22e806f11c23c540b78eaa91c30d2c2a588fd10fe22c422d88b900e201bc4748e811ce618ac13c8e691872073c69a82ad11c130e6013801b1fad23a61a588fd10fe22c422d942711d205bc77248e9869623f443f88b108b6509c76a887f116223f461c88e9095e0a946ca48e990fe09e41a58e9f1ec623a274fc27911c1365622d84911b2a05bc6a94d9585ba09e407e845b00c600f4053875f0f5205bc3158ecd046248440af82589173182c39148b18696152c47e887f0c1601cc03788b1117211b40b98e9a917301cc7f8846328c63f82458c34b0a9623f443f88b100e601bc30688b91d3a05bc7844d8385c643c261cc0e701aa141a45cc87f08e2152c1a588fd11621834039806f288e21fc233854b069623f4458860d00e622e477f899380e601bc0b78e949173152c1a588fd10fe22c4300860b0c561c8c45c8f631176264c1d588e111d30c4c474499386962436013801b029d22ee18282791e8522e63918027003633dc039806f286205cc73e48b18c1601cc7fb846708da3f8c7f98993287e188a305c0e500e61ccc45888b91176182c92a8f9a917701cca188f9708da3e6245cc73301ca115c22d88b90c1650c47cf48b99f463ff2458c0e701aa01c4037806301fa22c422b845108ba116c45c827911763fb47fe8ea9200218ac30e85071e7a3c4c24884af0082078c9088d94917701bc307860b1e1a05bc75148b99eda182c7b448b1917201cc0b9816f116122e6039806f1d3a3a7c236860b1d3522c67fb860f1e1121fe47e854b069601cc037806d263a30e444b887f19e2360c6778c6b19ea117c672862b194208c4a3187330e5e183ca188c8f1982040c13988b909da22c245cc06d00e650c4660890d12121aac44d487f80e601b444b931d28e2) (q (ReplayFast.packedGroup 6 0x4ea2648c02b003612e421840198922130c08f806d00c632449d48095080a18ac641804b0462006440e847c9b8f4b1c2fe4da98b5e066a610c091011e024c0368da918420e346144da98122025406a806d003607049a884a718f91e26038806d0f1232b2457c0e701ca03544574da781ce039406a92550a1618441f64d43834a067c6a145498a9205ac03b4cff80de01cc2b580e701c633fa4d0c0e701c601cc037802b003615ac4d0843119ff4aec2f6454980ee05b42a449a180e601bc2b594990ba61c0c4d085770afa271a65cc3d10bfa185642f87f48a9301b403d807701c603540b48c95197233a42258cf90a9233fc11545498272503c30a854919e932e6036807702d232544a580e301aa00ac00d8cb9044e08ac75683ef286934c636886d506f132e603b894b00da05a464a8c2d19720fbc1f38722997330b4036807702d2325407180d5044a0e94619cc330e45252e03b806d129632e40b5816d19a932e64a5807b00de01b4632845b1d15252e03b8139283601b403d806f1296319422b8f132829252e03b816b129601b403b8139283601eca2f844b1e26334a4a5c0770272506c07180d51972252c1128c2d0c36176a65cc06d00ee05ac09c941b1e26334c015801b1b4e34c421885391971369e03b8139283630b430d93d09a6301dc09c941b01c6035411385cf197301c4036807702d632ac09c941b00de3ab439183e306de332c1a4916a98f7039c06a91d4917700ac00d84b318f522be19292550a1618449e5407b80ee01bc039807b1d0e05ac457407b80f601dc457816b00e601bc0bc8e9c80f7369c03b88af197233cc01f807300de3c4c6d4870b0c5622ec0b5807b1cfa39946e38e911c4634c470c8dfd036a04847234e2380de01cc038816b1cde00fc09f87cf84620b743e78ddb07921d7c3d4921d04b137f6037807300e239bc16e8f131d36018c70c81b51bfa391c876809103d613b48dc4e1981c6035400d8225044e02f430993ca9bfb01bc039819d036a48e47234dc780de01cc0388e6f0c56399411882dd0e16038c06a83db1b8e08941a3819d04b21e9c3ae8ddb197e34c26edc2ad0145371e1ed83809b5305ac039806f1d3611bc7504da7915e01dc65c8da702d636a26d7c31307a136a6039806f1b8e3a6a6d3cf13281e33fe306931c99eb088c4654cf387d650c265fc0e301aa525c9348224997301dc4578cb90272523265cc07702ea22ba63dc539086131ae27b88d48383035400d81c1074602f245dc8bb00e63d0c62bc2751e4d30e63088c38985f006c90348af80da01cc0378c6b00ee333c4578169191d30ae0d280f5014922be039806d18ae33c40378c6b023e30ac457940f19dd22bea4b806d00e601bc63583db19ba07bc0388caf07d6330416e8349115e041427690f32012023c63d81b5185d30ae039806d18ae30ac67848af80e201cc0368caf00de31ac07180d5238a08941138cf307d60f6c30c81f11982337467782dd020a0d2426290f31c5a22ba62bc06d00e601bc0b68c6a9867183c98e49a19342160c4d44c2d8056006c2e2921e9857186c309899381c60354391890d87ce0e94112404d809a470a0e7c01b00520b34128407781ce03540e7850b00ed22d62c9834b8b96095e28a854680ef095c03b807300da0d2c6678ccd0896334a1a5c07704ae0d2c45a48fd80e601b46468c930896323a45ac07300da14cc6728cef08c233d2299c99319da112c67e434b8696174c037825700ee315c47e81cf00e61c2c2994789889632c2336cc33089630b229accbf0896330a0e7c25700ee23f41a5807300da073c29a8cff0cda323c45a8c4a8cdb33fc036866d189222d4646466d80da19b430c8c3b089e1e2464c466d889633fc0368c57116a324a29ac1cf04ae01dc47e807300da333c6668c890896186466941cf8a6a095c03b88fd069601cc03681e70cda31146678ccd099e112c2008cd30c22243465c8c2b039e30e265cc76301ce03540368063011e03d4024876f05d20b8c2838ccb1972124405281a1072631e2486c06d00e6333c26780e701ca203422086370c821a7c66d466d84ae01dc47e834b00e601b467f866d19ca312c486878919e930e630b8722839f30e40e7490d80da01cc2308cef0c2e2434391466d91fa01dc12b8cff0cd93696376866099ff009c00d86110b8a17240a88c5699ef01bc0368c69089631ba4c9c455295d19b603b825711fa264c39186170cda315e0369437189d264e4c9806d089e3124486c90d19fe3b4a4c9c06d0c66264c390801b00521c2c12893cb070d264e3368c548f5b0fb492a453584ae23f4038806d0cda30fa12bc7ad08d2095c47e834b0ba6264c62b86190a6a33dc037807302de3a1a67bc6170c2201cc013801b19ee38c43918ed3029e33fe2c894a499ef185c308807300de33dc0b78da699ef1c2c013801b295914d60398dcb1dda14d47854c57a81e264e3d6846908c6095c47e834b0ba601cc7de8e2b0a6a3fd245ad4272401227e376857290ab0ab405347ad84ae01dc47e834b00e63ec471187ad10aa264c77f942724f121560398fdf098a03fc0378e9510aa05bc45a485580e601c47ae806f1d2a038c06a822b044e0f6c0d98ec48f5b039c06a850b00e601dc12b88fd00de3a5430c816f1dfd095e3d6845708a201dc12b87ad08a201dc47e806f0c32) (ReplayFast.packedGroup 6 0x1e8e26f8d888f3f04b486d4789890e1a0a39ec12506ae059a365c6ed0cb519b610183c68c2f0a6c16746118d2a1ca445387e110d20d3436586428a93016c05e453588be126402480f909861004a018805220e1ff4416841d0af613f2299c401098649fc3af81cba20e10e203dc2272796089203bc1110111012e32093fe803301bc03b807b0032012c0e5845b08ae3a8ca07806f0096006403d80770396116c22b8ea311c23aa430681cf82ea396a0e5c06f00da04e46388453089a31bc63489a1263a01bc0368c710c1a05760bb8c5a809701bc0368019129601ec0ae804b039614cc62d8f13124e073c637947d12364172299c06f01ce0354015801b08ae14cc28281cf1cb210c4493891a8a67039c06a850b08a2115c299806f121a3962299c0e301aa01bc2e78533044e3962299c06f1e2612b472a41cb80ee05d4105804b02ba006403d80770272039c06a806f00da00ac00d81cb183e06942998505039e31bc2188c6b0a720772299c077003201bc03681cb183e0694105804b02ba04e407380d5070231ac2858c6e8703173c0ee41cb80da00640378bdf02ba15d44a5807b281e073c63788bb08aa51f427b870b1b72271c63186fb11061ac4430404b82ba006403d80e701aa012c20c84510a1633da025c15d1d5a01bc036801900f601dc07380d50702316c634804b18de141463d8491094a307c63680450992101461581c18eb61fe423e404b80da0064037807118be252c03d8077098651f427b81030c56317402582310a66318c16e8535183e07040e58c590756067c46a453589ee01dc0d282ad1e7231aa299c7211b710e06756806f0272115ca078380863706946ed415d803201ec03b831b02ba30e430286190a6605d40378e5d03da07cc722838b1ca514ce22e8451007e181430c806f00e2018c0ba8e551c9a397c72e8c7b115e133c6948e4f011e03cc16e914b0eba18ac725813f1bb5057618d86050c3201bc036801900f601dc62d8c7302ba30e429a8c210a66307a29ac4cf00de01b406a801b18f64d440e08c690922129c62c840118da04840cf859708f643940c4453380de01b400c831b00f618643028c7302ba133c62d8077008a03d40d2806d00de01c462f8063115e318c16e914b0eba376c0518c5d054a30ba0e5c53301aa01bc03680630036070406080bd18b212ac0e5812118da316c20281e10e7914ce037806d01260244630838d18b10c6e00c831b00de01b4637947d00f6073c299862b18b914ce037801900da0c6c4a5807b039e30b403b8db918c601c462f813904e6447ca2d431b80f600640e7806f129601dc09c803f08ae1174753831b0703510472c431b8e1601bc616862b0c36399c6798e7f01fa01bc0388e7104ea038c06a872307ce089465f819d0f9e34ca0e7c06f19ee114422b8e96803301dc0b580190a9201dc08f894b00f604e4036816906360e0430c86170c22369c6438533039e18ca299c06d0c321e7a1c0c06d00f600642a48077129605a418d88fd0c1214d4309861b023e14cc1c0453599d6112c67d4381899e07c43c4806d0e4632041f38535197e0b743368381011e03dc889479f98464cfc4c9453380da1c2c29984e91e261e7c2278c8c863704e407380e301aa0c6c2c985150a8e17342e582270a0a23f218dc06d0e16163429984e90f45006603b81690a92252c18d801900f601dc64b807702d6252c18d85490c563c4c3858665003210642ba80e500e201b423b8cb119462044444904b0df6330c139890899c714442944c978e16047c09c80e701aa01b40b58c9318f622bc6118c87267e264c2c984290a09264e0368071190a0b740478c390c0a338c0f884cf21e60d1c1a4942319150c6e00c8549129601ec03b831b02d636b407380d500da264c4938c969b5b05ac3d185390e4604e407380d500da447c7568c978a16324a3d1d48b0f45264e30b861b19251e8e038806d0f3e1e8c31e8cb11e2632123d1c14513491e7e0368cfd1e26326221ac8590bf90c6e0b48076803301dc0b48018849708c46d6401980f6115c2a48077129604e403684350032264c9d48c230e1622ec6dc8593190e0414980806d00e2321416e80d50036030431582a51906012c118827304961e7c3d190e90fa2096418d834707920e024c9c0e301aa00ac00d82271d5a249c8158431123714e43914019886a01ec2a4894b00ee30b400c861b13250066015801b1d7a01b422b8c23095601c400c8c84921b249c39144358a9201dc03d894b121a10a464b854900ee01ec4a5890d0a72011422b811f0b1a10d4391891b124f0fbca4b491b813e01b49d4862b1b72320c16b8c87055a249c277891a886b023c22b807100da3ab464293a90c5632046418c8704620b7413982ad04961e7c874934b086a096a64bc07700f6252c2a4890d192304e488f4c8187da0e1a486c0f9008a027c22b84e9023e01c403680630056006c2188491192212a46fe890d0e1618ac6408c85190638643038db9192e321c0f882732421386625481390c4a177ca1481d31195320624880e301aa01b430d860920420f9c112819d036e02941c0875f068e1dd48b3816103e23202486c4570056027c648801b086212a46fe80e301aa4ea430d890d204137f62c9870b0e124ea47568722992300ac00d843109d2038c06a8c9120b2173c2c982270e16))) (q (ReplayFast.packedGroup 6 0x2dc7cb551d8af615fc5c8551b8b0e2f0aa8cc311056d184637186108a5b1d3429655178e6a4f92820d1d92081545618783cc804b02640129506aa272bd41888aa0aa231b349ca550faa060e5a5a1c6db0dbe1b745a1550d89e61ad2793cf270dad542e1d294fd073254260fc81d6aa0f0e641cd809b2a05541604c809b0735496e06980dd0456496aa81c33b067a00e2a80c22b03b153fe27b900ca9fb075c0ed810904554abe44692aea9f729b418b8b0ea9f312ec086850aa9ef19f438954f5843e0fe2a79c6f118d553c6196833ea9df513439454ed84920cfaa75d327224d53a62e694c78a2a531aa73c6950cce1ad2a72d2cb075e5132a71c13926015386124945ea9bf19cc61754dd8dbe4a9aa50c7172941536e43094d98fde0f42a6bc213299206c2a6ac03929a70cec36b54d1827e0d12a67c2ad06893e8e7d186bf0d8e4e52872d0e50df5533610985f8a99708440d554c98f221e5c849871b0d8e0d023ebc13f041e1f5aa63c58d0a81531659c8b69075e2f52395c6e30e55530e03e81828e570ebc39554c189de17daa5fcf5304f2334aa5ec50d0df152ee19a93ce997f0cbc09f8cbf035d52e609c938e9f474a9c3a286c31f4552de14b82d4a96b0cd41e18396a967404c43b54b184264ecaa57c3af206952b619a86eb0dad1d263a486f6a9570cd41cf54a9875e488285dc5cf2175529e0a2852aa94b05149a854a38fba526aa50c51126c5527e849949b8d860cfaa4ac1451b29524e10987d6a923042405e537ba6f614c2a46c24708323c6a95ac20b2569522e19786e50d9d52165c08679153551f619a94798dde0dd2a38c7f72285519e3f8877f0305518e2d886d6a76f4edc807546184920d12a2fc32f067d3c0e781871aa8b70e8444e44a18142128285bd0b70e3551561d08335077a0e62a29d0230575511e0508899104a1282a1fc579286f051c6ca5435803224e2a17c059017d50a61979426a773084c8f5521f8af236569e3921e99034ee46ca8569078e32023ebc3af0fad42d685a86f4a84f091c19f54238a4a06642da5415813e0b5a9ffc7db0fba20ec38d86c50a5d4f8e0a392e9a5d214ba8f4c3351ff53a768f488aa9b2b365474e53dd96560ebc5de53c3866a0f141cb4d9583fe080c6ca839c9d3b0e5c1cd86d31d394efe83b839703fe066a9dbc32f1dd14ea637686d6a7431354285535d8dce198a9a8d0e50df14d2e1088dc6a59f03ac1e3442b8b9610ac9675345874e22729a0c0191311260e00c898292ab00644aa533f81d6059a30ac61507a14cf601a802302a94cde0a29333865e0d0a997c14506814c7e28f8038a17f051485f52cb8dc60ebc39452c78dda15a2946c6ed0cc54a0e2be8b8ca4fb409c94f5279847618ba92cc667225e3f5e7eb88a6a49719cc37a523983fa04b40cd521f8df2220c90ec7d5106a3a8a908c6cd0a55481e12384190c65480e08b850aa3ab3ba437d47d78fae4e3a7cac7151f29444e33e9112a3a3084c0d84f019e0214aa8e2c1470689470e33e862c890b1214297516b8e163222897c6e128a5444e373865aa1e3424c1a250e5a93a220a86bc511276d405e0a39016a19f00e4865c33d0a97148436b44098812152a856c52102c64bfa835c16320b7148409b5017842640069c78d9307a13ff69998cd49ff307d41fc4ff7863e0b5a7f9c0e904553fb603084bc9e6f3cdc8074fe5885a3f8e12786329c0f381c70b87251c253f5e44291269f47424c1a04f9b8d2a4ce27cbc42d09793e564308883224d3db638a886111064f0a7a1c7150db64e1a79ec31726213ce617783289e4f1bb433f48c58032231278dc5311e034de41a24ed7803225c2762c2130355259e10985fd12ce06aa75cc1470426373a754c6e104aa184271ecdcf1c6a17cc71e4ea3a5d214aa6c7c1471b1d3a8638a86db254d3a7e89786fa9d3b07f42b94e9b81fe480a3a0c1eb0e810c6e080831a9d2f50bc76b4e9580d24d02748c4c5267939be0f8906a9ccf03fc85648e1812e2382732c11524f921562ba94608c17011c42a46018c02182a72fc1ed27c539762e093be9cb713449a24d9181f23642726c119265d392e17993369c8f0b941484e45899241ba718c1f3202d228e17388a29a53170c6944c6f8b7e31ba62dc24118b511ee260847a8f4708043d14e23840236a267fd11f19fd30ae0228c2a9c33173ca424dfd85ea412a6edc3af10ed36e610391b49b5b170c9654da7825a4a0a447c0f3111d36262c694669a871cbc9d045ad840216b2699c6410e7134a60ca85b699ef16d436a839c99e7139c675c2fb01dd32fe84a8340994713cc2fb4c978e2a1c5c4df4c818da60e5a63dc091012a143c28b859f136531ce44286f698df065446a4c6d847209a2635c33506e131a6178826e98b70d541364c59847209b262bc48f0d110976946825c985f1af499286fa985b03f439c4c238daa0dd2610c3db263d307e200843c97bf0a9c8e64739a51a1ce24d0c4e71327081c2f6494b846a4f72493c05d02ad246e6a1935d1d71243608c81150c412426377865a912f225c47ec6670cea2a1a44bca890cd62e52204c409112d21be08883288a97102467e886f1a0110262a5840891c301b4083905a91ab145c2da48bb8db6432c393447b8806124c23d48af878e0e841ce48698c924fd23fecf1b04f2315a3e7c10f0111) (q (ReplayFast.packedGroup 6 0x74a7b9d0a1259537e612a908499ef1b5c097856e990313c44cb490d89de24325bcc5250b69271ea4e8872932f1a3498846cf84f60a14655463f8c7e1b3a45dc68d270d19b61d5829b0d0a22ec33681950b8633dc1cd8301040e48da4bfc4f709e62de2486c41b0aee3fa2336c66d05361a1434484e123aa123c20a840d005615c445d809d121a17344bf91c30b26265a4bfc3ab0d3e482406c897f0735265e1d5899705a60bd419480d70bda32024cbc3ab015e070c83b839b0da648bc2b4490d8cda22ec14d86850d1213848ea848f082a103431689970ae20eac39195bb0e6a1b4c8e187050d3e03a4882466d85361a1434484e123aa123c20a840d132e18cc1238035005619b445d809d08f20eac2e492652b760cb44e382c905ea0ca410d928703b204e40c2956d1bf224342e99282938f22ec8ea866d05361a2434284e1091e103431984150c5a265c1d585c924ca1c8cadd86d3065a091c1ff802b006e15c404e8479054a0b4c05789c71872186c3038df90e2e0dfc3328693204e3dec76d8f851f0e3dcc7c58f8f03ce01ac049844b0986040c21c910722120b6417182691e813dee2e4869329f61b8c7bd80ef031a0e6c0eb83ad02724e9c3945027976e2dd455a868d1d530c5c43a4df9a98a2da45538b39062e48824e3c37f0b9217bc33286930a8251741cd8185031a03bc16c869d1d52409c9da839b037606d44e38edb02ee37e29dad4fb0dc615a42e98727224a1672813c71717922edc94f868d204d3aa6a628bd1154e2ce47548bd4a3ab22ec14d8689013a1a141d580bb0b9e3f949da848705aa0bd4126832901aa045401c819103b119b645d829b0d0a1a24270809d08f21a4c1d5848f005600d420684150c6618b41238665132e19b42e495bb065a504c16482f50652086c94381d9027206148ea956d8b164c528eac541121a174c7eb91d52507167442190930685475694191d49faf3f5ca445283a5062ef2a09c29b0d0a1a24270848f082a10343168997075619b42e48723006a00ac2b8809d05a602bca09861b0b160eacab655bb875641dc1cb818d236955b62e4956d0de606340778f7b8d3a19fa4e3cf8d1ef6271c14987bb0f315176180922f0436141c3105413a8261a74077821b0a0e179c3105413a4120e5c36995b2938f06741cd8fad036a3bcc1e5810103ca085a4cbc29b07560cd47fd9209072d19b614d86890d0a1384247840d0c6622ec3168247082a00ac2b8866d0756035c06c86652b5e17b41cb832d190215d48ea466d8de622ec14d86850d12138404e8735258a25fc83b86d30de60eac39a92c512fe0e6c180922f0cda15ca4bfc3ab031a070c07782f505a522ee14d86850d12138404e869307562744add95bd0da656fcae095c3032a170c67b945d07364d142e9922f244e504c332897f0aea22ea4bfc9d7132e253c4e386e312fd570eae0829b0d121a1427095bb0756274404e848f005648cc1cd818d01de0c7416981c3036a4d141c183f292ff1a344bf55c1ab7e0a6c344868509c256ecade86d3013a0eac05d85cf1fca4ed424382d52a06411ca09862b0a1612f245dd5bb0d260eac0ca85c319ee0e6c2e9922f244e504c33288bb268148ce1df9232a8bb56ec1d581950b8633dc1cd945d245d56fe2e493caab7b02741d59077072e06340ca83bf01de00ac24793e507c24ed2addc3ab015e0c7c16955b98afe2e32adbc5810b122b5aadac6ed0cb956ce2b792490ad1245e00c8916ab6306542dc55af81b2035c1e355ad870e0dd2ad5c6ef0cb956a61d783ccab4f0df438755a5902e20aa3a8c3af0ea23e6a27fc50109fe03baad1c5cd0a855636197958d29b9568609c95308a1b082c286509d88464272ac6c5752b1a150aacfc195073156762118546ab371f143f755998a3e4ea2a59c5d5296620caacbd13909f956561479006a93f527c3a255938272428a9cdd39b10e1564659a83af179d563e05b8380ab1b04e484f558b827256262e690a2ab0f0cbc99750a38b1a4b5a46cc8d92145371e2798dc6ab0b15ec0a292118e8a427c41b9210ab070514781558190c21fbc6d7557f82d63a024d3c9a70bf155f66ed90a1a142517aabdc2151971469e8d386bc8f031e04431557986264034abbd55b079955d608781dcaae742ac6c983408c87095432151f380e647ca9bbc5cd032a4ddaab8c1452a61542e0ca950aaadf15b42b784e30bd955b60eb81d900ae0552ab5c1451e3555a617f93e6aacf0cbc9c15565828a4deaab1c62d00c20942ab0c6f9202a1ca2aafc4f7185d55762c28b84aab71d2c3f9450981d61422aacc313062229caaabc31715895556189831114e951c610a94710e35554e18886b6aaa313cc33a8311185d553e18988749a9f0c4c6a7554d804200cc0aa554ba152338a5bbc4f716ed552642f8878aa8f0c5c52a5529aa52551602d81daa18f431c2185543865a509aaa0c359072d24161ce8905073154fe18986b6a74f4e9c452553daa762b3418b8a56aa770c4c1888a76aa7313cc843472d90c2229439655378a3a1b5aa9ac145270154ce1248aa6aa630cbc84f552f8b0252521a7c32f069d54b610a83d0aa57208c41c5087a10e1be2a94c1d703b6042406054f3877a53caa93c021006e10c2a92c6c126c5548e95787dd067e1b1c36192a6aa432ec420d8b92aa3f1a3c9554f978b9e) (ReplayFast.packedGroup 6 0x59ce34793109d1709e47394dd19ba205ec0b78e8aace359c40bd816f1d0159c6b398c6299ff59c40bd8cfeace705c46625671994a05c462e566f84de09ac1b090c0acdb00f4051566b82460622b34c69d053e1a12b33c4df27d5599611f864b04d5598e2ca819aacc342840a7561781ae03ac2834dcb9b96585c621565f82d23452400c8010ec559760898088acb70eac8824a159482085450a4a1d944a287c2ea8a1cacb3044c28590e30a06135425d56578e5e18a2b2aca0713d209545205653847e0bdc1345651a31609bc09880e902cd593e0889136a9fb53f40fb81d6ac9b043c115564ba53a10ecb24c011002e43f2b23c5150ad951367cd83172899591617a9183208d48b6229922cac87134c26385f6a52b122494a564185fe09baad8c72f2b6158fe2228660ab97137c247558d8b0e1604577550b8a3615023e0c48d0b6508de11b87c1052152f60308f74985b0b746164eb78dc63adc43b5339a362135c2b450f783ea026408b90f6a65f089c11285c724bd4c760dd819aa2f301948bc518ba18209b2847c65120793ab608786289cd3026c17b80ee9c87132420284389c5f04b471143d787c60f5c3914e1183e205826e5c17502de367a46ac5bf11a933fe0b78e6893af03f403f49cf8ffe107a4dcc68d231526b60ca86d5073126a672188a48a1b161c28649a58b86542a4cec195129f0e941cc494189a208c48b648db88f21a0a36cc147271d14e62e6908e86970d2c286c6e913050d2e36886f10a1a006436c8939065e14e446d834b0b9604e42a085752729236e00c896f0d1a143437886ed0da200644c489390e2a563400c89890e2a039c07185bf0bda4c742ba95ca8a7300644c487150de224e4368842911b6563429c853f19fd236e346896e9067082c31fc579297914364bd88330c7e4c742e986d900de01b4013801b0b0e055437c850d1b5520ce07380e30c7e4c742f686f10dd21b4c4bd80d500de01b44d48ed3028a15ec6d58e111d5a3084acf82268c7f1bb437886e90db2154c4a089cf129e0cbc4bd89d71352038c06a807300e201bc013801b02aa051431f89b91b5a236c113938f04221f4c6cc8dcb1b82404c3208349267118fe0a287150baa54d42888df31c5e18fc41949418aea1bc44ce94951281267636c86ed133a15d437c88830faa561c4d2499d865e1b642ba897b0df2220480988830faa154c99789ad225e17544ce8dad11964e3a997c6d90aea1be444187d5265d58f66558641199d4dae9b586f4ac7701cc0389612a5530e8c954502780e601c4813497b803225eab1cc3790daa15bab19c70b2639580e32b95bc8637011418d55b18dd258caa6cc5c32b61238610388e08c2f0e8c30b460b81ee182aa67c5bd2c05064e2e18192904f16fc41343b985da0ee24eac3a913a948161719204a8d709d4a3551038c824d1c881825ea2db19048b6804a8567533c158c71905620acca6c54cf90c21d143f79093299e0f42b1bc31f063a03bab1ac05f21060542b19c58f0e1958c602f8430ac5f045c88e52c1a5821bdab16c13f272958ae17a9334ac53384466a816b1d153fde2ea8876815f02bc7fb562780b6017c0e955018132025ca805625812e027425d55e18c0233a4af08d00ac4724b492e84b4ac43058cb0fc56f2bca15b2ae8d5c32ba158761ae86d69ef7026404b80d301ba3dea91bc6d525f90dde1bb8786804b0e9404c809b01ba037c91b8024ac37041c0605619884e18b2b0bc17502d2318a297c5110a5d58562e98622ac271bbc3305611849a18bab07c0d91fe558360ee81d9024e4c52b05c0390322541ab04c5090bd9581e37893dea56f174c95b83ceac0b177cb0181b70c45580e2ef92c8a30b461464494391889152e376854aac03026404d839cabe31c7c0ee550181a60374a804f75813a57c23d1c5ed0f463c8e10383989ab335647ba8d7505563caa6accd59054e0ab46b74d599ab20aa479155ff870e0dc25bcd5c32bf9064e0c98b78abfb14749e655fb90a616daafac0ed2be957e617782f50d09142606b8508ab9f18bcae795f780c218b2afac0db064136460248d90abe708f4ab1529980664a62af8c40d007157be24784df0ad536ae0e78dcf18a205bc6d54c71953609545df41cfabda073c63855ed82d205ac64a55eb882a123aaf4ccd51f1a09e47aa55e785fa09aaaf2c4e308914bde37192f6abc7123434155e1889e33c20c7c18f0b69577e00c8c9f11d9507e3488a96a76b4ed470e53a78dde570c36b4c9fa74e327ca0f8f18abbb0c3c15a55db84920a1aaecc37502621b5aaebc2070ad557561ab856eaba711542378cceaba31bc42a555cf8d12453431755cd99c62bdaae5cb43254d570e19b95c2a3e3016c8f855c986ae1b5aae3cadf15fe15dc57955c581d61122ab6c55b24d94e9eab693a6ab870ce401c55c1803223b2adec2ff04d556ee2c085871701558636d9560aabb085427785fcaa3b5474aae8bc0aadb09fc1398caaaa3733647c882791eb153ee378852106721b5aa62cef719b205bc746545d8b9a146c01c814b0a85504ea2e94132a35527637886d506e151765cc8bc90aee2f62a09c57d0af22e4a9dace9302d633829d3cf41283e32f2941c05f02a947563f088a6a20b172493250a1825204ac36b50278cfa1b9c33046cf8d9e3d0413e8cbc9f1f147c20b4f7b8456))))) (q (q (q (ReplayFast.packedGroup 6 0x1b2abc0c4d109a6346c2a88d22877318ec13e82eb03be0ee468381f71a1603ecb70845d2eff156468d43b985d6077c0b78d0b03ea07ec0fc8d091a46345c048834904be43d43d580fd0fce0ee4689577d82de342c68a815b264603ac06b80e92096344c35591611a3d5dee0088d11088218dc9ad57798c563462bbbd65301263442bbac2bf06495dce1a38268aee303fc8bc425d88ba09f431e825ca2f718dc8bd576f89be348ab9ec2f126b209bcb9e8d0caedb5c841418d0d1a2a0d7c868576b822a1daabb4c4c1080611f2a01c4c3105a441ca0157678d023442bb2d65d1a3d5d8e3538d1e983f1ebc4068c1eaec31acc68f575f88d25d76224840b1a315d6e0f7806706923d1488490f30f52004c1304f45801a003c7a25759812608d412594091a1a09e487d8c1ca2cf09843bb9166aeaf0a3c34e868486d3341c1b48d16aeab5c8c68f575382de3072ba8c16f2e9f059c683462783e207b40f38d071a12189c685574d90065c6480e900b1a3618dc325843f08ba3492ba5cd1521de3432b7ec5511a4140e6b7e9038ae9343ec68657478ca20204224574580da0444077574388ae116c68f86051a415d060f282df10295cfe04982e52211467e16e82e31a26467c688573d84ea34541af8d0ea55b479c956573b8d663492b9cc5551a41599616c82db05ba0b846888d0f2cca349ab9bc44b2e6b4fe468c57338d56344ab98c10f26363074b8f827f00825c82168c23f04720b44b97c3a705a95cb61ec8d1485a308fc11c964f05a15cae3558d1eae5301dc6895727a2765c961f58d14ae471acc689572181fe01fab8fc457089630748ef8d18ae3b0d7c68a571b89a210fab8cc3591a2923a604988e8ae2f09cc13c8d0d183a5c5635591e11a3d5c4e32084d1220e1ea421d80170095041608282eb04f25c4622b8d32adc318ec16596e0ae1f341c2b18d22ae1b1e7c68a42cb8006003c165570b874a0e02b84d6ff1a295c1e883843eae0b080c0b38555003e3484229845b1a3e5c060418c1cadff5c0468581d5025a5bfc6848d1303da07ac6918d1707b630846dc931b2e071aac693570183c2369c68456ff9b4e34240f081eb1a16345c08a8c20adfb008c04156fb8c8210042688440adf30b248f856f78c8e1b5aaddd5151b2653b2a8ed51d19d2115c7f4551d8896114467c5397aa3a1624add4ed98be63b6275aceb5272d4b862ab854d0dad39467798c8902e639426ccc17302f205ec6cc4c6187464b82620cc4102da3182695cd2b05560a9c6974d2b9a560aa473156f596c2051c50b55c7ab1a571a2b3c5670dad5bceae192fcade30594b77c6f10ad95bb609f814513ed063e2e1818eadd7173c25a56e99d0a3332719d6e91c66125c68f56e98932124c68e56e780461122b72c05702ad101e203882aadc7017c0ab56e185d609f43b2551ba6b64d6416a5433802a10e29c6ced11cda05bc65552e1a0ee07fc1cb4f17828a28ca367c6cf2a353a5e74b94331931380e09f8c9a9beb14449708598994f329c10a821113bd329e53b820f13d132762f695fb01dd326e7018c9b18aa09e46fa4c9ba71a09ec61f4281994e0a0478b8c9b194e0a0478b8c9cadbf42849414ca98dd216343864281994e0a0414182771951326e13d8c9aadbb1a4415d4615842a18542fc5001827e4002b6dc51527515b6627985fc9b7b051c84f491b923636f2b12c13f1f4558062e584292c49512ea258ddaabf7038406e809d013257eaa80c71d0e3e54029c6c27d050a378a994c3a12c013ace34793289d5f370c6a581a31d6536c69c68db09a8b351475781a31b7d3c5e13e828505063c5ab6bc75f2dab441c72156d3866a5802b68c09b01320cd483b4d478346351ab67c247216d5b362de85b8ad9714542c5856ead93026c04c96c787420e6ab62c51d0b7532ee65d8342ad8724b492e84b8ad830e8c16182f3073a07fc077429787465b0414b950ead8300e40cc9506ad7f00d414d833d25661a2483b84e10332123a7f1c42f1fc55af614d83a32d77185c16a810b017d5ae61268d3aad6f0ccc09e8340ad6b0c0434256b389c24822b58c19d11e9443636f910d28bd5abe0ca9454ad5b088c31156ab85362742b54c5d30ad15a9e16e825aad4b005c12d56a3895e4a4a47ac0f91c86125447a56a1847652f2b4fca43028e2f0251ac14514695a7608581dcad371bbc1bc46438dca190ab4cd12d2bb516b61ca85ad0dad5a5e1d59266ac571c5c3a255d18b9610a42a05449aba200e27a4c4e72c5534a62448d289e5b139c26f86829e4708047914f1f8a3a57aa653cf1f2892329a78fcf1f04f209d47964f1f9e3e09fc7a45695862e294ab49c5f3042d5a462a793e6ad1f00dc017802900420e94a87568d8b7e1c8aa44c5d52911586e2de85c90335542e2e6950aa7ef100c23e93f7083d013e027961aad17145496b85412d13017c83d5685a23e17142c5805f0a81518ea31839caceb1b7c9c24e2385360e6c1cb81331c461a2275ad6851d6a59d23d0c2ad002e00243d087a6ad0f049c09585b4ac5f026c17d962ead0b0694b3a4d39834a067c69c568385d2097a699c4d11a655a06079807eacff0794081876ea897512c9d9567d8c3e045c311567b8e5e16443865677acee343ab3cc023209d36f66908dbd0342373ab3bcdb303423702b3acd4d033e34f275ac1a31d69) (q (ReplayFast.packedGroup 6 0x1dbc68d8d231a3a2074837c59720dd3a46098812f27523a42bc8c7a72f1f1ef414a56a5819209ec13e8d132e8a3072748c69f10a138c6013802d019203c4a0680ef09b6347a428c12d1a123e646878027005a0324693885101e250340778d1f09ae136426a8d1b1a4634742cb93472d4a38c2428cd27025a34240f58f991a1e01a404881372f1e41fc8dc910910a2441c7488d1b0c825bec72d84411a32005c87e93f900fa3072748c12d1a1207ac01a85630ab2348c69087251d22497468f578f8dda5e36098978b825e1b5a83fc12f025a134c2688d2320fe346a7ccd71d1f31196632c86d6af13347c98d81132e6f5d4c6854137a9f604dc16c8f99806609a23c5c4572e6e307223fce6f1a0d04de68782e31a220ba468b8393006a00b4013801f2a0600cc23f8d230a42433c2b2813688ff343c1718d1105d6349c3408d1d05d2345c1c98d0905ba344c016847f004e392c685919f1a3e033c065811d0be6165c72f8f990f1511fe68782eb1a4e138468e84e51a3610142738d2305c634441748d17019e04741c98d090b2e397c3c5881d08fd467e1758d270192136c8cf57879a424c8c0bd8d151a160d6c8fb578383e65bfc1ad8d16ae1b07c40f681f31a0e3424b868d16aef308fc3425197898e0bb488441b79a2e07bc68381eb1a12079468596ff232e0d5c0db83968a130bbc28449d784f2275ab9ed35b0d0950ce27280c905ea4dbcba2523f8b2a175a8c0c6370c7a460469251f9860204448a951bd8232022288ec2f52239461e13991e11a190b1e16391f8a2f71a4c68a904b05de1a12173c2e703e6079c68b8d0b2e5a48fa3b4d1bd1a290b9e22b940d09a201ac1738093237220543b790690ea620348bd87690c82343c9ac8c691a1a0d1c020807f2e7a341ca198e108ed3024c17384d100d650343b4517b80d650343b7880d22f5402631b843e9e770b9c14849b78c6e26dc68782f106520c946fec3a72a3526de31b8641136e349a1dccd131a4a1aa469342a7a1ba252a064cf3b054e032468f90091a3603ac231846f1a32349481e86490772349a153c0c91a3e0a9c2628d232012346cb7e80c91a3e0a9c2628d23040a341c0fd864f82e2342a153cf3b1bfa342c15380911a1207f4b0142a78192347ca069187054e343c0ef864f1a4a09f4bc187648c9f402468d83b91a4e192468a91810c9d59e6bbc8d0c9bfb032468f940d230e0a9c68781df0f9e07d40fc8c1d1a12345c04882e90eca09e468a83b91a2637f4693540d81fe040ca0651878c6e461cb3c8c1c880f101c27e5679a012346c07580d72cf211228c3c6372012346c0648d1f054e343c03481df01d65e1c224892d07fe102c68e8d19012a4cac0219186af0f0a9cbc18d0eaf0b024c04a978b1a2147360218d18a0130a9c68790091a0e080c68b82e903be07f468480910192347c0fb8d0b020601a4bc28c1d08ae130c884910701d603a48e6577f889648aa8e6c43f1cb618dc34f8d26a0134024685816f1e7540260648d1f09860a9c68787cf03ea07e460e8d091a2e03fc8044be5899e2f9468d40c981923ceebc28c1c81930324bbf4be589a6132c3e6cd271a3a104443440c9af0e341c0fb8d0b01f607f46848091040a348c1538d0f05d20324274806903be2f941dc864f1a2a156468d84cf102a1f3479d8d1304f24734347935e9e7703ac06b850b01d23cec61c578781d6035c327927582de45846854509857e49d2064c0c901f6342c07580d722c2193a064c0c9054e343c13e81df0a12346c31e845d2c965e0e174977faf12345a284c2a71a1e09f4bc38d230192077c2848d1d012a193cbc48d171d2a1ea4bbf85591a0d5dfe174834904b2004c879450988220a9c687827d0cca03ac496906d0c6e142468c804308d201fc3a990e91b063444340865c8a1303ac06b825e81930a9c687827d01d6035cbc38d230996347406484691a32097e252850681935e0c69380c92f0e348c2678d1b04be1d4c2658d1d082201fc327803b008634642528ebd0a11097e87480cf054e343cbbf86371b06097c688978d1a0e0d2468b81f917b95e361028d2309965e2e3408d1caeff5dfc6919787840a07ecbc3578983f2080cbc3d6031a155dfe265892d1a395a4608080fd281b342c3e78c1ca693346481f8d1a854f0a9c9a48c1d2e3a50329a4c2a701d20ee43278d271a2a0d7c13786552d210a9ebc282a6a573194413542a7854e349c1dc8c1c854f341c074934904d609a432583472efe30740b78d0b1a2a07d40fd81f92572348c68b82a71c214d2606b8021209e4d2460e960382de341a9a4c23f0482342c0fa81f9073d0a9e3b9877b0f7a2034b01822f047208fc6868d111c8e0a9415393491a25580e13596030c6e192c68d8d25099e117421f540d81ae03a4a06578581ae0222bbfcd2500ee344c31690c52ec15df61928d12abaf080caeb56a590a220221dcc3b90c9f3484991817b03ee342a1dcc3b92efa342a1dcc3b91a4a03a40b78d071a2a5a94687835f04de09a4327854f21815a96bc1816f1a0e156468d80fb03be01941018d1705da07f4684809122121ea4883977f1cb6110403e96a4aeff1904bbf577d83ee5df468343b9af0a342c0fb932307723452bc2c17b1a2a0ee4690578389a65e04691820526450ee6bc086650d2603a41dc8d0f2efa341c1af826f0ab2) (ReplayFast.packedGroup 6 0x18dc138836b0dad1936019864c913f020c6878033113e38c4b488d1305e21936326863704d538c668b8e3106da346c08e804b1a0e227c708877b101a1dd40418d0f03e239bc684813300ce04dc01990f32e7e0044688844105ee18dc97e82709c630db468d811d0096341c44f8e110ef620343ba80831a1e07c403381371c6243ccb9f977a9c6339bc68481352d22344c178966f0c6e193244fc0831a1e0d1c025836d0ba639bc68481350066227c13640838096341c04183492196345a041d07f1a260db468d8e311a4e1904041804b1a0e07c409b811d0c9a3d1487950cba0fe344c1b68d1b1c62349c320808301920d1c8658d148107012c683811d05de0bcc6888d170692020c708517baeb6345c68a83d9227538c683f8d130096341c0f88e6f1a1204dc08e80c905ea38c4bc290f322f60d246858d1707be04540c88224a2f741fc68982f51c62012c68381f1026e0474879816f2cbe0d2460e91f91a2d41fe00f907f20dd423e320971720b541feb48804b1a0e07c41b68d1b026e09e482d86410c7a349c69297850096341c09b81f11a2a0474879816f26460d1c1a48d0b1a2e0f6c8b1505ba53a59242204e6f805a009c0258185006a007ca81905a9cbf4c6cb9b464fa2fe3472326c36d1a36012c683811d004e00b406480f1281a03bc68f84d909aa348c7378d1c8773135c68f436d86da012c683815f0096341c1b683b91a1e34541a48d1720fe307472f864f0c6e0d1c09b80c9211e193468990cb87b20f1a326c64f0c9a194c865464d9a4e1aa4692864f0c9a432a847c2f305f2344c688969104f223a21dcc64f06da0d1c01986570ca244cc1dc507f803e021a72fc01f1cbe41be0438c1c9f33594c3424e5f8c9e012c01a801f004e00b401993232f02349c32990ce9843345c9618d109123012c6838027005a0324448464f806a193c2244891a462046468b91950692343a32cc6ab244e349a327c36d068e012c683801f006603b406d82711a1e0d2468b8d15209e3084b9b436d8096341c09b811d06da12fc27184dd09ae348c68e8d1f03e20254a0690f286db007c1b68d1f2e020db468f804b1a0e193c0b78d0b26364582327c04b26450db60258d070cb2348c2a88d210c9e0db460e464f8f9e193a32cd40d006a112431b85210096341c09b811d03e2131487980911e8a342468781330cb11dde8478d24886f10dc03f456784f2275c21bc00704b10db6025855126450b2e13e82cb21e9020e3bb894a80f304dc08e803321e60d1c136404b825e04c402585671a35012e1b6804b1a4e0bfc687813705ea344c034812d1a125a440978891012204c408e8079031643b48dc84cf23ba348a03cc01f06da03640258d2705fe343c17a8d1301060bec6888079046a04dc12d904f183a01a4b488891025a342404885951cbe1d548a584c9098610dc68e8d1f13ae40dc8e64e5f86da012c69382fb1a220bfc72f408384f241ba03cc36d0096349c17f8d0f05f6344411a81372f21012e448836d025a34240488131025e04dc0418d1305de0bc46888d0f1f321e9c02586371b0601dc60e827d1a4a01e48328d1a80f3343c03484d1229603ec8bd404b9f321e9c1b680831a260bc46878069025a34241778d11046a2244048813720fe452c9318d1b009601dc03c8c1ca4c70db407691c69f330db40418d1305de34441788e5f9a1e08d409b978e8107020c6878d15025e04c4019835f275209b2041d7172d2222441b680ed025a342404880350106348c2698e5f183a3e6468d92630c6e1122931d69101b2092cba44f99ad22190412597151a19397e4488069025a342404881372212441c3b690dd1cbe346c32094170095397e448812d1a12024409b836d01da04c409780350eca419c692855908e234823b2c76522f218dc428c0432eb9020e83f9691003e214460e86ab0106347a428c89100d204b46848091026e44242b18d1b10a25c4a448c36d01da03640968d09026e009c01680c703da07840f58d231a16345c91787cf1c960bf46938c1d1a26343c13c85631a3634cc428c45b2e710db61b68d1b026204bc2b3436d86da349c931802d004e032444880ef01e23e64687812d1a12024409b864109a2214468581e1253a5062428c0f10f9e4c6cb8f8d3318390db6448869f019204b4097813110a2345c1b68d1d0c6e49c472f8d1a86db1a041b686d69cbf498c01680270192224407780f110a2345c7cc8d0f025a342409b811d0992397c691964b03c2342c3e7931b2e3e1ce460e564b812243d4b2583472e09397e034809103da46e48768e5ea4c700b401380c9112203bc4288d171f32343c9318d272e2e344c68a835b07b256ba931c02d1f32343c44896a51a4a04c409796f70d3d0db61b688aea37b13742728682912322447188d27237a307407e80fb1a2645ee8bd8d0aa37b503468f87cf1a1604048de8d129d23498c68a489190a2345c4488d1506b65bfa448c4bf01b6214468b8f991a1e01a40968d09012204dc00f876d22121dbc86e9107103a3a44693979309ba135468d8d1f0c82224400b804b2e2e344cb9683289123036c448906eaf2704b46848091026e12fc7cc8d0f00d21dbc40e8e910d0541be8278c1c9d2312fc27284e709c2346c691906f1a3921467cc8d0f00d204b46848091026e07ac4288e311d2212fc27284e709c2))) (q (ReplayFast.packedGroup 6 0x1e2c8b08d128f17472416886370fa2346c8ba8d270f1634949b7806d0192307c68f84db218a03bc68c82ff05f6113c2008d0f1a2209ec9098d82983f1e2cb9d42d18f1634948c487d11a361e2c69282d11a1e18f48ba8d2726de01b406491611a261acc13d8d1f09b643140778d1905f6113c6888c1f1b0545863e88d1b22ea349c3c58d2526de1f3c685806d019201e417a91611a3e03bc68e940d0986115427384051a4610ec2f99107105a13f4045932a85a345d4693878b1a4a4dbc03680c905fe56f48e480ef09b6347c16886b32ef947263c58d252313044408997548fa31e2c69291751a4e50cc68987d102265d825efc05322991f468ba8d272866344c272878b1a4a4dbc3e78d0b00da032407782d905fe0bec1808d0f1a22345c13d8235231218dc12d87a90fa22f7cba45189a2ea349ca198d130f16349481c97608103413c04096e6a30f344c686918185de5dd28bdc2e1221123be19282a51e752026bb78d1c8f1745d4693878b1a3621a401180868f1745d469380771a265994b2e8d1f281a1f3c68588091a0e078c03384c302e23484b2f93f9222e3464686844b11de4424883878b1c62460468748ef812623bc68882731a1e192c9ad517580ee344cb2e972a90132024bb2516189c20bd4ba24809ae52012c06488091a3634540448167010e036c2b083570046419a404d7350802112c2618d150f9e342c02580c902ce436c1a38d17087220243f3928a9c63130c22591fa8f17130c04493f9010e036468c8021089610041358637087510de68d8d0f05ba01aca0684bf0d56349c27084e71a3a348c04a84050f16439c02580c903ce07c46858d070f9e3074721880b101a43743ac8e31086d44760f38d0aa197349c2708d1d09ce348c3c58405012a01aca0684bf047e344416d90e70c4f189c1b4c1f103e60da27cecf9d09ca349c83f86a71a4941febbc92b89f3b3e7406493d2a0df15442b19322a07703248ca8f9d98d23c4e08a8e6f9a1639a668a835f2c05396e02080f102f601fc685827f022a344a722c2dd009603243ab87a90ace4c8c718c34702cd384620586b31a4a1aac4348d26985b116c233934897cb40fc68c480789aa1a0a3bdcd1103ca5cfa3b5c1670a9e156cae4436d8ef6044c60e836d1a26349468a876b1a16012c06488070c8e2f94690816f2ea249bc6834be59a4a1dec0898c1d06da30b468948078ef6136c8e4477b89b63494064877b06da344c16e8d25100e34543b58d0b2d22136c7088d210e16142c33f86050c6e19246918d1b17ca079c82d4e119a4a0db46898089183a30b63b5889f82f6342a448d36f01dd201e26d80c90ef2343c13c918718391dae26d80c90f9e045c60e876b04f21dee687877985fe192c9e9476b8f5a348408b969109b61dac3bd8d110ea61eec9028d0f05fe1de23d6c11709b645823bdc7cf183a136c3bd807f00860104b3c477b88ce116c68c8d1b0c9240f23b5c7cf183a045c26d80c901360becb17876b1e264c8a3bcc0c900e2192c73493531a2208cc686464d881621a21b6c4db02320bd41b587ad1a290dae28385c70a150a9e60e96911a260bd417882ef1a4e343c688863b04fa360c3d7880d054e346c22e8e5a854f3074b488d1305e2343c13e82f51a4e18ec1778d111b061eac3f382f31a2e031c09bc04b0192059c2b1834722ea348a063c0fb1a165a44689940d1a3e032468a83eb22224c8a041c0c901e2503468f936f2d22344c88e8d27112a03bc68d84d50106101468e40859006390a041c45d1f3901e608c911c8097012c683836d1a3639bc6848079099e13242618d231a3a347c2d7903b1a165974ba940798096341c013802d0192020c69180c7010a349c27380ef2f1201e41538d0a80f30db468d80791a1e5c7c0168027010a349c0418d231e92344c32687cf183a30b431b804b1a0e04dc03380c706d65e1490b81ef244e345a326c0851a4e01e468780831a46009c01682a71a161f3c7a48c1d04f2344a153c04b1a0e007c0b7906e810b012c683801f054e344c3268d0b02de021460e464d818e020c69182a71a26012c68380791a1e0dac09b836d1a3619048bd42a786da346c03c8d0f0c82020c69180c706d6012c6838137004e00b4b8b905b03c6342c3e791b1183a041468f40c780f2343c1b68d1b0096341c09b864d018e1dec69386412eb6345c17982f91a263444b8b86ab1b06347c3d7880d268e5bec68e90371a31031e07680791a1e020c691836d1a36012c683811d018e5034b488d1f1a26224417a82ef02c2349c68887790c820a9a3bdc0791a1e012c6838137023a0c0417d8d171a2207bc1a488068c9b01e468780831a4639bc684804b1a0e04dc08e85af1a3a0254326877b1a4e0c0468b81ef23111dee7378d090106348c2d78d1d0b2a01e4687836d1a3619049a7464d81da020c691804b1a0e0474063940d2d22347c689889102c21dcc40b864c80f301e47378d09026a04cc9d4464d9cde34241b68d1b0b2a16bc7228d1c80f319341788d132d22012c68382fd1a2e07bc17b8d11012601e2326ce6f1a1204d401a801f004e00b40198269274e09aa1b5c027005a0324078940d01de136468f40838066020c687889f05fa5dcc0418d0f113e0bf40258d0703e20db468d8e6f1a1204d40998137023a00cc708877b101a193487980110882) (q (ReplayFast.packedGroup 6 0x50341688c1d00ca06dc049876d0f8608d414a41b7810634546899235036d0b9e0418d11046a0b8c1688c1d1a2a0b1c68f940d1a26021403280ed097e138c2728d231a4e0b9cbc181f11a0d0b9e049876d0f8623ba041c2d1183a020c13a918681070b1c68f940d1a2602140398083019234541b5919b05ce12fc27184dd09ca34346918d1d1a4e08c404a940105d6437426690fc86d734541638d1f281a344c0428073010601e469282d1183a01940648d1101260b8c6c187a921ba0dac23f80ef097e138c3b68d23099b5e0c9f08d0688ff0274343890686d73444049940d05a2307403282f505e6349c68b81b7232d0b9e8c08d12858f344c0648079010a135c039919b06da1a12042c2e7010a0b1c1b5847e88770dac9e5850a858f1d6404282e71a360b4460e84cd1a3a097c68c84511a3601e41738085099a347412f8d1908020db469384d101060b4460e8065087619548838e91058e0ca468b8d0b05de03ec3bd42c7810a0b4460e80c904ea0c8c1638d0c899b346c03c808506da349c26882e701060b4460e8405099a03ec685864f087620143de832906460bbc1528d11046a3cea32ac4d122da250411a8d0d0a123442327c2d1183a116c28586191a41133604a8079010a0db469382eb1a3613441688c1d00ca3a4419483231a2a0bbc15281b71a221db411a91ee810b0b9c68d80830192347c2668d1d0c9e344404d919b232a343c32a806f1a0e0b4460e80851cce0ba43b4408583c607bc042464f9a36020c1688c1d1a3e133468e917f1016437432f868b1a1e0b8c4a5864f1cce1de61a397091a0d1a2e14784cd05ce01e469280c90ef21a2a32fc4cd1a3a346c68f865f0eb344dc687465f851e020c1688c1d22fe20143de823505c6399c8d68d151a4e06dc79d82f322b5133668d8d1f09860b4460e8457281a0b9c0418065099a195468883291a2a0bcc68b81b72e0e5cfa32ac0c92862466a266c2e7019202748ca8d0f1a36020c2668d2705ea03bc0378d072ece193e26182d1183a5034032828f1a2a0f6468b81b706925cfc3d4894a899b130c1688c1d281a019402580c905d6197c13a8d0d1a2a0fac1ec8d0b1a2e07948c08d112e7e1ea445183472ea10b9e68d80ed099a0ca48c684bf010601e41688c1d0caa343cb928d0b01f61d6468f82e71a4e139c270864f1a46347488380951d2a1da6b968d1685cf0b4460e82eb0cbe09d46868d15057e0f6468881b705ce399c404475985a23074b928d0b01f612fc07680e701c20194064836d236613548cf8d271a4634740f3809521fd197e1688c1d281a5c42327c2d1183a0db4270864f1a3d19568c6872100f23494a8d864b1a4e19544038d1e8cab03b41688c1d1e5a348c1738d112ca65c9c73744cd81da0ca423fc3ed1a29031e22b9720810b1e2c68b40838106343c31b8085235a349c3208d1b125a031c68f8e4d207e135c1b584ba87735d4468540c7810a46b469380831a1e190468d8637125a34741688c1d018e346481e80ed0651031e27484cd0086118c71993f6810b020c6878637010a49141928d2705de190468d892d0d11021603c80831a1e0c740638d1f054a18dc1688c1d010a346c32084571a4e0a9c68682bf208e0b2e2708688854f09d4118804124765c82042c637019224b4042813709ca349a09bc6930d050216039808501dd031e31b80c906da349c3208d1b09ae2254042c0310891020e31b82f126b24d6c0418d1f24aa5cbc19240838c6e4d6c68880c90106349c17893d3018e346c1688c1d05ce26dc691408385e249146fe832880f30b4460e936f00f218dc32a80831a1e40ec9ac87691a1a01040638d1b0c721174693807f09c21d4c0428d1c818f0bc41688c1d1f3a0ee2041c07926de032431d863d1a4e346c17a91f280f30b4460e807900e2343c13e89031a2a01e404180e522a5020e1688c1d00e2343c13e80731a3601bc06386650096032468b963b05d24c8c12e84c32ea2345468f8d0b07d6444203cc2d1183a01e413e82831a1e343468a82f121a239a48258d0a80f301e4693936f0cca0b4460e80c908fe1d64687865f05d6020c8cd80ef1a220a9c17980931b06345c3d587a90fce214409b8d07264607bc1a49781059521461688c1d08e234842a897811d2a348a3acc47f00f24dbc33280c9232a111c365447fa6de0b4460e80c908fe343c81d82f126b234343b487591a3622547ce8d1e8ed30b4460e804b01f6031c3b48d0a8fa34304135475985a2307422e8041097e46aa23fc0791a4e4dbc1688c1d01920bac041919b01de34441538d8321d21d4c23f8d1b09a2097223fc2d1183a5d7c1688c1d10a201fa041c2eb26de0b4460e80c901da12fc041825d1a362254bb1425d88ba1ce2041c2d1183a012c06480c70106202c86e922502cd01e69b782d1183a032403c82f51a3e03bca0684bf09ca13842738d1b1a3a348c8bf80951016441c86e847f0caa425c0208d0d26b20974687465585a2307413e82831a1e4d64686447f81924dbc03c8d1f05a230742708d1d09ca346c8bf880d0eb2202c86e9107012a139c69184bf08de503417a825d1a1e195423f976d1a0e34548258bdc88ff0b4460e804b000a010c0208d191a1a434411c92ad068e0d9c23f425d85a2307402580c91d2a097468b83472ea20f1c3c5c3df1a150b4616886372392) (ReplayFast.packedGroup 6 0x342c98d971f018e159c00490df0f5d01e600280f105a23074032905b052a347c22b80788107012c064971d02cd01e690b8003018d00ee2678803000a03c41688c1d00ca10fc220845700224c6c88e8814800b001468d825f0076138cb868d228077001468d82d1183a097468b803b0ab25e1a01dc0c9000a346c039825d1a2e4b0c688803b04be341c0f48d0901325d5c077403b84ba345c12f80cd1a3e01e401d8d0703e21964691403b819a347c01d80051a36020c68780792d220b4460e85590ac63484691846d0be224b47228d1d105a13f4708932a84bb097c002825d1a35097e12f8d110136033468f80051a3601cc03c80c9058e03bc17d9702858f01e40028d1b019a347c272970284bf033468f803b000a346c03c80831a1e0b741688c1d04f25a44032809311d2442431b8757036e346420593f52e0506de02184632e41033601d80051a3601cc03c80831a1e0b741688c1d04f25a4403280c909ae03341b6936f01de0bec6888093036e442447487570c6e4a245f241b7819a001468d807309ae03249b780ef0602097a066c0051a36135c03982d1183a01e40418d0f04f203240db825f2586344406688190f52057c86a40cd800a346c26b82c70c6e11241ff80cd1a3a00ec8d2847c858f001468d84d7019201cc0db825f258634440418d0f046a01e416e82d1183a09e4bc88d82836f033468e8095000a346c26b803b00e601e40418d0f05ba0b4460e82792d22032416388e9036e3082163c0790106343c16e9691019a347404a82d1183a019401d876f103a001468d84d704f21d9431b8449185a0ffc69085591a0e05bc1788d0a836f00ec03c80831a1e0b741688c1d04f25a4402580c921ea0d1c0db425f9a2e09760f781f32e1d03360028d1b125a18dc04180051a3601e469380cd1a2e00ec68782dd05a2307413c96912eb6341c2ac85631a42348c0f9825d1a4a11c4b70425d819a345c0028d1b007601e4b4880831a1e0b74bad8d070ac2104426b9067020b012c064816706ae3452066c0051a36135c01d807305a2307403c80831a1e09e4b4880c925863444496863704be360cbac8d1921d2010c3a989d708ce34842ac85511a0e07c4691403b85a2307401d93230076341c25f82d1183a033469184c524ea347a066c0050aa2346a01dc0051a3601cc1688c1d00f2020c6878279009603240b383470ac215642b18d211a46131426984cb1a3e349c68e836d26de104487c847105f6344486a90e90ea6275c944803b1a32570c7fd903e800b04140668004820b012c064825d068e5d3c002825d058e345c1688c1d00f2020c687827905ba041468f82952d221ce406481f103c6348c6858d152e86520a0afc347009603240af974e84bb041468f82d1183a01e4b4880831a1e0b7413c829504ba0db4693873908a234648818d1d05cf135412f42958c820b9a002c00500de0bdc26484cf1a3a0a5469142f7820a347c03c80831a1e0b741688c1d04f25a4482d908f05cf18f41b68d26852b041468f84d905a2307406490f905ce1144ba1829485cf041468f80790106343c16e82d1183a09e4b488d331a4e0db417d863d1a22360c3d790e9101a1d4c21e800913ad00160828d1f00f2020c68782dd05a2307413c96911a0e3454173863705ee349c1b6936f08ba09742678d232e6e18340028d17245e0f6ca4b400584f20d24b4187ab21d241a43a993db000a275a17bc0790106343c16e969105ed0b9e03c80831a1e0b74b4882e71a4e0bde268908e85cf341c0828d1f00f2020c68782dd05a2307413c836d09b618f424090cd2172347469197370c1a1a046888d8321d21d4c94482959a3212942824105886601e40418d0f05ba0b4460e82792d220324082843708ae130c69387390c6e0a54688809b05f603bc0378d0705ce22b417b42e783de0dac68b42958106343c1688c1d00f209e416e84c32d22115c39c8637020a349c2198437046a0b9c68b830106be0dac6839251013234240f68d230aaa39143df829486d707c49138d2286d316940cd435f8106343c04984c305a2307422b807905ba09e4b4882f780ca485a173c0831a1e08d404984c305a2307422b807905ba09e4b488065242e130c1688c1d08ae01e40418d0f05ba09e416382590f5e43a43a989d70012437a163c1ef0ef1020e04182f705fe1a12041c07100f25a441688c1d00ca03240418d1f21f2347404a82e71a360b1c2648405050a09fc1b68d0d1a2a349c9a990ef18da0d7c17086371a2e341c0f7874285cf020c68f80710192135c44842c78106347c03880c9058e348c26c8890858f020c68f807905a2307402580c9058e117422d836d1a42349c173840509920b84b48809505a23074032876f103a012c06482f11a1639a4ba842f18c32140c248847c858f132404a80831a3e01c403c969105a23074163836d1a4e0b84313873f22f218dc02093531a190b9e1b481f12e9d0b1e03c82d1183a03249b780ef09b6349c31c82e12e1a4332041c079060a020cb918d24810701e404180858c965c0a041c0831a3601e418280c92e6609ac86593d2810741fc32880c909ca4f4a03cc2d1183a344c03c8d25010a0b1c68f80831a1e0bc43288f9c81070b1c68f8d13010a01cc06482e70106131c2608d271a3a0bd404e80ee836f0d24ba740838106344417182c71a3e)))) (q (q (ReplayFast.packedGroup 6 0x39841568e76912303649214875827e3c5a428c1090185203639993d090170afc5ef480989964c5a403c0c709863882401c1d900ae075a3f3c05d00b2076a3e6c12b263d1eae26b856a8f170e8c14d96bf0cda4efa3bdc12703351de609381f503351dde084877180ae02fa3b7c5d5134d1dae34482d509c24fb22f1c4f1234d063e2f1818e8ed332f47c584631f091d963b28769190e09d4767476984fe09cc64247659d92320c13c8ec68eb3012407a81a125c606223a1c29b07460b5239fccb50be632c239cd45513a20ef4096935b06f11a2e33a9385062e4512343c51f088a15ba32dc4450cb5195636d8b8d0b12195232fc5e70ad5196618895da8cab1b6c55486750dbe2cec37d88830faa52ec5de81451395193eabb86b68c4f3c541cb45a582824b7a2b3c0350046053a282c145027e28ba266caff09e62ba223fce891c1e05ac669443d87420fda21bd629086e36840bc8c64886f05cc0b68c44877356f4342436d8e660ea496e436baa3a118c67843618dd642cc9368372810701c4041435f8eb61d4c44784f12d010d766e88e5085ef0cbcb1642f18a2a5742168c691288d0b2e34880a128a50b1e8e9833e852b1a4c3424269a0c6538212fc29b0d1109761ae83dd078d0966244868883c702f4086908c836f043405e415f874a499a082c7150d2a21d2067c4c503e62052066c15323090326093931c810b04048bd407987520fe2025c71d2be100ee0819252801f016c7ba400d85961a7a004c097074a02dcb05400789061a0a002c4ab26ad000e0048d0705a230745ee8003000a045468982df1a2e0b6c68882e11a4e0b7468780cf05a23074003974d0ea5001e00281151a26001c68d800305be345c16e8d0f2e625d2a003c00305be345c16d8d1105c2349c16e8d0f2e324072001c0030012341c00282d1183a09740038d1b05a23074262906f1a45001e0048d07000a0b442618e5e8007001c68780030012341c1688c1d02de3454685835923ed001e0038d0d04620034007875321d20964001800501e20b4460e806502be01e440a400f800e343411882d1183a010400680030012341c00280f101b601fc0b78d151a164c6c08a81b7018e344c68c8d1b001e40f431b940923fa3d12003c00d0012341c00280d505a23074025816f1a164c6c01d8753036e346400387af21ba20340428093012a3444b508d1c810b0b4460e80050012341c0b78d0b26364c8c07893e11a46154468d8457242a031a003c00d000a002468382d1183a05bc685931b00761d4c0db8d1900c2001c08a8d13000634541ed932304b20d1c8b1973a800f0b4460e81b71a32001406a80d3009608bc0038039018e102c68d403b80060b4460e80091a0e003400280f100ca43a403c881502be07a486a803a80f3024c048803b9a220e4c684400f800a002468381e31a164c6c0f88d2305a2307423696fc801b0024683800505a2307413c825e80070024683800505a2307412f800305a23074006827f04f201e468682391a1d003600280f105a2307403280091a0e345c0f7800d22121ea43ba800f1a1e0d24042801327b5003e00182d1183a003c0208d0d0472001406c8268801f000c0048d071a2e07bc1688c1d00ca0014078800d102a1d4c01d8d1901b2012c06497511a164c6c63680cd1a1900360018d170012341c00280d901aa012c0498095001e344468e800d1a1a08eca5e8d1900f200ec3a990e9010a31b468740858692096203cc00501b20b4460e827904d2343a01dc00505a2307402580c9036e4c6c1dc400d800600246838d1705a2307413f800d1a1e0d24473400daeee000e0048d071a2e00141688c1d0076343c08280851a32097402580931a2208fc04a8d1d000a0354a5e8d0d001a000c1a380091a0e0b4427480791a26046c06687530ee24f6a066c2d1183a09fc00280f101b601fcb9880cc810b0024683800505a23074042825f9a2604545ee4085820a024c68880091a0e00141688c1d04ba0214401973b047e001406c935b25720a52042c2d1183a1d4c9448d25010a4d6a082c0091a0e07bc00280f101b20b4460e8065102a44243a9910704be01e40828d131a3206dc944827f1a4a34349f99353052b346c31b8e3084bf002468397890009097698d8bdc820b002468381ef05a23074032800501e220543a980db01aa034c02584e900f2344c08d8d1506aa0d840418d0d008209fcb989179019b346c2378776810708e49564079800a0b447898c1c807700241298e2c8013001400481151a160b4460e8d15007605ec690403b809603243b540098012346c2ac8d2105a2307403c846d0076347a03cc0091a36158c69185591a420b4460e8d130106343c00280f11c8a20b401d8d1f098a17c427e8e110d664cac35587cd1a4900ee0048d1b0ab234841688c1d000a045c44f40099a26020c68782dd05a2307413c80090ea6200c874803b00f20a5412d8017087901e60048753100600ec68980831a1e0b741688c1d000a09e4874804b1a3e046c2618439002e09641a381d4807700243a98d130106343c16e82d1183a115c22d8d1f1a420a542aa803b1a45002602580c902ce0b4460e8d130106343c13c800501e20354069804b068e1bc40048d230abe1554690845b1cb601fc6868043020a41849568d1880130b741688c1d04f20014267807903ce) (q (ReplayFast.packedGroup 6 0x433a944d0a10a6e394293ad0c9084e18ca6d8c2390c5d351624a888e9a6f36c46a281a5033e34da937c7330c4549b626e8f1ea4cf0e8c16b4ffba612051c7fd52558b5e49526a0c08f012a3502931c5ab09be57aa92ac3350c4d494e1d18396a273130424a84fd2272029a6b6c093011e02546b652518a36151a922d6072891490e36b923b8a4a148c01c4fd19fa21aac7c6523594b60c4c53d5231a4aa03b48d9522f8b7a1cbc28e86e90bbe425c2b652258c5207ec30f5217a11e30b2493c9272dc618ca909c4b32525481612f84e1256547f6a319010a3f714f40a951f985321a128fbc3a305360b4a8f9c1471e05189e313839e81035d1c3288037010203641354cf3813633ca8f2c09123c947be06b80eb0a1547761d08396a02b403c80a92ca920b540c48251d3ab8658728e6c16703ee3bc28e4c09305b644228d9c1190a1546b64818aee9ad7024c0478d6aa33b13248ce8e42a25b44b41464ec5a5de3b1274ece9d1f3546ae25c85490969469627093eaa33f0a641225195a8ee2a9a8c6c20f28e546261478294a30f10a433f862ca3034de49bf517f881657528bdc58d05e145de85392e4a2eb1614a61516d8832470a8b1c05f20b5458636f88b8a2b715f437d515389e61af289bc40b2bc944d63619444a23b4314b2c51138d864e12881d5c3279d43fe36e866f0ded43f61099472a1eb3cc47c682731ea943be33f862ea0df03e483750eb848e18ca874c4e1091d437e0b883ce8357083c0d550dd8bce5bc26d1cc4702e6368a86ac171186d43361e79135224d432e0a2813f146d430633e95b0a17b0a3c34250b98cfa1a7a857c1531d2a053a84cce9520b5425e31181f720d1423e34e86829beb051c6fa507f81be570c37890eb2de541be24a84c1222941a6b3e82250c45416ea7d814ea0830a3c23c8688a077060c03e8aa6a04719cc74f47a7828e53243d34a35827e28d22d2c13f0b4a1b3484f42859ba630ec1428dc29c3b051470e4d139a264b2a80ec2e905ca3cfa801c3ab1fc6598250fca0b042a287a7fdd37906853fc6b4388269fc313dc2788ba49f3b1a3ca9f473986721ce27a2c4cf087d388e1d18e229e770ea4a7a40af875202ba733c5c91ccd3cb613c934289931324a404f1789265da21f0c46f07c134663998d189e2b130cbbf465b8dda196a789c1f722213b3e2e5959c9d9300f4b404ec78dda58fa00ec03100393a862df92cc8eef07143bb477983661de274ac5152d093a4608696a29d1f1c5485b4533889614ca3d1c4df0f4539de1d2960a9cdf0ce4aec4d4f8d1e353a734c6912aa1399e38f9604804b05b4af6401d803a0092730c3371ff5176e2e185da99d71a0c34484e519d5397e1d095069cb704249494e5180ba42ba413c14f02a6017c4134e4d855259b2722c05d0072053c98a84272a1533c6037809b0476049402e803904060e3cb0390e087c30104141972086d3080409381bf06d10f561ea83e099cb0bac6784c238da2308a1b5c36b2a3a116c229844d19cd0dae1b58ce508ce117c6774ce59fbe11b4672436b86d63f82719d47f1f7938b617e826e9973084c65c4e118e121c1c8014dfd862e536a6e8c69526bd371e2ea94509b731b9c88986611b4318bc17f8c6c9b071f2415e4d2b9e221c2c7784d278426512a692d35b072d348e346950c9a43099412245e38d1a178a68fd3270ded34762e490989a2b1b6c9c28d151119346e3478f949a331724b564d178dce19f43864d158fee56a2689c6a5079934463478744983f307c24f4d0f84aa3d6a1b5c36b1fe1343633e88e49a171a3ca8c47a7828e06aa3d0cef91d1e05bc66d473b89b6142a09ec273046201a4023808f0f4e1e843ae873b2382182c199868d027a427a684c6ed0add341e8be816699e313443209176996b028481182bc985b1a2434182fb85f61a7a610d39b0d69027e04f8d2b1a59307e30f90410c45307608a822a941f15bc09295b2820b293c082862e93970a8c1224105983a1f6c41d81050c66283c4e58ac4941f106409c873107424f4429f8a0f15ae27cc298910512062b6a60ec10529722ada5f2c05f0a7a420c0aa410595c204145628be52166163409c871515ae42cc2ba921097cb1bac3468ad51a762f92082c1050dd62f96b6f8632820b2b843178a4f17ca199433e8add062e04125f2c68d1a762b525efc37306ea0bf43e84a0f941e2b6c2e28ad70b7a2b6438b85c715aa2f7c55b868d2ae12f7e5078adb0b1e42ca507ca0f15ae2f7c55b858d21652f7e5078ad70b7e2b6438b85cb15aa1a345eec13f2a61283e2bd8bdd141e084441a88592db12f7656a85c115b2283c41a8859217a17545704a0f828208442bd93810a562b6436285c115aa275e3468dc693972b8455b83af0cfa513456e49b78dbe44c24d3c4f3132d240e2bd890292831b941a649078a3a4bd23a8c7150ea1240e2c28ad691df1af43a587d8883b012420e8801014923a62c38ea0915b22b447488ef032a20344d043e187c21c8a477c8ad11d236e41d28195032207744d086f111de006c03780732d960552477c301040e22b44748195134236e427383a503ba0e4c0c8833501324f3c34488ef09fe4a0c25e48efa67a123a474c3a503b122b62e185c91341228e09f8145141d227e08a932e83c709643198e5d00b20b140f148958c96590204fc09f1a56) (ReplayFast.packedGroup 6 0x533a073c7150e2e2e342de926481cb1c545cc80e501ce161c5c940e781ce1c5438b85df1719039e07287150e2e2e3407394130a2e235475083910726122c9d492090d09039e07285750e2a1c5c5c685bd01ce508c5c38c6f104e4aea073c71501ca16045cc40e58e2a2e641d68717171a1c640728b9301ce174c1068b870b7e0ca4512834b16a20ef41eb93d107aa2c7c1ee93b717fe091c7d181a50c6634ec30b93b117d50d2e38c90a50fee4aba194c7150e2e2e345c985d3041a2e1c28b86bf032a4a54a9c8b7e841b1c5438b8b8d0d7e365409c8147144a20cc7b340e78e2a2e6438b8b8d0e32039c38a80e517321c5c5c68d950272051c51285db1ece0f8c39a41cf89ce0e4c42940e58e2a2e6438c81cf292a2e1c07287150e2e2e3438c8fa30272182495d41cf8e2a2e6438b8b8d0e325254073cb8718de0396b128a2481c717042448259072616da06ac01924761f0401c4073874a4c12038c313149d01be6d7955b1f3901b62fe95492019018e85885fc80571c5c8144029822a3ce2013c2652b55006e9258673264a4b3200cc0630032006c813897c8037006c03180291a8618dc015401b8036038c03180271b120554014858f00de01b41a5946519ea073a015c01901c6018c1bd941c8053018c38185d312f600a407180e701ca01c403790270056503c0398019263a57044be8cff07be0dbc4c4869f12724c8c687407380c61c0c2e99632805718bc014c06300e600a46c483288053018c813801912fa006c01480e300c601cc128965b01aa1cc464385c7017e171476988cb0006039c01585bd091e00641bd8437048e01c44768939118a25c44b7832f04aa3fec24b8dec80e7083421b824700c601cc0378d431b121ba438185d30ae6143c00c897112720514a53873fa6f24cca106c0631a86018c1068702886f018c2ba943b00c6009c00d802904a2596c0a78063204e0064071857521665074a32420d8ba6403a031d5c1130608344bd80631dae16046cf80e3004e006c1c18155286e506c11188c4841b018c6cf806f00da009c00d85ef0b260e0c0aa843680c700646cf89391b9625ec81988830faa018ca70891680c700646cf89391b9625ec2c386df1166039c06a850b00c625bc2148e191c9d018e33a90331116217c444874b0b0e0064039806d00c6328c691868d09e65b642e984d3185e083439f808504f209548838f4519dd393e17b88c49b97171407187331b3e0e0c643931d24be4c9a6cfc6f101c601c40378335077a0de267fc06d19fe01c4037806d1b3e09d49c64d9f9d963ccc2f98f2e99ff322466b85f319a5184612a866b0c21321e00d8029190e094239fc07100da33fc0b7873e99ff01c40378e750be639c2643d07301c531762e483a9254125d66f18c4304ea375a1a5c07128ca37c2194c0e306f60064039806f12f61c0c1a585d30ae63b5c49c851d2ace25d2071cfa9065244f40714c338b7e4c2a4aad57f1c01215662f827318b914360bc81731b3d0c863b2967102f605c467f827318bd038eae0801901c60354037806d064208aca21850d192a36ac76a8dcb04ea3b32286c97b0a1a2152190d4310642038c06a8955044a17241d58c3292ab57040368e4f12aa01bc18b9671190d393e19095c11f52009c7278e6b02d63a2c7318e0122be596c1c34e8bab820064a374e6b80e201bc7458e809c9f0c84ae08955062e05cc0bd8fa900de393c9a18386864357044aa80e501aa01bc0368321122e0c3cb388e97190e393c0b98ee49cc757040388e6302e63cac13a8f469cc701c40378e6304ea39aa74bc0e301aa08941d28fa9220a0e1a194c02900360ca4ae0807100da0354072832104a20a026e5cfa9004e4c546c48386865301c403695c101ca03541948fa912aa01bc18b838726863a5c7d78dcaa687038c06a822b2cb608924a3c3a5128d4d062ca848ea2c30cbc8b0532b875602ec16b46098c123d9a807c07300e201bc61192fe9f53403ca0d8027003605544aa900f1f52260c00c93270696510c42a9340a64f01bc036858b06b9403e99384191f52260c00c895501c60354105822b26864cac49c900f0aea31fa9a1c20b00323b5c2c09341a682403c49c534180e201bc1b783ad003201cc03883cf27aa1fc433288852c261be436e897ca01f403c44687f7276e0f44123830526394cae037807326854c9e993932b00de038c06a807304564d049a1c6f12d954d06071932726560354115806f00e2308c039806d1da610dc30492fea657506c037806d004e0d74995932f8a7a4a0a995c06f00da5ba2993c06f00da4c9c1ae801912722554037806d041610dc09c938f0faa1fbc1e783af13114c9e9938fa91306006449c86df0aea1be4441883501c6035411582250c124cac76b8ce31b5a25d2995d32701c603542c5822aa64f3ea44c1801912721b7c2ba86f911061f54a5c941a9f5301c40378fa9184652b2991c07300e21a4c34a935d12f93ea6a1a80e501c60f1c4aa80e701aa409c194869f26820ebc00c8fa8a63f1b9c388531d80e201b4aef4faf9b123b4a7d4c07300e201b47c18faf1f52332c7a58317061a0c64699531b84fe32ca98bc6d524764bbe151839ca5c7017caa252df872a1b5a365c6d30daa1984ab486caa5bb10a43164485a7fe0d0436386cd09094b3634693a2a53b36c4136528ba9a6))) (q (ReplayFast.packedGroup 6 0x109c745436786ce3a849b785150b163a5447e849f084e245a7fdc00d0d093ece0a2858126a13a8675088fc9f5f4c5494186309d43199475092f123d13a863798ea1070e0d9c7d4c5c710193a86332862d273a3a8420791e89d434dbc03085db0cca245c750826517d93a867358c22825704ac941436786ce23f633988fc86eb507c52e436786ea1994317824f26de0d9c28a9619122d0d9e1ba86650c5e093c31696110de64dbc7ba836686eb4dbc9ce90c906ea14547b38061122d0dd69ce86ef0cca0dd433082652ac50dd69ce86f325321bbc9b786650c5a573caf993bd0952020c9e68ea10ac20dd41bc83d387a648627d1c4272db60cdc745c42f1d153dd62128e189ecf19943164f499dfa053a7a2c5150b16437250cc14714310ee69ad83b89e7313843424d258e3e349277ec6f12c413b5e1078a14943327cc3488a1885a750bc1694ed5885e2f9a769c5d517113b2e88b93f90c693b1eaf9862e9d431bbc9b78665279a53ec0418e6b2b590d9e377843125e2164c763865b088a0d9c2b44e638272398c4a34e978b7a1c8a749c01f01813a2e1ee89169cef0f0c1e280ee9ceb3a240b78cd286cf195c684816506ce57f488d4e718db617548434e6b8ac2584a731d2b51ecd32d63488cb49cbf0ef421e4e5182b605fa727c68d2c55392e13296129c8b1aa41e64e2385be033a450c715114138662ed8bec9b973f447e44d9f89e62dea6c4c4f327751abe2d596da8d431abc35094e49aef52e488f4d0f8b1631fa60fc5c50a2a447c2c58c1e99ff171c3144cf58e66088c03c4cf38d361a740774ceb8d364fbc26e868299473a4c670816f1df9327691c83788827104c833483f907e167a643c0db01d60892637c18d116530be6178495092635da617cfb3093235e260cc305265506661d58198982b369ca7e4c11855a293a607c1ff2a11030e08580c28033006498b4c0780324a225ffc01924a12fce00c8cf297e300649214bef803248ea5f6c01924892fa600c928a97cf00648814b79803239424d6c0191cbd262600c91d2930f006483f4905803224124c1c01919d525f600c8e448f9b00643e64009803200224bdc01921f1003e00c800e92e30064956496f803252f249cc0192d81245e00c93a691db006464e48cb8032433a462c0192a1d22ce00c9636913b006487b483380324ce240dc0191e911f0600c8e768e0700647ba465380322de2304c0192465177600c945c89ff006427f45db8032570a2d5c0192a05169e00c94d48a8300648cd451b80324cd228bc0192585134600c8e4a886f006494d421b8032086a20bc019236103be00c80ee8073006401c43dd8032146a1eac20f07a10e2e00c80eb2c2e4f121b7c06d1d3d0a5e9b186c1254d08361d485cf1139073e1d68eb2833302ec16a40e5825e436a071c3a707f901b638a8717171a038c03685170b7e039c0e780e50852078a072c0190e2a1c5c5c680e300da145c2df80e7039e28944c5898d130e2dfc0728e2315c203140508bed0332122c24685af2a06397c5f386d7073e2d440f5906d05460a84340831317de00e45f98be9023a13441768327031603c440d41998032145c2df80e7039e1a2434185b905460a842d684e7033200e434f8653084e105a0e7c019074a06549bb848d2a0d039638a8b7f00da1c5c5c685170b7e039c071898d284616cc63780d5091a289419d82a301ca477457080c516a20284189832317d1039e21793d90a8d039600c8fe3052d01b600c80e30e2a1c5c5c6898d00da122434480e70546078c2168425247600e40cc929480db1c540728b9301c62dfc28184f300da073c1068e23144a2b840508bf1018a4ec4194c0590c65083638a8717171a0e94073959f0b564ef4369867d0419073e2e9871517261afc5cc9413210d01b607180e50a061c545c98b7f09e6303c5c38c1903e601b438a8b9316fe13cc5c38717171a1b1435f8b992826305c6d68a25039e4ef4332814726d5073e60c87170e2a1a2460a96c5072a132c97085dd18265b5442740e7874a26b4a6c40e58e2a1c5c5c685df00321c5438b8b8d131a039424492f51a521a2436886d503c60a8c216924281cb1c5438b8b8d0b7a20345a89423170e2dfc072872f0bb64b14512892715c2051c18980a117ee000cafc914881cb1c5438b8b8d0a3a1c545cc8717171a2e1c36386bf25da16cc51293bd0cca051c45c40e380321c5438b8b8d131a039407185170b7e163495d854100be109ca81922281c7038c10380e70e2a1c5c5c683290b82122412c81cf290d0d2e273885286531c545c380e717262dfc28184f3065215ec60b43298e2a039c5c98b7f09e6140c5c380e30ba6039438b8b8d0d8a15d46518859106a14a420c862d23861bfc913820d0b561a0a071c71501ca1c5c5c680e30a2e16fc46a819707160e4c342889d295a46d2071c0e70e2a1c5c5c680e30a062e4c0728b8700db15ec38a8b8716fe13cc38b8b8d0d8a1c6460b806d0b86289419484190a5220e4411886d094611e4050825f15c10ca600c87210e2a1c5c5c6898d0c5a18cc8e18c110dfe08342d485a7262e305402c849717e1083638a8a8b172e52b48c58b1f04aa301a036c71516fe13cc38b8b8d00da4ef497885b280db1c5438b8b8d0cca1c142ed92c527a228945708b51042601b2073c7150e2e2e3407280e70716) (q (ReplayFast.packedGroup 6 0x50d637994091a6e3e541918a9714ba27bca1a84f12775506e19d941aa87758ac554543793ce338c4f24a198de61bdc44187d5106a28647ca8d371f5b15f455043759f2a0dd250ccfad0afa286497452918de634dc7ca8583155d0a5e14b92909f5b294c3488a8c980b3eb4601c57d00d92fae4f986d9156d0a9e6048c0317d630145f082a7181550d638b8c092aaa2952639c6bf18e550cea0b868f0d1a15f456a51ab8912521c616938109b646aa5c3c529282e3db45c342a7855a0a9a819d03310c150c631786f30cfd5096436941f9a4604de23c8136a83b19242b88682a477174c2d181371fad327664e93e8970f2d8c57a8ba324762e1aa0dc62f2672272aa0ad35b2a814dce9ad8ffa84c74d6c1dc82631ff53a5e2c48581170d28b6516869113fd379e3998e969bb315f4671437594de0dd44db4c479bce311c13a8dd8a46b505491a4cc18136025c06980df26e532be3fe8caf04e63302a0ac3172829506624180ee856f0adcacd9514a81f1a3ca0742c980b20b22a0bc68f0d1a2b8aa0ac31115a139a613693391b61284e18b8c08941b28345098e6913e1503e1888d1ea81b1a3c3468ae8a8131a3c3468a50a8031a3caa753ffaa921aea9fbc42d0c654fd61829414a7e75104a1253ed85325aea9edc0390f9a04942b640c7ad7a015c3a140418082031a9eac6850136578c01c53d1842a4f429e9c4e718594f4610789fa80c7085403153c5ab222d929dfc7150e2e2f529d5cce315c94e9e3a282971f59394e2c18ae69917322c0bd817118cd322e64581731ca54e861cb83c703ff0e5c0ff839ca50f24b48ff86828c0b47c482292868413181430c820909fd12ee9d084ba8887110c6164e8d9f9e3bdc0b88e8ca6d732249b58eeaa74706542e18523091a16e29cac1f92c994b3e07692cea447147c911538181b2036c34f5379a22e42928d7c715235d40163478af49f5b1c5438b8bbc9a73401469c4ccb99963eb29bbc72f0e214dae2288eeca6bb05ec77b5357809e07625a1cb430ded4d2603e8a8e881347fc20453358bca188290cc4870d113d869b7854a9e8f4cd45894e3fabca1124682d3490ad91b2e22286ca8c473d1c7b044d98c52188c08c84d90a0d33b671f92191a0131de29e9634840308042b545e78c5218842f3961a916322c463b46018f3242c2230cced08c211c4232846b19cd1166af0860108b234129a7d2e10cc1152e2a595990071414649693f50d0530f661e8273187d33b62308ced08ce117c67e4ced99da11b47f547aba0a21eac283534981d643829a3c4f709e22a429a1c5890b0a2ab2674c0b10a151186674934308c2118c680534399f211a47ff4d3996fa13cc5c84d3795123e54545425ba802096c16e8fa4916334dc13a8d3890ff21fc4585339aca62254342533589e62c62795cf2b19554c7e0b58e86a6371cc498f516b8b8a4f2a7f7cf5502e639b269acd3522d532b6657844d19593fa6bb8917901e635ea7afc6330e061a227a3cf471962119c7af4f4788da117c65648b19f7e22c466a4f2b9e9e115c7a94ce99fde3fa42378ce89e3b3c74a368ca504f23caa78ecf4726363c72739c05f201d2556739827912a939ce6f8816b1ce547b682291ec9ec33d84659532b81e603ec6a64f619ec2118c7b442ab9e32357c1558f3e9ecb3d9465953279f0e3e142288cbca64b16a436b4f659ec211447b2532381b203a411352919eda2a828d9c4d7236545be8b782269a0b180468250a5a14a4c8a719ce332522523c669487f90fe334c2298cce90ff116c43f532399b23f3422b8fc0a2d745ac7db531d8cfa4eaa948d291089633328c8d1910d7945ae66a84511f7d1e062fe87810305325664c916b192912c691284b0a62f086c401530b9f2a2ccc2be8b1ea60b0924533528f8136025c94752ed848e34ea5ffcd3b08525ae41278bfea587438c65552b5848e4432921c7c1248600e2957d0e3250a0b5a956c21115994a9ea708a7283332714995802903314a8603e8cd4a537162c7e7528b8112438c9e49574a4870644607890489470284251522f89ee2b9a251c4f109450e2e074838a906703b4419522d8b1e48ba726c0f31c99040e081922ca163040c9214f459e8a42c268ec7331a3904ae29b812a80e7170c0394d4181223502767c5191d9d4a260e4853b02a51dae3b5868486c30dec1b052658e2a47aa928c72f2b4d24e604b8938906703844194db98cfa36e2403c457100d0bde36f82f6a48b0404ba0403b83ce00ea699c2eb1a6548b6261922ca487079cb49423785ca08da462d505118948ee278900ca46711147c7401b8d26006a913c6d723ce14dcb18521982d63aaa88dc035088a446a195c16d06a10b26164832aa3a7294c1898a72a36316f4406519b828e2fe46de515f94a636bc5394eb1827230ca741c2110bf9332e74181731995351e0cb8d470b6e1b547914d47832e16e269cd6771a72351c758513d806a446e28f95b2a2072cfc2bc8b32a1f30ea410c95d707f10b4e16982cea1ef051c9bd50dd830a06ba867c6ed18ff14542c58e9518fe109c5f450b18bce307a852d5d319a611747de5087875e2a2a14bd033052d41fe3e987df2109419e9db8a6ea0671b1429450298dbe0cbc0a285812729409e212862ca01f42840a84efd82620dca750c05900ba0772745d607007123f62908efc893f) (ReplayFast.packedGroup 6 0xe9c0c742a78c66420c00d92832a4e50c437782a709460ea4a94872307de077402d84311ebe103c96f44a38c6610649ce84a2854f006ca1886ef0c66030c20c939d0e3a1c8415385c3066a0ef4a2a86d70372143c1fc8305231e4fac34186930df6220c44488350e9614a4a0b86b6854f1bbc2e88335264a5152061c6330186006c217936f084e2f9a0c7c2d71cb6016c1fc835324c1030e1d087330e46379c00d8c5d0de60cd41de9455247218cc317867f21064f34b4d961b0c9603ac78f86828037030c00d863326de0e94336941b0c09006e061866d0036063c3198419273a096c7ca9103167e2ca460286fa831f030c336939d0186006c3798c0104b63e54537401b818619b49ce86df031e1bdc3198419003650247ca82a68c0b173421784270bba00e429e81912a510a5ea048296854f2abc6028a96831f360c9ce818f00361b7c37b888528123e54a1d422186265a520c7c0c3031e15d4733939d00361b7c0618c5d0de61bdc44186330faa4e3c09c818f0aea4aec317933928120c8c1bf888d0fee17243029529116e082c11081b522be022c2be82a7136d22de2ba85df0c41063e6c180c318ba17240c78633085e109c9b783a52836490c29e85dc831f063c3198419003650249ce86df0dea0a5e4428883106a4e9a0c7c0c326de18cc00ccc5d0b920e940ca93a325c600640c78904803734dc36f80c3273a1bcc31786332672106433f8d1f270a220c44287d529c20a5ca0e8a2d003622dc6ab8583180a2b526abd62b15ed006e00d8c0515ca2bac56a866389ee39c200dc6ed15b62b9c00d8662852f34dc379862f0cfe18cc21784270dda0a5a516c62f0de618cc33f842f084e4dbc2e683ab2d2e4abc51687350072355ca0396da9a3f317468f4d379a6e360e33680c29aaf0fc41f78c9e9a6f1bcc0618c010c6610649ce8d831a6e355a6c1c6df271656326abc6df0dea3ad444188351aae30149d58ae29aaf57345774d37874a170c9d181952c6254a2600cc5d1801347e3368c018c5e4ce4319832318013016444874b1106207ca124abf8d8a3a7a12dc68f0d1a2ae2061c6330186096c20c939d141a128ca19930a89471bec44188351ca6128a12dc633141a030c9ce86df0dee220c12d87d5157e5634a1994e11a3d2afe0618633083220d4729863308324e74251425b8c66283412d939d0dbe1bcc31780c30c664ce46029433157e300468fd1311f2a3eb40364c05a73a1b7c37b8883106a030c31984191ca61b7c37b84a3110530061c19440957f0c148c78d1f0d261a0c8d893ea93f71a348a949c382220b5a4cbc6932565030e60280c286df360c3ec40c39d7a0dbc6008305273a030c2c1806d13862c4c7a389969387160c03688b7136d030e75e850325020dbc60080c3273a270c55f8b25140e2c6412484f10142355a4e1c5750dbe1bdc44187d529c24a444e1436f9d7a4e7479489fb157e2ae4281868d25b20dba4fdd39d1d7a34dc79492810a0627eca1b4d37a73a1b7c37a88830faa4e3c09c8c010de634dc8c786330c5e4aec217867f27d6510c3414f29a5021a3c9634eb58dbe42d4a704c01a5023af49ce934327aa50dc60089c39386160c03689b7156d270e55f86df138626dc09c871725762bda600cebd0a064e74188824918023ca475a8583136e3d1a75acc011d6a26dc58c4eb5980213c475a54378a064b1c1b7d43706de13dc60b8e9ea86f2afc56d8ae729ba13c460b53d59d7a22dc940862f0c6610bc99c9343010e3c729a1cebd0a064a049ce85751a6e4b1c4fdc9fb25b315d41b784f70aea1bcc74f8383181527ee2ba8ebd2c4a27ea963c2492a4534de2ba8d36a5231a343478ae6a5034e7475e94090de60e0c940934300da26dc5305281a812140c74f836f268e302a91dc6ed2cc1433e30c8ef6a0a73cc466a827f1f193f5e9fc86329d7b096c2e2880c9d6b26dc59244a3906a207c4308f6d0d8a01b42948af5146e128c5d14e53a82e1a34347930913e934de346868f13ea0bdc55c4a19972613c45d848b78d1a1a3c7298ad484b71bcc319825b14321dac1d188b70e6a4b62606c48904bd1dae1d1829b0ed530165068632945b0a648fc86890d36123a50cc633141a096a509c72105ad2836b5e837580b61d0a12dc6330c5e50c4602825b084a10b4a438647052f4dbc2d5941b17e1096ea18862f2672301419186f306fe18cc20c936f273a096ca939083052e15d41ba8c9f00aa10c45f7870327aa102c34992c72502174c7eb941286eb502450c86bf06e90a5e319862f2862096c84196352a4e4ec499c8c0506461bcc1bf841926de4e7414b8c9f00aa414c5f787031ebe4f5432392df0b765b342dc8eb5247628345168a131d3d0a5e37d8883106a502414b425b8c5e4ce419186f306fe18cca20943126de4e74a04825b219e4a4212dc6f3273a502469b837f04b6140c9a38c0b1d3d096e319825b085e109c75e425b8de650c431793390c6610bc9d8832306fe18dc7988c0d1eaa3e346be8231288604f412d54358dda232a602c62f26721bcc1bf8323273a18cc20c94351a765104a1b8c05289215f4529944514c9512652794479a362a2aa1bc6fb1106221441a93a7286e4c243478a52a88b1a3c4db54438c66109c317936f0b56506c1ee96f6a86b18bc31993390de60dfc191939d083250d4a20d3f9193d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x223a3d7c14102a6371233dc67b101618cc3d7827b041a34ec4f08a810dd205047398dc48f5f19ec319880b088a164462e86ff150239cc3d7480b8cf619f4332880a8fd71fac538480b950e2a2c34a8ef91cb2591430b47eb8646293c1898eda8cf7199433d86ff0e0a430c54086a70f5f05146e246a7a1424c5233dcef70c563bcc2228a8526d21c74a6385a78af62a02222c6a70f5e19ec74a911f0a2a1bb447893c9141e0d7422281250b4d1ebe33d88f10a2a2ed468746a79a8619fc44b8ef68cf73bcc6a18a890b022a0213dca8514fe140c2798ef084c33bdc77c867b19121fac31686830c5e1a1411d806126de0984776827b21a256d4943427b881a3862130c6851df218bc3168ef70866117413d834712124d64768826104fa339213dcef70d4e594c768827d04f61eba353cef70d4e322440587eb8d523b6a353c45d0d521a9c76d8ef121a25be4768932b1a651ebe76d880b191119ee77b8dab0c5909861758ef706ce0d1c31c80170802098477587af0fd619ec6448dab8d4e4314778467b84fa117433d44c18982124c83c4d99a7e24e047f9869e82bb05e4a3581731b3900966d58d991cf600940ae4e7b9b32435461d4d2f862e0c445644ca3994639f473f8d2f0a6a39ea651c1711dbd322e6458ca29dbf3b8c6a58edf0a6a3b82190c3211e39460e18b89f0856f0c3c15b4eff9dfe11746464da381da460a633d3b51b4605e40b68c6699db0224b2e810f2cad31d660e80e92275318e64d8c7519da05b40bc8c6304f6317a676c955196609ec6624c7599da05b40bc8c74a7374f7c24749c3a1c6270c0444ead8112044c756538ba7e2480a72cca7100de293a5a5cdcd192605ac72c4a1f943e08441078b4aa6ef1bac9bb53439c1631142288e08a45f13c4917533589b61a7a992cf4f099e3d5a44dc36711354c2e865869510e94bfe3068226a5b3084c2fe52cda6b6579c1cb52c7884a10b470c4987ac2200e4127862e84d7058c737898704d54aee2178632847f093411f52af849a18ca949cfe307b942a62ea90a926fd4a062e09344a0d741ac972508b8d2a1b842e9908aa0d7429c9bf4e6f8de239ba7ffc73b1ffd3bf677e86d686730ce48355243831e343a91bc58b05e12afe3348abea3634efc8bfc3352bf944e627b9138a2bf1a3c335869522bd45de347915fa6ca554a8a9c5d528ad0ee611c83b8a27319a46e851038c5a18bc0308beca16b1a3cb765095884a10b42ed508da12a06c282ccbc5028e291a829c147153d4136579814713f940ce8bb9534a03f20dca9a40b38166046a25dc4bb0a053fc62818e349fdb05940fd923725fd0d8619a83bd06c13b3e2b38ece9fcf4e6c7ce4e5d866a4aa26e8c7151ba133a672e8ed719d242327d6d381248d0c9e193904d2d393e8e87190fb1ebf044c25e423f8c0a0cdc11f919e8f131e2401c4f498b9e02dc7f64bf3a0b21a0c34480b117e53d1e9e98682890f121c01c4f29a28e3b221a5c3a506953b5e24186830906136cb75473ba7021cea76ac14d2b1d3af63c48685054600e275ac6850d060a84a0c434b8b9e1224a438d29032a351c1a54e539ca61f02733d283000a012a730cda702ce0cf44a7479fa2aa1e7c0eb4d8b9aca19046c5493987460a6c30b87432432025c05c85ab118a4b3c49c4e5b85364e82729c2a31189381e0fc8e069b070a6c95492051fce18226abc29b25661a749d04d378e2a1c5c5544d218e06097a4e5c33b139531ce3f787f118e6218268fc5950ae1330638a874491fb00d447e435f807a0d7a06ac3c91dad026604c80d4995f03b490b4ca1833a14123acc1e10eb124e60858938980b16fc7f892ba815f185c3a180af012e30149028608818f5af450680c7004630cc12f9205091d31be36f8b32980b0a6c12f96c7256613846374c018d8621cc3ea94ec957f1a5496643758b06530204cc099013a16da061c3a92855006e00d80c328622afc1ba8fe30c66109c66085db2db52f9e1d5942a86eb50c455f863300361bbc19a837524c12afe00d9431157e4dbc7d18632976b398424f4abfa73a2afcadb8d1b1d2d2afe061863308324e7455f801a970f15f420d86f4957f2ed437d8883111220d43a58abf170d2ed620c94170df6220c41a85290a1e2cfe19a93cc95d71a345754ac781f244e2516c68f0d1a2b1a37ac98311061bd435f9524930720d48194927990e4cd23fec7fd195e3282482c26506f122de85089268c0b0cdc69045738a9600e436a84450ae5168e2788bb4854f447c74a85150b16159c7a440c380364dbc31980c3031f109c76a40c38de6030c9cb818f0cda168a14bc33524c1063e0c786330c5e006c379867f0dde0a5c8c782a727d60ef4635864b0d050a5e00d862f0de619fc377818f0c66181419a83bd0dae49841b980550a9e18cc20c939d20a60a5c37d4605803618bc0c786f3054e19fa2d1c18f0c6618bc00d94310dde0a9c841833528aa1b5c80f819a87db33cc34242a78dde0cd41de945518d61b5c32585b10d05063e153866d003618bc37982a70cfe1bbc1d386330186164c0c783ed05ae016c21892610947103c8bf418f854e18cc061801b0c5e1bcc33f86ef21064a0c2c98419273a1c742e886fb031e0fac18f929309464f341ab936f0ada34242d185eb1305128e44188350ba2143c2d48529123628c46028a26831f) (q (ReplayFast.packedGroup 6 0x19b4581868f1dfe2dc45e88bd70e6a4f945d98d8509e61f243a5863e97a32f443478fba97a33c341d683a51dfe2dc45ed83af16820cd41cc818520022f4438b871b112621843ee909b10e640542cd87251df20d14123866d0c5e2c0c3328f9ca02b1b34288834119222f12800c3ad1dfe2dc44a38b41075e2f6a786cf0d1dfe2dc47598fbb8cda2c0a77fceff1f753e562e58bfe9dff3e5477f89d31fca4aa414d92190b553eee7868bb30d1a418c7dd8a4701564e445a04ff985363fce959825f09c24e0482382d29f7719b477f4f959dfe0efc14d8ffa9cfb084473e4f7f827e4e44108908c86df1a3c18894e104920dba794c5d521ae04dc8d74f0d8e2a2f6a77fcb031dfe2ecc34880ab16822f6c38a8745212653845584eff96061a3c0558b4117b61c543a290932b0e54c4a718bc49df304e40a2911f17893bce1248d0a9d6b1c54a574ea18e5e0d8c9b44c87a70202221b1cc870e5e18841b195b0990f321c31095b10e021182733d08714c1321e397861f0b92188485986eb190e224485c870c9b970d6c2b544619b9615a2204c40908c1372e2b5852103a92ed67b48f9f04f233e24bdc64b05fe4d4a470ca09028e2cc21b1c86926d21ba401a851f0ada07dc1b181668e732a541248ae88cb3405435295a88b5316bcae5453980424932247c8e1115910fe915843f1f7619047a643dd843e03ba0cdcea104a102ae1d089d105460cd405592cd29e6066c39183ef28aa0ef4378837922fe48e499486d717da3a840df804b025618ca0dfc05b0c6502ae8bf86ef033627441518335265251541d086d701561de409581bf03760f74b06863287bb05341ee41bfa79e054a055d455066a1bbc0df868322fe5aac1de80ab24720de432595ce8157515419a81bf0d06066c4e882a326520e840c68cf3043e07740558bec837f066c1d0872313a211e48bf86ef28aa061414783352d560ef41b087330dae143c0df92391a62094c24783670a72220c44488410f6e167c32c85a91a362bda32cc59f0b523e54b6d868f216a487c57645a995f619645544539a24e1becb6d9412891f5b6c51a85a90a72123c2cf45a995fe2f3455682490d1e0c445da453995f228f4347813f2992532a247c8490f2e210c84994cb13fa51844f641bfa8aa0cd437786d7026a274499482a12d5606fc192868103360e841b0818d1d6a25ec9e787330d02123c8a7960d07de4e5c2c98dca891f1ccc00d86331a724e5c2c98e6707de3f220dfc9d122fe1bbc0cd82a3066a4ca4a2a83bd0742035c06d86d727be57ac80880091ca6087c1c0805f1d4218ca0cdc19b28aa16a459f419b87420ef4a2a96ab0e3a2744150836103364f9462e8539037e06e41fc8305064a463c9a681110e72006c1b390c9091e1a0c34993970df622243a586b72a5e505a39cc71d27ca34e49cb85931e1a33e40ba8e3483370e841de94552d561c7477983352652066c808801f006a245c37887389de745c47fc46cba2d2006a018c0310d96152a771d49f270d3b862e4960c8a2f081c28b4d838dce53da6abc68f2aa5168634987250d0611e42d04c618e36528c898494d9fca0e8c606829b2566097c90c88c50b565acc4a68d8318c2355c8088916888b163c2224cf599ea088c26c4d258e2253dc6924a0d8dce44fa3b5c66d053618cc3b5825914193b7e1148dc49db71b8c1a691d510ed39fe19783af2ae539f62bd906a9cf714542c686e929d2568c2138e3f9c7e283a739c2470035397e335831104aa5a64a704e5b841e4002600c3ad1cb9127e347940f1802554a14bc6ef093e0a5a718ceb31efe4092714c6752219241618b94a88da31b5436889049c3351cc03883d09b57410cb044d4d849e093401c4d3386fa1bac1c34bf98e2a432c5fc4d298ca6059a1cfc5ab073d349e5388a8b1a4e2782674c6d720c204cc4b74ce5821250ba16ec2dd04e638a2118c6f12c7104f6118813d04e65a9a63cd3f9222e18ca03cc73100f128566d381d281ab285406a821116d92fce044808701ae007c0b345418e3e0c8c8ae854105a92fa66688cd70b2e31e25dac71720491166230925d08b1271677f844f08d2323a3f5c70b0ad50d2e3f5834a9213170460691aa912f45dc405d18920491fae1d285c3091234a46a3904317e518fe806912b200d161e28a8427085e2fa22bcc3a325660a6c7f29219118a16ac1808e5a8a531a3c812912b280111162ef85bd24dd10f626095a508f509ee24c90491c61098607b91c881772a2c05d82610cfe199454491271106222c41a885f087a2a14222827b0c5614a4541858725c914a667481e2888b2a2436d801b1a7618cc54084190c7e15e429485d30baa143c97a8a82887b2a2c21e8a610dde11143998e5e8f5f34ec00d44458fd60e8c33683350536097c36b894d18c247f221ec0bb151211142ba82610cca1bec440901311061f5421e8a710fd619ee4cb92ca887b31749c889e084c302ec5448ef706ce29843d7857504c21a4c54590152ac219ec53883ad150a1ccc21e467b81762a2477b8367151618b420c87af0aea298436f85ef0df2220c4408835202619ec540827b0a52338c287930315051ebe05d8a891de611145428579150219ee96e827a817702ec4f0867b0b1a1ebc540467b8cf641d205dcd430cf65164398827b0fd6124415289c501764f246a68c891e52) (ReplayFast.packedGroup 6 0x3d4424a8bc5158e0c1c74d4017821e32ac08a8f4104f6044c7a984c5086203c400b84fd10561d74786888e802f04547a0810f011e01ac0898f53098a10c407880db01ae034c24884990d023d3479f840d27d60b6c00b87bf0f7a1f0c3ab914b27c201040f68e6d00c23aec0968d28802f0aa416d806b052208cc11780171e3225bc0e5826103da07c475d812d1cd911ee13d808f00d6044c7a984c5086203c40f3847b007644248a58829080e1ef427e8cab092a12640888f511e9a3d043598ff91eb111ee13d81131ea61314218843f195604447a082db1e7e11ec41691070ab511ee21881131ea603c427e8495061510fe0f381131ea6131421880f101b6101c416884f09fa124424a84991ea23d3491f93ea880f01d410581131ea6441c0bd938d02ea3d546f281251e2a0b169978f4c84f7044c7a984c5086203c413d8f51080a1254203427b9eb61e947a08111022a01ac16287a51e82045476881e702263d4c262843101e2036c34b869904f63d3421f882d109e13f42ec84910b2a4faa21fc431220e5c6a162ccab1da2079c04781131ea6131421880f100764424414910702f613f40ba8f550922379421f805f0a7a4ac2008c3e11e9e3d5c0088f51080a041c65581131ea63d5c218847b058a3d3223dc0430982124c4e7882c858b3d4420281091da2079c0858f4100d6044c7a984c5086203c41628f3f03964722162cf510216041c0898f5308f60104162862b2b9d01066558c9f00823c6223dc40502263d4c26284311c4111ae355847a8023042476881e702163d0403581131ea6131407886b30d563d647ad86811e7e0b6c8e48011220e11aa008c10b1e8201ac07880110802452c7a687bd1ff111ae21881131ea6131421c43e19eae421c1f08f5108d632ac0888f4105c20b6c23dceff1eb511ae2358f41022a3b4403a847a87c3044c7a984c520c620b441587570ffe205c3ae83e11e8204540888ed1195611ee0bd905887c310c40898f5305be0b8416d8f4b1eb63cfc1f08d5f092a182c78c823b08f63d34326806119e232ac0878f2d17a23b4223dc47b0b2e0e4c75d4f2d81b6034c205803920da4282678cf2d1d910f8679f81131ea6041c0848cab1da242347ac83e102ea4e3478c8cf11bc942367ad843102263d4c3268f4d0086124c201841ea0c710c40898f5301e213f424a84931abe3d340858f4105c2418a843c07f1abe042c2358f40a0b34e344bcc5591ea911ae0898f530d561acc7ad8f590c924e0203fc1131ea63d5c262843101e2023c03f8e6d00ce07c44bc407f82263d4c7ab84c5086203c406d80d901a611ac768810f2ed632ac7a08065007a2f147a8841100fe479475d90591d3612647a686ab20c71acc7ad864d1eb1416665580d3193e04b46d386f10ab215847aa8b790ea705e46f2407f807a10c40898f5301e21d4c414807f09fa1aac79684991eb619347a64bc5995600f40328f41011e044c7a984c5086203c424a8ac709fa0aa44148f3f23ca033c75d83931e9511ae7ab81e7011e044c7a984c5086203c42358979902a0344414859509fa124424a8bc488d7082c218811312f21564310443182263d4c2188f5508da117c229846b19563d347a78f59022241263268f4120871aac7ad4da99bca36a47a8443182263d4c2188f5908de32ac617c1110d663d025e2c5711ea110c682181131ea6036c218864d0c923d345e2892d0222041c7a88c2f1e82357c800875b0ff23c5a218d0431eb641247ab90591e9a1564736806703e210c48318f41022a4e32831cf5b0f4b044c3558f528863044c7a984c701e20444083810f1e82357c76882e1011e1e94218505982263d4c2318cab02221aac7a050498aa2410e0898f531e563d3c2259015a7f23d327fcc6811e7e18ac1198f18886301548008491092a3d442068ff9086214f46f250018c16445c78c4ff9863618ac78c4fbb8ac63d3a6d4c19d03423aec0938da89e1b0aa477fc6811e7d156e721830b8d023d42089c113195601940868d5f007a023c08b8ed102323d0406b817b271a05d45d98f551bca04942ac85550a9e156c7a793251eae079c77f830b0ea649149398f4a9dff044c65581171da205ec7aa938d02ea37942ac81251df34cbc9d6430b80ca044c08c80f101a601fc64f8b7907fe0c2c8734c198aaa4e3221fd38d0ab210fc7a74bdb9e5a2f5e3158c9e97a330ac6f24bc599563d4c7958463207a3d325d9ced119564e340ba90e11bc92e5637283af0d2a53ba05ac0b505ad2dc61238c188133508c0f18259054610b404c4b41862652a2581c6eb23864254a9b4a1b828a04fc50d4ab1827e2792523c5db22f9274e336894c90db084c3fb879707a24fd48e8463f90da18fc4e98a470d1a25345d94a4797b61c54581863f20b2291c5588bc496072c0c2e5886d13a62ffc09c8eff16e218fc523842917b62f445eb949316820cd45ca940b2c452e565ca886d160610a477f8bd116e218fc5238bd70426274c2e58bff04520e1c9e4936a97a348dc581c86d0c7e0e8c7fc4ab1890a481c8f9486d95623bfc5b8863f148e2c0c18783d51606092431f8a470fde1f54a68463f9dfe2f445eb83a516e219b4581868f062618fc344868508f21a4c77c8bb309e61ae4439887b0faa207c3fb886d079a10641d686332a860e5a77ccbd11dfe545a31fc28f17b6))) (q (ReplayFast.packedGroup 6 0x10c464f8f191d923fa4156875505c20b6c3ae8f5b1e7e3514185407f822a3d0406b80d901b610dc6af810f195610c40898f5300ba017c64f8f191e9a3b24156914724fd014602180110daa044c7a985950196014475d85b50e42170403f8d5f0342068c7688de5021e04547a0811d00ba017c64f8f1905ae3d34156849914a1047600885950196014475d807f1abe068c6f2812900862354906407f808600442ca805111aa3aec065819d02123b440cf8de502525b92028c01101ae0cd40288d5f020e04245d9405180220e447a58395203a3cfc0218f5703e6044c7a984c501e201447a0811502223b4465585f300ca01fcb9f84071e9d014600880cb033a0e5479f809307223d2c80e80431eae07cc18282a9023a32ac0878ed1034a3794028907c823b044c7a980431eae131400886d30daa10c4078807500ca00f4bb8906f222a327c7a8849919d23d32065c1131ea6010c7ab84c5086203c408e8d5f011e0544768810f022a32ac7a08065007a032c2f881cb1eaa3d3c0f085591cda0a4cb358ebb020608cc0518f4b1c461d6a149c03d00ca023c3c390ed0eae1d848dc8ec9060e028a119c3910021078602181cb1e9e3d5c0898f530be23d540f885591cd9032e0a88ed1022a043c08e8d5f00863d5c0f080cb00fe2f147a78017802e3d420f0c0f102263d4c21880431eae131408e8d5f02a23b440878cab022a3d042eb803d109e21343ab875d1d920c4405141518022035c10581e11e96054473681691bca4f249c642178932565c6c841e180863d5c0898f530be6082c08e8d5f03c242c41e58f41022232ac9c6817b1eaa156421f8f4e83c3010c7ab81e702263d4c2f9808f098a10c407887990f3a212c41885d909fa1c9424a8f5b1ea21a0480e807f102a01ac7a7411d82263d4c0218f57098a004406b810b02123d0476885f303ce04740a88f4b079642c43cc884b0bad0546097836502cd047608481072719040e00886d30daa0aa40f040438086043c76881031e9e15442b18f5502e239b2081c1031e9a041c08e8d5e8087040c7a681131ea632ac10b8f4f008615547aa853502a2357a021c1031e9a044c7a98cab042e3d3c78a88050eba010c200880701b6035c06c938d086e357c24c8696842f15442b18fee8207044c7a98103098e130c7ad8f4f0c9a15442b18f59042e3fbc6554217822630bc7a941e1a5be3cfa081c1031eaa155473693f9002232ac0b58de502524cba081c103002215d40f08cab02f63fbc0bc8ed106ca47646f241e18aea004436986d501a601540f0856f081616aa0f0c0110da61b541b2812f0ac656ca081c01101b603640698f4b02a2357c0818ed1021e146c7a082df03c207ac0f78ebb1cda0cd46d341e1995600f47a0808f086203c45ed91788207040c9fc8caa82a3041c0848cab1da2040e20981e0802305447aa8103195600446af810902f63b42008c103195605447aa801102263d4c10b8f4d1fde14d47dd42178466034c06d801101b2085c768851b020632ac0a88f5502263d4c7f781791bca04942b285630abe479c5bc80411e9d08ce06980db0022036410b8ed10a363d040898f53208600440898f53092a3d4424c8f4d01a6036c06c82171da2146c7a08103195610c43408f3f05b60aa414987bf0f761d5c1af8bd719e1085e0818cab02a207860bd8f548207040c7a781511eaa043c768801102e2158c7364103820e357c047810f1da204447a081511eaa00440898f5301e208cc7a68103092212547a8840d24c6599c2d485951d7606840f082170312048c36b85651cd9085e261806b0bea43b43c191b90f320c3410b410382263d4c261810f1da205447aa80110862040c416882b220e205c3ae9215020e357c0878ed11856379407880d7014a11ec0ce81a10b2a09ee3bd8eba8467043c76881071abe044c7a984992806040a0a8c01107c23d3c2358d5f046609ec7a6811d82263d4c0888f41208601ac0898f53098612640a88f4b086203c408e89a10bde182c27e4151821e3b440888f41011e49143ad9000823b044c7a984990802130c03584310b2a047475d85af233a3d4208ec04902263d4c24c810f1da204447a0843101e206847838759083a0b7c08e81210a4e3d2c6f2848f00a2054213dd3f9046711ac6af81131ea60f847a7801101b603640698cab09263b4428d8f41098209ec02082331da2044c7a984310802132476486970ab61d7a34bc0d301b6036428d8f410622223a305c82d0ab7441c78a44c9807a464a020cf411e3201048a3860a89831244008846b1abe044c7a984951ea2498c2a986d68927104c655447b81e2035c61580a5099236a2235c011020e32ac0848ed1082715540b78e6c87c31544008c1131ea6036c7ab80110be617c47688f55022a3d040e58f4f04f60a462ab854d082509ee0898f5304c31acc7ac41cb82263d4c7ab84f303963d4406b80d901b6044c7a985f31da210dc6af81151e820984154846a84c3035c06c80db02263d4c2f98ed1086e357c0878cab022a3d04218888f0ebe441c3ab8cf100823c54119c62b1e99072e0898f530be63b4408a8f4101ae036406d84371abe043c65584c5086210140e596d71a89072e0898f53092a10c423e88190eae0c44764401182263d4c7ab84c508620f847a780111abe11ec768810f022a32ac7a0803d002e) (q (ReplayFast.packedGroup 6 0x48ec496404780ae4542022c057038a1ddc8a084b4808301046554029802e0044768800100523794020c16b02f225e473640298eee071486984b300f607dc8fd8fee802f357c0088ed1009a07d475d807f008a39b40238f4d19563fbc0b58de50a7a048c0fc8f4b0082037400b806701f2054c0ce82190e8200a479f407f808e4052026c0451cda0044768804d1eaa3fbc0b68cab22163792026c0471e9a01040228e6d00223b4400093f9195605ac6f2804d044a30740e381c9240101360088ed1008e3d3402080451cda4fe4655816b1bca490429e805f009a0db40ac404d8082004476883f1008a39b400080471e9a4fe4655816b1bca49044ea8226808b011402080111da207dc6d38167006a007c000804d1cc226b4112404d83ee059c01683df259e1342022cd5f008e3d34020804d00fe06746f2804501f2023c27480111da200040458cab00ca05e47aa85590aaa3d3c7958f57264a23d47a8809d081a025c9208f4b148e07cc80e8061102a0aac97540978de2025c1c98c6a812f0e940088ed103b617247328c6a80ff37940088ed103ee46646a1911f146a0d9c7ac862b113e006a026ce6f00223b4402080471e9a357c000805f00fe022c04b804d0136027479f8f51241632ac01e80f909d24c64968875f1eb6441c3268f4f1e56390a04bccab007a017c274840d08163d447a78f2b2d6241ea03fc0471e9a39bc0208d5f00223b447ac936f06ce0134206840b1ea23d3c0289283092a115483a842316f9013602f9241148d01067a0826100223b440208001008e3d340458cab00fe3d540bc8de5038e11b4026407f8002011c7a6808b09d201fc73680970ab23caa04bc041033a357c00080471e9a022c655803d1e82025c78c8c9f2382451cb904097808206746af8001008e3d340458cab007a3d0407c80610c5633c43aa875d1c9a025c051407f808206746af8001008e3d340458cab007a3d0407c80111da205ac6f2805f038e01fc7ac86cf08de5c843aa875d238239340518f19012f3cfc152914c80ff41242748f2b009b3d046af862b1e32327c16b8c10808300040238f4d011632ac7a08d5f09d21aac3598f5b1eb219347a78f2b009a01fc736816b1bca31dc248862b008101fe0088ed1000207dc11380511bca162c50d4051824a4cba026c001011632ac7aa8fef02f25a246f240478002011c23180891955011e6af80111da20054023804d01be4904b64913a809b004476880171956019424c924100a20a9493f8763106241e42f78c7507e20fa4026919903ee39b47f7816b1bca4a24391404d80223b441f483f1054a49fc3ad8f4b002e0864459807f05da3d6c39189d5103613840dc8de51eae3d440268eba80ff3d2c07c808f102a07bc0f58e6d1d7604b46d383351a0d01460088ed124823d2c00b8cab00ca03e4047800100a206746c8875b0ff20c948b882d905de205406781ef03d63d5c78b8e6d1d763d4409692551b4d01460088ed124823d2c00b8cab00ca126407c808f000201444158829102e0c9416c8815019e07bc0f58f571e2e39b475d8e2f1ea1014683c85ef22dd011e00a8cab1abe3d0402887ff002a32ac7a08d5f008e014624c875f1032223c35582a91eb63cfc34097691ea1011e7a08cab09320124883875719e23c547a786ab1eb621a41ff841e80871df40c14017898e13147ad881b1ead00460088cab002b0004044401180ea082c0bd8f55002255b49c64011866a0042009d107245500460088d5f00ea082c0bd8f5518323d5c0f381751bca4e3409280fb176647d46d3855901d23aec7a7932503423be41628f4b007a023c032800124562014883875d2212028c16f82a5064a3d02008c6d300ea082c0bd8f5518323d5c0f381751bca4e3409280fb00ca000402b8043040607f475d8559002202fc8f18d3b201d00469928f4f01223d2c07580e900ae025c36a8001033a0044121803907fe004c21c910722120b7c1768f411eb64cec1619247041a0db43408593213a1a7a009cf2b275a12bcb0b40119e9e024479f901d0e825cfc3b680150026441c3e18e4708720a9479591f12759000600880011abe041c00b80d700870cd45d9400180863d5c00b8ed102263d4c2f984c5086203c4047807f09fa20ac414882f0eba1e6c02890b1014a0004023803d00763c6465591bb1e820c240544051814e379400b8ed100a2035c0ce81a104f501fe0898f53093201fc7a640a782263d4c0218f57002e3b442f984c5086203c402281a5042e3d3403f9597014901fe02881131ea6036c248849527d63d4200bc0431eae036c06b80d9086e04546af8f4100fe379400b8787014e040c75d81ed034604840c340a7802e1d7c06b80d901b610dc6af810f195600f402881131ea603c493f8d45014e3d347a8849127d5005e03f8de501ae036406d84371abe043c65580431eae10c4883816b02f239b47aa85591e9e072c721801680ff035c06c80db086e357c0878cab007a045402880431eae004436986d50862044c7a980d302521de475d81ed00fe032c11e8b7907fe047436782510c560a947a6849924fe200420f411d8022035c06c80db086e357c047810f195600f408a8f4102263d4c0218f57098a10c47f482df05b63d2c1c78f3e8197035c06c80db086e357c047810f195600f408a8f4102263d4c0218f57098a) (ReplayFast.packedGroup 6 0x44a41a24325963e2c4c5308325156e092418895b1156e1a340368b1909e63614812874b051e0a5435c432597ce2c5cb4b965b1c9e2c5480f8b18861b0d9c893430b865e4b2c6ed8e8f210a134c0f3824a86130f6c7168c85196605dc0b88c3f22aa317a16dc6e50d2a0b6a183c62b05db445c99342e18cfa04d432d943485b70ebc7f342d98ce201f47658cb685a31bdc44188890f8a1d2c165d00723123e72162cb7926010afe165904105a10aae38f871d064d0aa6347889882430ef4090429d819e1daa149c311062629f213dc619271509de151860480e301c45384261a04e261a121d0e301124fe47af42338622092489694ec845719ac7c8407ba2463b2c03e814500f50876707870b1c69085e12387ae83fb32f43858cc683f7051439f947a83eb1a5433394ea83db16fc1e941eb9b16365a0f0cf0b1e0a114464c41dfaa622cf20e8c13f1485073691e85cb20062ffa0e5c91706f9072620c947a838b17548d141c18e364c443fb84e907a2082cb2b41a5abf246fa0d1d35f23120b2a0d0caf3209a12120cfc3570705062650d8c9a830f01749274159977615fc5c54151a18e04d6afb862e825b09dc61341239ab6359413a8c3482430cd464e411d8b8e4b12089c6910e89040e864914d18ad03fe1e0942c81fb1bc4aff40fb853a52d207cccf3256503ce2c6907481e316c480840cf84be093412796bf091a00e2065c501217502a612a8000814f37846f9827518a5028e35090cc808f1cbc810404599b609e47c94029ac7a336a009c045177e00fc5ae8a9b00260eb4a268bc2802700a45778e5d002501160148aef0746004c19a804513464f348e19123081e091c0238d4d057e04d483b403f807e004a04bc68d09e23742032d1171385004e54d8b2d002631c47348b8100fa019463c8b9d1702140c2788cb080cb01140328a9b165a004c6388e69170201f40148aef041a3f945188153010e04fc61f4013808a01943988a9b00522bbc4d186e7268a025c1068a312386448c33e8db91fca409c254870d0a9a021c807908f0d12004c15f8e02812f011403fd1c3224636e4030921a80f71a9c62a4065965a2a6c5ae831700ca0114910832f048e0f3489187f1177e31c43f0894080cb0ebc5e1404780ca01140148aef13460cd433e804680cb01945df804517862a6c3988b5d00522bbc03d8c0128990196032807f16ba2efc54d8045012e2e0488b867100fa0cd4053870b0145029e0148aef134623f4126824f1d15028e18b8cc6812f445c5ae8a9b170201f418b8cbc80ff2d745df8a9b165a0cbca2f87d30fbe37e45e1407b965a3164638837d000101965df804500ca0fe41fe83ad06f62cb43728c71065e0d343a788ab1f362f0a032c03f177e2a6c5968c590dca31c48db8001065e2e04338807d051232ec65b87b120ba1f7c1958cb2808b2f040228b2d00522bbca428057a21a0136123876a808f09348814045978200a45778e5d178601061d68997113500fe01496ab15dd00a601f802901562d7201fcb2d007e1a3c1348a9a80532a6c014803f8e2a2f0a014c313005200f63478249112d00a633b8b80802f0ebca7740158b4e2a12009c91727cd0046830862e80170cbc83f938e800300040088ed100263d4c00a8cab00163d547f7817903ee37948ec86f1002e08ac85993970a2a20cc901401780223b440098f53001600546558fef1eaa05e46f28125215e071c822400b80223b4400080131ea6186400591ef044d002e0088ed100263d4c30c800b1abe0054655803d01e600040ce850b0a0612fc26b84d509223d3c7a880a5080a0702005d2c300263d4c01484a71ea212440088ed1002e06d475d81c51bca04840e6819d02d605e47368f551e26015c2aa83d724be3d5c7a58f410996165c16f80fd001500a601480130a063d4a014c0111da2005c0e28de500263d4c30c8f5502f24b0a00bc0131ea60044768800121c632ac00b82270c323d547f78179008e379200bd0e3195601940098f531d223d340088ed103be07d40fd81f903ee3aec7ab8f4b1cda02440b58de503a21ddc7a08491094e03f416f8f510806132c3b388088027005c9618013007e005c0088ed1000200a411386130b8e3d543b887528053004c01f801700223b440fc81f7005239b4114816b07f649ac6f24013800200fc0088ed1008200a400982248053005c87180111da207dc736803f19563fbc0b58de50b16054a009c0410bde00fc0148f4f0986005c27480111da2000410e804519563cac07f804d10a25244248805b09fa3d34009882c809b00040088ed1007e010410e807a808b01ec3a34041802e438c0148f4f00223b44000803f044e07dc73681f51d7602440fc8f4b03be41c41149323098601ac00b84e919563cac07f816b1bca49ac7a086ab05be3d6c884869f220e402201fc0291e9e130c035801709d200447688001033a07140da81cd1bca3aec090804119563cac07f816b02f200fc7368f5503ee01141158057009a3d3420085551eae01fc7a584390122201488387852212465c0c482d91eb6165c21b84e11ea101fe0e683d680af07b42aa8f56809b32ac04883d724be3d2c7a082df2ee22f5c3674045802e004476881c51bca0104655817924d23d52020d0e3002d00a600b90e3002e13a40088ed1195600a40208de5038a015c0238fef008a)))) (q (q (ReplayFast.packedGroup 6 0x14542a1814d23ce4d542ee4015950a2a0400a90328393044c1b082be822729840e48113149d07b639885c90b1e33d20e4c66d00e1044e347832f00e20afc036909f2ae204e4ac48a808177044c05d94bb150102ee08980bb150a0afc0a2857b03da2a0c0e485d315160d845388215278e23620f6c2bf2a6a20f41b087f7215629c20e4cdad00e1044e05d8a8500e229840e48a8b02262a041f78dad1505044e05d8a8514c20cbc15f86e900e217342c685150ada056c6d38eb72592044a0e4ca6103922a040a285d3151626a443b41c987be0724530832f01762a1415f86e900e21734a63858d0a2a150c09c8a0f2ae6102caf28a71263607b44c943df8392081c53080bb150a01c415f80ed0bd20f1c5418a8b0e623fdc45288352a6a057c54041c994c20afc0e4858d07be2a021f7d4b32a690f7e05d8a85065e0514ab98a7100e20afc39883a92ace50ac54142e180ee3cec04441c998f207240388ccb1916319c1be83ef07ce46a20e4c0bb057e1ba4038855f0ac6283cad18a81002a3872079c3a9220902ee03883a5057e4414038c0bb039201c434682f114fd01c61ef8a6100e229c44f082e1150a04fc19a806d1d8a061407941c981762a041708a8500e229c44f0822902a6005475c40bb817601c453889e105c22a1415f85750b1a533454088590282487205dc07114e227841708a8504262a2c15f88f100da175454183f10aea16341148a8101761c242d281c9258a170414e43f195160b8454285d5150614742e982bf07be2984375807114e22784109856d0452058c6028827027e00546e743df87be2a040388a7113c20b84542821315160afc374858d0a2a349c9d985d30fe215b43f0815b25ed0f7e0388a7113c20b84542821315164ecc3f787d50db10f5e3e987d520261fbc68940f380e229c44f0813f041e01b48f594c9075a03cc0d842e185c22a042e282bf0b2201c44f08a71041e1cbc54595b11e8a145483485d32896298415383352d16419468442e180e20afc6a1837d00e227840a08a71041e01b419a82e123d653243d383ad03620614079c2b301e50b8615f81c90746011c17040f3a7d2293a038c2bf00e2163c4f080f31502051c038857515160afc0368a851cfa2a0c2d281c925020b863468a7e83931a3c52740f380e2163415f4071857e42cc530832f0e6227840369391212601c454283df149e0e9c8b58a811b7a1a348108a7e80e30afc8598a6113c24e443ed883b212604fc197806d0bde427c15f873100e201b4688868d149e29fc1d3923d0c662a0400a81c880e303cc4f08247057e01c41708a6106f629c409f820f068a1f6c3ea87950fde0f3c1d69405030a06aa170c24728be1f4c809834700e20f5c5408a8b057e0b845438f63225e29c42e98731074e307cb468a8502271754541407187ae2a0412382bf00da293c0388a6128be424c089917b14fd01c61eb8a8101e6091c4f082bf06f629c4038820f08523d9c1f843d781e6278412383ff028e0d143ea87ef0fb61e5415f806d06f629c410781ab03620f3c8f9818505620eb4a028a4e81e72784123806d01e62a040a38345212647cc688868d149e0f5c53f40f3857e03cc861871d0c56531a1ffca6128be424c478806d23e634443468a4f13a629fa1fdd0a30e3a32a21f8ca71149e396470c86930fde1f141f0d5950d0901c652789e114fe01b40388cb4857f0f845448e7315120f8453f806d057e0fa63468c60869f0cd4067878a857f2a241b38a6128be4edc3e987d50fbe1fbc5448367057e29c47338a8914c21b7c15f8a7121be0d3a15fca8907c2006c1238a7f00da0fa47b3841900c20fc44f082bf149e0934b5f8d2087e30fa47b384190cca0f8453f806d0cda3174ae78a8508f226e21f4ca8907c2006c12380ab221a29821f0c3d7151201b4527868f07c219941b38a612d9e18ba1f0d44715110f7e0368d1087af23c44e943578dbe52a41d7824706ad0b8633e862f14c22a2c12383d70dce19f447886930cba08e417043d78cfa1b9c7b98a710e6232a43868a810aea051499987db107645b429843bd868a091c436436d969e0c4c56f43658d1e19b456f435f8d1e2b821abd39d0e910cae1d2839680e72c7c039832b162629843468665127624dc0368f4310c22c7443988a50cfa2c6c34a8dd11f3644bc35b84f509d60b7c0f9831722ca46e2195c66514c224f41958a0106be19f458d869506ca2adc1ab857886cb01b48bb43578e620e9c91e8b15028e0d5a1afc32b1402199458e9127110622143ea883506be091c31987af08324f8c58a435f940224f403683450272051c58a8f951a222ada195ca610cca19b455b832786220c96036803c80e72c7c5308325163a0e0c36d8675270a220c44287d5064e006c589824700e653445004073848e0e947278345067e2c5c09c832d032a01cc8a7839c864f0c9c33692dd156e2c541248fb2864f280409f8e1525ba054a192cb1f14c201b4192832706560834500813f06ae0d3455b4357a5020e9c58b923d20422c5473e8b18869b344412490f0865729841928327163e24f4584837d062e283458d86950cd63f547c893e5129a3eb2193c06d0e621cbc5848b19042a51cc3f78861127a1a3c4e98ab6864b29840368b130d1a0c94398872f16122c6410a8dfc864b2c4c346806d064a280409f87452126) (q (ReplayFast.packedGroup 6 0x232a113c6e91c3e42cc23081ef87ce180a07fc6e90e6242cc36b852102ce075407f41b789d6035c0db978d02cd06de2f980030c5614342ee82791892312c6288535189d040e03b93f921c6022404391172cba035c087801f02ce169c1398dbf1bbe05c46cd40498dd201e485980c5087a0122062c56702a61124af285151a09012603c83510dd242cc2a280490ac2158c08183a3018a42cc08180f71b4e24b42dd978b0e6242cc0b381d501d610ec39184b70c421742081c731036e059c0ea8102836f00d494c8449231e17ca07bc0d701b6471c0b340c5a166387c11b856106a224b439886e901ee089c05e80c5036e042c94b81ee846f007c01195c502cd089e8598e1f01ee158439886e9074607bc18e82c31ff507be1fc978b21b503de1f581f703aa04242f98227003e4a648e580be809301e41a88545055a01a43988e1f21660f2401283db07d6319c2f9850d05be09e46288c37069207bc0248059292233948a782a5059a4a0462085c7046e11ac58c8b1527062c5a024c92d189a312400180f70092125c25f90c924ba12dc627845f162512fe152911520de12fc627811708750d4639886e90e1a387c859903d0816038407584e306a213640b3862b0be60fac01244d98a425e2c2b643518a72017c9ed42ad8dd201e415683191c3e4fe439886e90e1a30fc6f8817b1b820fac31585f2855b1ba403c90b306a20ab42758c3f1be213640bd81731b8236740fb8461022e4bfa275c5a902a513663748e1f216637a461f8df11bde37ac0bd85351b82000c1f384610212180a156c07721c64f2488b965d1bc6000c29982ad1ba90d461a8843d8112021c06d96e686a324b41a8925d08925794075843d02a64384b23443d9bd230fc6f88def1bda37cc0b985f11b3a10f46d385971b650d4601a8567187e37c40bd81731b8207546ce4309842245d2170c46b171e15ec5c1407981e601e20f6c51d24da57ba0aec15d1e39040e8b880fe80f301e485987310dd21c3473d820d075207b42818103064250ac170814506110c8627b8d9e861315ec275807d172e42a45c442e18e6242cc5c18b9f165e2f1c5dc84f300fa16143718dc719f20eb417041ed8752088c68e820d1a3217942228daa82072eb45c78503007e13c403e814508d613aa079c7311a2d01e631b90b30dd239ec33681ed0492040c1068079267a283c18495e521c215b203cc731075250ac07990b30c6e1ba48c5832100f215bc2b695e50816432431940799c3e42cc6d381d321c60d4403c90db253217cc2ad81771e390d468b8810b0ccd0c8685986371cf60864190816721064a64319432184321ba4ab741038cda040a184c73101d645c422490f8820718dc39886e9075240ac28e85210daa42cc73d847b06120d44190808724c218cc012933f02050d461d487312056147428f86e921661184ae58f4686430c8431993f90c32589a190c05300b2285401243098dd21a9c9138632816b147c2908d4d016a00e20f6c351216618dc73d807d06422aec12a81ed18ba46b20f6d0b30e6239ec1d4902b15c613c40f685031ed233e471682e083db387c85985c919da0c240f6432180fa42cc70f87310dd21c3473d83a90afe051481586450b92088c68c8d1d0bca33b40f684d90f3e141c086960d1c5a0c82322c503245e13aa1a8d0b30c6e1cc4374870d1cf619940368ad7156e095432287d30fb60d4441d86c918ba2b6c2bd94a68c8b05148598ab70e624ccc123810527ca196c56a850315b613cc734857b1ed10d4619786e50fbe2194a4583510c8a143c0ad90888d2f1c548af45339bde000c6f585331bd1199e6d390e102ce3a4c0e9465b875242cc2e482231a3a075cb2e86199b4e0092309c7310dd21c34859889520161a122fac5f50151182e4e38d568c0b3d94656846708b63d7213ac0011e6609d466b45ff874e17d67168c6907e9143628694691989143628689548bbb597408b802482bb17cc0ae85dd02da21522f9c975187a09fc13c8dd48bbb0574a3445d9802a0c44aab45d78bfe334a2d7c255164915962b2953c8b53145450745a799463b9474081691c0115cea9d8a568acb15ecaac89028ab73b3464181791b7d150e9e892ad13e1146e72a8c8d02d6372227ec32f2afa0ebca2782731db513d63988ca916322c9433e850314d213c403e86e91cf61454503813f09ea313c2b38e3e89eb4fe49e4854489d733e49e4821c89ab051424244a38c5a53ec3789103094600e2268c6c309930d9c37b44c78dbe130e8498885273e517a260c4911c9e006c250d09328511266849888522260cfa24ac68f04d1124e33e8030891f1754396447ba4464142235c5850afe004a21fc14515610c6602f966086171c5443088a50fde1d143f083af1d6a0f3c18c830a8873428c38e90c2886330041e744238b9240ba20fc68f18121d120f0c9c503c1107698a92830c65104e8c0938e853b4dbc14e440f912a3682203c1411cf907e60fc8fec880b1a4425044038b0a55721ffd6011f29001e34d800687e31bb42b943ef822e1eaa1c5c0dd07150f7e1aa9414855f1a3c95f41c9855a0abca6b4113827e532a018d611026a50d42a58335006101c63479022802b01c415f801501770e948824015839229c408980bb075a0afc374807111e22a1410a8a8b074a251c19a8a83072e00542e694c70b1a) (ReplayFast.packedGroup 6 0x23c04982cc863f19b448a896507ca25841a589590d2225ac18f92a487cb259433683e512290fae38b82a887cf0cd41d2808d0122025404785c3133a06541e283c31d7e34f41ce848b086e0a8c4018bf087cb1c5c048809512d60f6e154884725cd0bbe177914887b3024c3e282ae86df092447543519db23de21a4c4a726190c6618c92a4863f208c6c2431d811e024c15742cd8f920aba0a0c24911ed00fe01f8141055b163c02441418742050446e803f0e66024404a808f0e46379c2e289bb135606a694f88490f2e4af20a0cc5d007f050401f81a913b2050401f81a91376024404a92e70baa210c4239093115202ac4a886e30e4e1a4c959892f29c2242a0d4c1a9055a025404882cd25ce01242c689ae859b01243988091012a023c422884910461e5c089858d119a4f94969898e855b0254048929f203e210a0d4c0490aea1cc4047858d133e25dc0a28361128a06a47bf899127ca23420d4c095011e0c7a01fc141139226cc02485750b1a265401f4141855a0d8402485750e62024404782cd28b6030c2e0831d069208440a081a90f22424c41b8ea28693025404788c71192051418fc4ef083614c4a95849c863b02440478949197e235a166c049059a0d8402487310b1a023c4a18f7f01862332166c58d002507ae240808f012607ac18e8d5d1ac21a0431c8d6683d71204166808f012635c434081ea863b023c31d863d1b1a1a046b542cd812a023c6c38d62855b0ab446e866d055a237449782cd12150c664129370859b023c1b796af12a10ab64ec87150122023c161892f059a1c6c44c8d8f0f2e20944d581af055a3ac2166c68f125d0b0e606829c855b106404a840508522662141c58d009109e632595bc846f092447f4227842a4b9205bc5cf2dd612f405b81ee840b0e8c336858b1a1e3a5417884272d7e4dbc6a693ed007107768ef904f020e0772100d3f3169506268ab82d6805b00bc016818883df027424341d58d0a43a434441898072496c0a7415d83120052096d56d25f9048e376911a82070d2c0ca935681ff18241cc40f7824603dc612827d1aa903de141812c81e7171c12140e5aca631a416740a782a64c548189298813703648ac40978b0a03ca024c0492166026c04b80a7293210fc00a80e513ca29949c787db10be03dc009846b01e503de2e3945a81e713dc74140e5802a025c85980a7293210fc2bf80e528b6171c2e0857f01e6299c551938f09ee1f6c42f8e8281e7104c537840714d103964ee841313ce1704a2d40a7a2f6054a04bc0970bde1cc4374870d0cfa0054281858509ee305c05380e4818b031427540e582a610fc71a40a78b0a42cc05394090d1a4d144f18a63152e2a4c2df82110dc61a543b78a8e814f029c89c8a6f17ba27ba053c9eb17ba29aa04bc7310dd21c3433280a70cfa005407280f3151a2a7404b8aa081e71ba46878319223d039639886e90e1a005433e80a72166004c4f484f515222aac09f938f0fb21d2c55f8aae814f149c0a98145216600542bf8bfd014e298c2099571151e0a74a0440a78afe149c278841b1c6a389cb2e96172106059c1f780248137012404d820d014e42cc62e8a6915221a3455787152ae1029e8598731013e004c5328a8d0446196c34684451a6e568204fc6e90e1a19f473d409b8bde1cc4374870d0cca012485980150136083433e8e7b153a4d1c546868d1ba22a8204dc3a900921cc4815809b2166298c1d487312856559c547409b828a149c00a85850bde1cc4374870d0cca42cc24884ef083651ec41c881108e610cc89e809b2c623fc204dc015092217bc281890c809303cc0244079a016316c71691dc809301e439890b30dd21c3402481390c26026c88b862b0a8a21d450d809f04aa188c302892d24ba097c864409f827e0514501409b8136027c1d180ff014e026c04f87310dd2387c1d190b301ca0fe4bc690da81cb0e8c08481d520aa007c02380be814f04e404d90e30c26057204fc09b21c6184c09c90b3013e3c740ae80a702ee1d92053d491003e075204fc10b0a9218ca04dc1391c3e026c1f58077004a1d0c70f809b07b20f9437490b31b4e0e6c1cc86d5025e56cc07b93308137499c04d86131fae04e40ae409b8e62387c859809b03aa436ca16409b8dd2027c04d8033003e00d4465409f9c3e42cc04f8da707420e74072839a813f04e437480a72dda35640b6809e817b147480840a78a2a15142b791370ad9012603c8e1f21660124136826f004200cc01b853901b203a4076808702ce11242b581ef00490126374807921660ab402484eb0206029c10080bd19ee56ca05ec059220242cc70f86e909d6148410283e7074e02f406b8226840b42cc70f8731040a075486d83f8840b42cc70f86e909d615ac012810903dd080605390b30dd213ac08185f31c3e0f9407fc73102161c8c9098632814f42cc70f86e909d6040c07f823707d609e418f81b72b66089c28e851501d610ec05388b124720802053c025040a029c3108a1d2caa11ac71e4279a166387c37484eb020603fc1f59171036e089a11bd0b31c3e4dbc1f586e909d644f40db8d4d22e2089e0b38024836f148467b40ffa1661ba427581030e621c342f981b7044e08dc2b585690daa03fa11bc6e9216613ac11b92992492009211bc7310dd21c3431590b3227a0e8c9c992af049e))) (q (ReplayFast.packedGroup 6 0x3c24881a70082006c04a809110824a7c3ea87c50f1e00fc0478247025a248ca2f92bd068a244c73188be8083124408982470faa1e3c0d4945f0cda01020d4c00f06ce1f5419f86c707d1069e24887d50f8a003c046801b048e04b4490945f069e250a096c08f01265b7202fc575001e0bc44c5857d135d009e0138f74807f003c01f805f001e1b6c36f8953001e1b7424086db007e0d9c37d83350b025b6c4d7405fa70a1bdc33980148083024404788c1257a250a01fc03f0082017c44187d5011a274c3b580cf048e53c43c540998536274c7f9405f8122003c44188410f1e0254047805f1226026400d87af0193248495e929f117e0d2c491409991061f54a14405f8d1e003c44187c5011e024c15d824700be032409684890b8250c431794870d120e841a58d470c8e001c40680990b5a214a096c7c50d1e024c04782bb048e044e00d800e81ef218460189828193003c9ce87af0c66267c20c89770afa1bd202fd36111050106055803f807e2454347808f0126017c44187c506de0aea01fc03f001e25ac0208e5c80bf003c01f830d12d500fe49a800f011e024c01f89150d1e131c3e382bb048e4e743d79161028a257201fc935001e02342bc8959053a13044b0400f801e04fc0078091011e06bc01f80c912d61c543ca803f00be0324154891481930324007805f0122023c107813f034e1e543fa947311c50326007808f01260c4c15787c90fe60f52007c00f11be1c54007803f1186017c41088be80bf0b0c0078091012a023c07b89bf11be017c0d489ae80bf017c06480f7025a273207bc0c90586017c01f8091012a044c0d68965136606e400980f70f221e343f0909b0b3a167c63d85d30d821b34374858d297615b44a4815b25e503de06481ad022600fc4b28091011e03da0dcc9b30122025404781a8835b017c397800f011a0e8c810829b0ed64accad88ff3069e19246dc412d8e5e06b2089c00f0192235c0dc8847022604b20dcc05f0e5e0b0c00788d10122025494f88cd035b1714962412d801e230401f88c3115219ea089c05f05860e8c19a80470f150326161800f007e024404a81131186237c46892e70192212446087f7066a4aa41d690aa822700fc1618091012a023c08989bf12d6084c41f8511135e52ec7bf895282270b0c048809502264a8c3c6909b25ce1e543fa87912126084c096899f028e524c2188944825b0b0c007808d129a0234063824728be0d3c4a24113858600fc048809512c24b9c42487970225017e01f8969001e2374048808f0126017c49782af0f961e5407b405f8586017a07bc20f0359017e00788dd007e25a4048808f1376017c95189c9035e04e407b911f135503de00788dd0122023c95e805f807e25a40488095011e024c3c9878d0f92426c157929f125e26ac02f82051391003e07b87c9001e19b449789d90e2a1a3c43e40f7801e19b4497803f063a25a202fc091012a4b9c4ec400f807e02ec007831f0cda017c4e6892912920ebc19795bb11fd017e336831f01ee003c02f8c970259017e491894500be0cbcadd88fa836b0c4c5ca412d811e024c09680c9057224ca096c091012a254c1ed891281930ebc048809525ce44947fb405f928a0ebc4df405b828a39fa007c3350dd6032402d8393001e31ac0968d24801f07ac19a86eb036a4f7c06482a3011a00e402f800f0651017e1d2866d037e032402d8393036a07ac19a86eb27be03dc02f82a3011a00e40dc958f2736070cafa831f011e06ec00141c3866a1bacab6870b06f233ac1ef41bb8376354c6c083cb1ae906ee2b281771a9506e602d81b5019203dc151808d03d60cd437593df00720a849f8889d1f2e4e6a0dac0c900b60e4c0c6805f063e19b41d28095011e06d40018d791afe06ec6a881b92c9a1c8c618870924f506ee04a808f037506d6064805b0726017c150831f0cda0e9404a81c3036a1c8c15581db1f563bbc1e58f8883b71c1cae7405b80be0cd40488095129e016c6dd8d411d7e0d6c8718e4902d631f202dc05f066a1bac07b83a500b6076c0e985cf27e24e6a02dc1eb066a1bac9ef80c90546023401c805b065107ae02f8191067106fe2e6805f214506ee1e583231ae5017e06482a3011a0cd437593df214200e402f93d681930cd437580f70cda0e940478093073a4f0c1cb81bb06b20d6c0df80c90ef235b46968d4902e235bc384870b27ca4e6c2b893ef03d506fe1d28335072e19b407b81bb011a023c04981bf21921a1434481d509c24f9473b8709222e02c46b78c2902f2000a0dfc3a5066a0e5c33680f703760d641ce81910dd602344e581bf27be00e20dfc3a5066a0e5c33680f703760d6c9e186eb011e024c0df80031a5a08dcb26816b185108de6b6958f1e724e6a0ddc335074a0e7404a808f01263ddc6b487a3038606ec0da8f7d050206fc0498f21012a3ddc0478d6906920d4411b89288503024c6fb80951eee023c6b4805906920d448518103828a004a07bc1950cda0d2c18f83a5059a1bac19a894707ce0e741d683c506b20a8c4d28887020603dc47188ff11e6243c10a869124c903de04780f70e0e50aa07bc28105de03da081c5c3074a593408142cd8cda0d2c18f82cd139a24a44a4929106263ad2166c2cd1266247438a8318859b02540478093059a1a3c15787cb104a4b4c6c2899a859b) (q (ReplayFast.packedGroup 6 0xa1e1248014846b0cd4a3c93cd1cd60a1c37780ab06460cd41b883ad28f24f3411a863327f2327c2b083232032024c7c38cbd14ba116c22b868f29bd08d614386ef01560c8c19a8371075a51e49e6862b0ac24064176809385262b4c18b8a5c80ab1bbc05583350ca201541918287056e08d404942b7a6de015400d8633085a1b2c1329434846b192c32886ef01560cd4332929926ea446488b80831a6a4d0c9d78575056e38cc11a8d34856f2f843528e9e846b05d413d936a81274dd415d4055856e02ac91a8323012602ac02a8235075a02ac6048eb314f5015619a864b0dde0dcc328826526de1a0c15d95fd0a9655b4319903700aa21fa049c323246a0cd433282c715a2296c19a86650dde0c8c91a8371075a0f343f887b5059a091c315828d1f0a01d42338769264e024caf442cd8646296c7eb8c9e858f24c47c886ef1812099432882bb1e4a18cc6408739085a152a15dd299222e020c9934235a46a0c8c11a82490ca20c1c7924235a46a0c8c11a82bb0c6e19a433f8f9085770cd431f86ef05760dc211ac68f000248d4191834714f6092433b8f910cfe18dc16382e3129608d4bc842c79812409215dcc09039d0a1e14382b795be1a3c37780ab002a0c8c2ec82491e4a0b1c15d867d169e0b3434990bd04921a3c80382b70f8e0eb43da8c6b04a6576a166c64f1f260eb44bd8c6a858f02ac2ec8335279a199431686ef26de199400a832304923c9494c89710106392c2b09478850f0d9c055806d002a0aec2ec828715c209243478ee2850f02ac1868883111222343e287b70fee0a1c1d6912111362b14160c693035306a4342428786ce0cd43778c6b1dfa094c32582872bb6091c48c801b0c6610b475e42bb864617647c842b9a7024cd426d82e7242d039662c80e4856b13cc3478d4f10fa024434987c9048e0f82138c74509420242120c2712016090445742af828e46041a142ab874257cc1cb429d8cee13dc144c3112ce50a0623c95ce846f08441078b6484131c2c676872100c908162bf956483b7430c2c6804906f906fe0488bcc83530a3c7794183898e1d12090d5552a8e2b2a05acb8d1552060c5ea867903521bec44187d5016a50a40df40b583062f5409080b52861048659d80ab1552060c5ea867903521bec44487b7048e01f4146831716d502d659d8aa900fa1bbc0c18bd50cf206a437d88890f6e06fc123828d0512094c19a93cd060a270418b831116d62bec1d0824d016a04820dfcaa903062f5433c81a90df6220c3d78633177a10640a2852d226a54420d3c6770465060e0c181db1a1a2cec1978049238610642c681a71779060e0ed867d2b62060c0df8b6a83072dac0ed867d155201f437381a925ba59ec5d58bcf0806085442d877f030604e41fd41db83b6081402487310e160d845e98aa91676397c05485ff15f508165548bd3040a2cec734837d015108163758b6b15520c5c03e8bd30ce206a40f58bcf0e5e08142788bab01e6171c39181fd06465914160868483fb07f4662420583522dac554831703d62f3c102820f017628fa102c1a916d62aa418b81eb179e1cbc4e094730bc6469c3f78bab0d1e06e457d81cd177907ae27b957a83b72aa403e8bd30ce206a40ed8b3b11ca2dac7658d012b6216340df41db97a62aa40e1c255068e4a7416c41bf977a06a45e7821509ee10d40dcc145243906be1d1809883532704adc85890b0a2ef45ea8bcf0dd231fa0d3d5b92ac9050634782132b0104b6208809d025a301c3174137871a0e24104412d894a58c2093c5591f79044e198833e819f438c1d38077222e0b5a04ac2150025024e26b8290812313cc34686330c5e106433289b9026e4d7a047c32d06550236189880b2801017e903848480830c4444b403f824e4cba007c08d001e0104441803f09921b0c1b386fb061a017c00d899b048e0b1c096408d801e0104441803f06ce1bec186808d011e017c1a7801a811f003c0208883007e0c34499403f807e0244487403f807e0254020808f0122229496586932566238a047c00f007e02540478093055e131c3e3409591ce02460078041110619d4b3a912712a50106020800f0122091c0a08095061a0cd49e789ae812b02441238113001e006c01f83c91271024604881130faa02540d6945f1285025602087d5001e526c26440918282044c0468091019e06a40894091812a0244420929f00821f5400789bf28be0c344a24141808206fa089c7c5007e023c04981af0372044c0a089208227091c007801b0226069a0dfc00f273a06fc8ad898a837f449c00741b98f8a00fc007808f01261ebc12381af855e01043ea800f28be0cfc2688912808306e40d7800f0082006c3ea87c5048e517ca5d893f025a244a0dcc041085201043ea803f0372091c1a28139067e1b340d787c5011e024c61981bf1246577447d41bf9082024404a859e8377172c02c8f491daa045c61c84ba837334ec02041af8faa01040d6c76b048e0d1419f8139065a0ffc064c29d0f1501060468041019206b44e9898e835b010404a809110824a7c06481a9053a26420d4c08d13a503260648247035a044c0d441ad8f8a00fc047809312420ad418788f6835324740d3c0950122210494f89230f1e023c95e834b117d0326420878f001e024404a808f00360324089c08f07b200fa020c88d0fee) (ReplayFast.packedGroup 6 0x1ce0988adc802f023c00b82ab2246470c123841900e601242ba81fb00da023c00b8731055619f46548073002a12544b9849315ad005e04782ab2246091c8e180170642282c4ab806d06560adc8f9868f0d1a2b142bc8b4686571b9c2c34321802e2c24155808f00da448c12390b70d1e19b45624017802e2e4c1908a250656005c58f832f0556023c03693a522450cae336835e86432634036814115c20c8434689d316fd0c8603688610fde43f400a401780e60aac00a86e3011e1b9c18b80170d260c7e33e832a85f73dcc35294a88557023c03c8b1b172e0aac3988b4d05f6023c3988079172e2c6c5a683af00da3acc56e866d002a0c5c18f42ab811e01e45c78b1b00da0aac024858d002a2e0c197849515ba0c849c18b8886430e9c03c808f009215d4036928128560c845bd8a210d1a4d2a155c08f00f22c6c5cb8b4d05560bee8bd8b7b0d1a003a155c079172e2c6c5a683af171e01b47598add002a0c5c18f84fd17ce3b4a0d7c6370be901e603c815d8c6e04c69b783a30cda0262082c6950dc22282078d36f035d01e603c80f1062601b400a866b007903c603c83c90c6e2b8434a80150bb20c8c335944d075a0ebc55b891902ba0cd404786eb002a31e4a5682631a6231ac09880f105460aac31981050be6479c0a28039085e2b5a155c08f0e1618ac8a7914d00ba0aac7028cc902f23e92155c08f00da0bec34084e709b612dc1b18ad5134e2b6a078c08f295a0cd47fd868929560e5c07483a501e1057619a808f0dd60f2c7658fa70c5e573c09a94ad04c6453427083312cc20e7c2d8939b25ba05720f1c6952a7d01e61b2808f009200542c6808f009218dc335832715c2078c34a837b0e1601cc12a8611075a01e41558f7083c7023c02485750e6201b45708ad70d2a05146a18adb07ce51ec9bf841915b2030c4f9821113ae078c56a43e7811e1cc441c883d0e961f746918ad527ca0d845f54365958a2d4434b8014864b0cb4a764271842e4432047c08f04e20c94177836511050db66ab91891a150d960369398835309240d44325811e09c49b7832515c21b6c1b282470f5e0c343658ad70ca642fc56c4365811e0c941388ae10db60054177888d0fee220c3ea833f065a02ac562868b2242094c2024325811e09c417788830faa0afe0268287a6de0f9c19f4271857e023c039867504e2023c88682470f5e1dac8148ad684e31a3c0369388801f1d44007408f850e288c336827106da2b7c192828714460d941388b4f00da1c6c75990250fba0eb4147808f067d0c9612482be850f0c94143876b15bd0c9621d828715be2c7419a8435130a01b4123824d23e62e1494993cc850f10d41388b4f00da0c4c00a828723e632d45c28b7d08523d9c1388b4f06260c9221dc271169e1f5c5cc4435886a1a3c56f427184e22b7c347806d10fa1f2421d843d163910ee1388adf13a20a3c779801484e309c4511843b170a051c0368435015654c458e443b84e2288c03694bb163a10d45ee427198ba2e441b2806d015619b458e8adf04e22df41a58b8b17320facb1586e3108e424c794843a887b09a415f443ba8be4bb45c24435930a1a344e98b7c8863168c5cb4413a72250f404b42ab8c5e573c34082aa880b0eb407e43198de650c433f83188807174c287859887f30cec97743efa74616ac5f843e7865a0f964e980c884b74edc12d952284e31a3413843e1a68e00521efcda5243618b21edd14d03a90f6634682d68797432431743b7865a03f21c6c2ef16850dce9b7857886e32ad42c1906686b30a6c9de868884974b2c6ed84d3075e0cbc3fb87dd0e9e0f341e7945f210a04040f3824a86a319dca7f43158d2209a2183d4e11b26450a16fc335019107d611f83352da20bb45f641f392be015c0f98b5f03ea0adc5b082df00360bb412683350a950b7e1a881f485831c1c3848d00856f07cc5af81f512be124a0facac900ae07d45b082ef06ce220c44487c50e9629cc1608d5683eb015c0f98b5f0cfa257c5648b630e2a1a3c37783350c5e18b4ae781352532020c8a6865d2c261a4c9708d170e3e1cbc1cb946300260eb42478b5a83e707cc34a8b6283e72d8c0f98ac90d2e29ca0f9c057066a07cc5b086eb12be0c1a0f9cb6300ae0d1c4ad82ef113622241d6874b066a07cc9548ac883e749640f9868f03ea539c16f8315098a0adc1db405780ae2d7c5a4835916a61a345b1871526ca2afa1b7c5031ed50d6602b8b5f06a22b245858e5f14e50d464af89d286532c2c197805716be1bcc1944331874a394a02bc33116c22c2c5a4867300ae2b241988b6116161b7c5a486730dee220c3ea92a6869319f4373925086632d8c38a8a730cfa1b9c5a4895f0c5a04d4195840f0cc256c490d8013053a274c564432b9f321972194ca730c6e2d8433f90ff11061f54894833e863f2c6c5108b83171e405c5a6431da3764a1431a4319826a4532186d3f700350156379805504690c2e7198c391a690c1e1d1829b240a097c4e9946327350bc63478aea85df52ec1b386fb224e3a5a176c24f1fca006a15bc7e9056d0b9e123868f05b30d9c16b41a986ce127c24c86930f8e06a216bcc610d7e1b1c887400f801e0c2a042c00f010900ee007803a81a3003c06842cd801e59fa125c00f04950b1e00787368577003c8dc42b7801e1db2149c00f21e5))))) (q (q (q (ReplayFast.packedGroup 6 0x1c01391cf015618248488bcd16720e4c27b86e3052a3082013c057008219b457c953300ae19b457c8b69062618ac21689bd084a0cc41d6868f016a52a43278b390d26009a020c0b500ae19b457c95330d1e1c549ce8041154d041602b866d15f21a3c08280b483574f9402b418b89e200520acc3af0fa61f5480987ef256e376a041c1a307b1015e00a8057037e020c0c58b69041e04fc0ac8247232a0d120acc083037e062c02b8b69041e04fc0ac8d3b17521a34a6481b101421dac57c418b80ae04fc0ac85890caa085c9a8415980ae328404181c1083205642c480b525b6220c41a930903e6083c05a92db111a1fdc1e783ad05ee2cac441878f2c4a06ac0d882b1030a501457641598382106402b8ca1037e020c5b481591776083c9bd81b926120cbc199877d107a05fc3cb81ab03d20ddc0c541c180ae32840df808303822da40ac8bbb041e06e43be903a8383162402b8ca10caa070202bc1bf147a162402b85051b2a28ba02bc057037e28f432a85890df2220c3ea911f1d2a04e482d938f140906fe02b8d4303b607ac51d8083142206fc1be89e7054e0c5c0a98505145e02d42bf86951c02591472041eb837e015c3978d1683b7015c0f5872f03f642640ed41fb80ae447c0f5c153027e06fc02b872f03d62a642bf8bfd0b4a1a3c3468a55023a2a3a0f5c153027e06fc02b872f010601f40f5857f03e6083ca3983170cee1fbc2f187d517360d1408e824915d907ae62890e3010e02243e78ead1236007c06b961a837f163c02b40a3a9f6098204bc58503d5015e05a8715037e025c02b80830fae29d424a8acb01e2020c4b18492812f06fc04b8083161a2cd453390fd0fde1fcc3ea88350e96028c5958147035b0d1490392e8814706b400a83511579015e0df80970106028c02b8b0d166a2ce4a1f90fd0cea2cac3f78c730faa1a3c0d68abc80af028c0df8097049a020c02b81fb16c9015e33a8083287e07ec1388056849b028c04181bf16d22f34109831721fa0c1c80b87ef15f22eec11bc7d50359028e0df80970106028c5b48b0d16ca50fc02b8227834609c2051c0b514ce2a9c55183af0e2a084c05193b883f71b7c26187f1062e56a405a41bf8106284404b8a051472279c05a8715120a07ec123876b13f1025e05a8715012e28e40df8e5d13f2279c0fdc29d002906fe1d680970106284405a8715037e3acc4fc41bf91a606fa04bc083066a07ec04b896307ca2b2a04bc1fb012e2bdc4da81be812f0cd404b96d107c9025e1098227012e0f42113c083024107ee0fd80b4812f1fd442f809683f71c54347886110b21fbc04182371b5e025c5b241bf866a0f920a8c1b910b1023e8fc81ee810702ac041808f1672054457c868f154e53848498cc10169054605a8083011e05445d4868d16720cbc51e87151982424c0fd814717760cfc123916b037d07ee041808f02a22ea434687152a622ce20a8c083011e26f44e9408f816a1b6c38a808f02a219d45478a6709864c1a047c08f039b4dbc4e941c1a1d64d4204bc0970029068e339801482a3006c12391310d1a4434591408f82a21a3c04780b50db61c544308883002a19cc925857d136e2caa0a8c08f2a5e2bb2047c0b5011e005436d87150ce609c459a8abd0b06547a047c0150ce6023c1388a04811f02d40a88abd246e1a3c33987150036023c59141518ce609c2047c24709e2068a041c0490b1e005402485750b1a02d40418a39166a004c6509587065e1f643ed90f710d620ec20c852b0d922a8c8e18677011e2f2a041c0b50092163400a80490aea07040418a05145e561c1978145037208143ed8867083220ec29591c30d92054451d41c193ce00540248575012e104c42c81b916550546338808f8d2a190a041cca106121df43ea81b9271e2caa03cc493026101ce01980211d7901b61a087d30faa404c3f78e450e51005e22f8015811e005c156808302a2023c00b8079169a00545c181c1075a0ebc58d814501762884107806d1cba2b72036c079011e005c05d8a2100da0acc0d880732991070603c8b4d002e023c0e080bb14410706036820f00e647aa00ac08f0dd2023c00b872f0b2259ec33285c500f226040368015062e0c9c0e08add0d1a07345bd4151802e01e404795b10cfa2e5a041c0172182023a039c0790d1e01ca00bc08f002e020c28a94ac8107054400b8079011e020c5c78b8317120b84a9a883510b20d845cb82271699020e00b808f224607ec1269299011e448c68686eb0cfa470c00a8c7906464dd4af980830d9d09360479123002e34340fd8a0d0e3e19f4126928f066a440a0fdc08f03f6345c38f871d002e005489191172386018433e8d0d0dd653ec98a8285275249849b6808304c239ac2ec83230a190a1619b8ec7251e128a0fdc08f2246005c8e180610cfa343437581fb1d8e0d541d183df251e42520fdc061269e09947b0415183f60a1414b808f002e170cafd91c3224619f45818150850b19b40fdc297011e005c0fd801506f601b40a982291436287c8e191230cfa4fe41238dd3050a3c0c35692311b990a5e047801703f600541bd8079171e2e0c5a682e1042a06e4a3a41fb802e023c1b0808f002e07ec8e19123141a018438e95fb1606549c14b41fb80f22e3c5c18b4d002a07ec510814500f201b41a6866d15b907ee03c806d0282) (q (ReplayFast.packedGroup 6 0x162400a40f3a5563db436f80e596662e1c59440d194be0b4452540b58db61b7c58840a98b0619cc34783132abd025e2ea8ff7291239c49728375076a0eccb2184f9059a0aec40e90ed23ae4b9c2cd851308f90196375870e80b7103c7cc40579f8209f46674027802a140c90d93788017019400580d116ce016c5868027012e4ce40548a74804f015c013870b012f019400580d116ce016c5868015038629d202bc06500b60df402b9369004d015e00a80650016009c0688b670cd2025c5b2858509ee015c38e871f016a1a540728a7525164a82072c7071ffe3842068c0150016019404b8b650b0a009c0688d171b06448c88b8a750cee01f416040d1804e015c02d80650016025c00a8b6509ee03442c693e500fd03462c6867d0dce1c7438f8709026a448c8e186a703ba305423f938b2309025e013806500b64c82032c065002a03cc20d80e5004e01242ba80d1012e2952068c065002a03cc20d80d081e7039401380490b1a016c00a8b2b15da0cbc0798a9881cb009c024858d00ca015c1d4805b002a056420c841b1656470c54c80e502422ee20acc0270092163403284910aea016c00a807f01a22a64552947b10721d2c55f80b4824302a438581c281a3005403e806501a213bc01380490aea1a3433b8477101e204c40f8879283e126a068c0d1004e01242c680650aea016c00a8b3500260cbc0a2841b26f503ce03e81a681a30ab4013409780b600540a282051e360cbc9824065804e01242c7806480f738cc00a406580f6015c013873127ca2e6c5d28049002a140c4bf8145012e1c2c54780650cee38e49e48cfc812f016c59180270e62015c1d48a0d174e06bc547407b8506009a02dc02706c2016a032d3490029016e005805b16ce00540138a750ce201f4032809716ca161403d82b7028a13dc0dc877d101e21640c0847708ea17dc0ad84190866174c3f5862c80f7002c4b1802700f6015a04bc0970016258c9214097804e1cbc02b85c9001629d400a807d00b60adc0a2857f0b1e3ab447e841d18a10196005802700ca350c5b24065816a002c0328a7480f7063ca74406580161c5400a8057053a06aa02dc0270016016c15b801514ea19dc33e86eb00f5016e0058027002a29d433b867d0dd6015c96e967b0a063f845b28c1b00fa0a7467e8acb00830eac032400b80820a9407985ef012e016c00580570b9a03cc05a80272b2639fa005c097001603cc02080b50e2a009c33e92dd056a2c8a005c0f30bde02d40138057024203440054121812e03cc10a8041016a2cdc34a806f020319a400a40f3808202d40138057012e03cc2e68101166a1cbc2c880151a2e2cdc09086950cd221c4037901304165854897410180ae03cc2e68041016a009c080816d0e5e16440ac8d7682db06d45e54101816a0104013867d22522d02079c0f30202430401340f38202025c02080b501e62ee40da8b2a8203025c05a800b166903ce04b804101e6092453380270e5e015c2e48101016903ce013872f00ae17240a28097008202d41a287d90e9600540798121966e1a3c33481e2813f161400a4041804e015c020872f0846009c020872f00ae172404b80b5157a027c5768101ab0e03ce2c78158813f009c39780570b22027a068d58b1cfd002e00583af0e2a39fc10a90ab23d61fc43f687e120264bdc965816d0d46018a005c3af1362004cac381450fa61f5400590130fde4b2c6ed83cd079e0bac0f384d30202034202dc3c9016a1c5402d868f1d664f74ac293c480b72af4576805b15ed025e1e480270352025c00a80b50e2a06c4090832314aa01f433b81bf15da15fc64081fd01e62b920dfc925248506c604b80272cb6015a04bc1a90083010400a8af70792048404b41a9835202d438a81cf0362009c3758057074a5b4c19a894f072e18b43178191054625c20d8c68f062602d401386650cfa00540d883ad004e005433e8665016a1c5402b8263295a527438393e51fc24c420d8c68f062655e432784f70d2a2f2a0d4c027016a1c5400a81a90cca19f40d88aa50d2a50020d8c313049201f414687b30f721f1443d836c835356c4013410582ee182a065c249061e38c2013c0cb004e04140d48a6714ea1b7c26388a7016a0d5c7b192cb04961aa46db41a9804e041406581a9161a59d444187d50196015ca7081ab8cda2b2a0d4c0b5004e19d40828057224e220c44487c50e9606a43368abd04920b2a0d4c3171a2a009a082c0570cda009c177888d0fee22243db88830faa0d9c065805702424dbc0d48acb14aa51cc1e683ad020a29541a28175051906a601382ef111a1fdc065812103520f341d681ab00ad06a60658027035229d20d5d36f05de22243a588830f8a0d9c1658105848e0c34365833081974dbc0208027019629540558abd1c52091c317830d21de1b2c99c85ab13963d82065c027002a02d43398d1a804f009c020c66d00ad009e57c80271752005427893bf154e19dc144402780ae19b457c80b5137a009c3198ed7048e06ac0208b690e6a032c0778b41167103be1d283351cee0e5c4a782a1031a03ba020c057074a009c3168665002a19b457c868f239e02ac5e68b3909ee2a9c18888ef29c1009e00a80270cee2a9a013c057085a26f42128331075a009c082863e804f015c21689bd084a0cc41d683a5002a19b457c868f016a) (ReplayFast.packedGroup 6 0x69e15083ec834b1404003936f034a5a6c13386510cbe13fa0d2d36f1ced063e379801900e2069404794fb26de18ac0c783370bb607bc919418fa6de171c047862b1f4653ec0d386ef0dae152c11d96690d0a19240c7956d18461b440d1c3d3070d063e07984ff02ca575c368408f8b8e53ec377936f0c5a04d481382611eea425448b95cf04ca392c9a78e6b094a157461192fb070d01c69b78019002a0bbc441884129f61bbc1b383470c6e01c4317862d026a063c2c4808f204e09847ba9095122e194cae7914d045e09949a7850f1cd6002c23c8eab1f023dbc2cf82e322cd023e377802724c20d541ef4071803245fc047801b00e2014c3158019283a52ec28180f30de6164a038c08f003600640fa803500e20f6a047c01929f6068c176808f0c9208fca7d936f00724b1c0f78f8e811f023c34141a78c9609943c441a38032015400c86f301a302ac1c34035a1921b2a00fc033003e00d413540a988b20052038d3752192194a036c06d002a160c0d180d114ba02a453e80ab00e2091c83341a380da1dac123866d01a21bcc00a83712976069a068c0d10586002c00a87e300d903460d59409002a01b42c181a301a2449a0d5c8e900d9069e03689ef287e2a82068c8810cc6404c987800a8107241c005406d80da52ec041806d05de221406881a7117a27bc660868f13a6276a0d3c08300da006c4f182470d1a0b62068c06d034e006c9b7834f01a1069e036936f13a603440d2d36f28621b2c18682772869034603682ef11061f5412382e7068a051c52940838106317433680d081f70e943f3920e81a301b437980d101f60e1c02a40fb866a0074379862f220608e41c3823481a30074379867f21de01b41d28335220608ec07d8ffa81071bcc04195170cda295c036801b1522091c34882d8810702ac036c0d100da020c4808a69155e1c54263930713a62a42041d1cb0036091c8b581a50106298a0d2d10d0cca0d62068c06d034a03441d091cf003650241238083152e278c5318715044e47cc54641a580da3174068ca5714d22abc36f871509863442036c0d100da06a40d281a683530b0c69b41a794de131c9838373152d06960d2936f0ed64acc12f89d30586091c8d28a631ece0fa20d2c4c706ae229c96586a5001d01b603680d194be00540388673256901b6379837f00da29bc36d801500e219cc12380d080db0c8c263806d14ba024c20f406d865e089c1d7835700da060e0a291d283030b3c0d282d48187030c00541598b66002a0a1c8d5001501b636d806d117104ee20d8014826704cc15994d682670ac48e887910f2a424c3fa834503920f42090d22d0015044e850932e81e70dac00a40e5896218a204bc57b028a42a2035c6f12baa1b5a00cc12100e201ac88b86f30706005433c80970032091c37d807d111233543db8593051a04cc62e831102a65bb4622406b802a162400a8673012e00640388247002a039424880f30742473c37d88830faa439409d81431116217c4448811002613dc2fe817508ee11d4035840108421fec08982c681e71bec0c0888281cb091c37d88830faa039407986db294a2a32079cb29266e2e8a072c2470d1a039438a80f281cb1a3488680e4812f00640388247002a19cc09080970df6220c0ac8181828a44d49a84159a21a299204bc01500e2025c33986f300320e1437d88890f6e01f4099d117048e005466a8cd9051a164c315867f07460c2c61c864919a602d63558cda812f00543398019024201c4123809703e602d4a5240978032048437d88830f8a22243a58071048e0b2c00a910d15760514099401980e2445c00a8589002a006433986fb046e220a00cc019024201c4123825a8033006403886f3085218b433f80971fc648ec1ff4097800e10a47679299012e48dc0ac40f784a219fc11e93a8803303dc03886f3002a19b400c8c5d0a06060c3158181047608f488b83832b9e1a14852892d24da49c20c1c0f700323174281936f0b9a01c4379801504ae16241c1814d02964f247198ffd0ab215342a892e10aae08f41f78b7907e215c422140198de6006439a815e830310bc12840198cda03dc0388d0f084e10bc128807126de08ec00c81d48267162487240f78852173403886f3230e3e8c1c180710852580476b866d002a4a6486480971a6a0e940dd86ae812f58048368515058901c607b800b0c6610643d780710cda4e7400a81330302221404b818315761a3c6604183812e4e743d780150c66106407b800b02660604440901311061f5403881830b12198c00941838db6006c3d786330b9e4e7462e832925960ebc6ed86932582174c341820b094a12ac31294b90095025e9ce87af002a18cc20c80f7001604cc00d80710cda025c8028183166506068938c6f0ded04ce2be874d1bb103de00d834b00e1025e38b834b001501c600d939d26de18cc31787af061a106421280710e2a1c5c38c86bf00161bdca4381331106222434980f70e96544c35b4071802a162400d936f0c5e0c343d78633084a16ac0c0800b13a64e7420c86fb11062204445888d106a2104809885f0fee01c46718e9f15762bd404b865900263ea40f9418192120964a4382a317de5bda099c90904b2521c14c864700722fbc5f88133252905b62e0800a812f2aec48f8af5012e3cda0acc015070634d40c388b48243))) (q (ReplayFast.packedGroup 6 0x13c03881d710064f0404e8399000e47d48de8ed71e8e45cc2b5409da6de16ac2128ed680e30e94391804f01d651541f183991cc21b5436991bd23421a0a027c0eb01b6515433683a50906137426f93c107c60e647308e98800b5154336825d074a0fe400e936f07ba0764401804f2626001406b80b1020e4d04208840d01e601c41cc839d07a61a047b0956d04fa09043d0800100521904a108e8680e30e94336936f04ba0f740ec8803009e4c4c002801d01624d0420880d705c6075ca2a90e11d3100161d283f9000a030407f833d016d013e1d2866d26de09741ee880303ae076400e807105c6035c1e08f2301820cc419e804e80e309741d2936f07ba075c40183f900e21f34344838f0dae1bb46164071874a4dbc12e83dd03b2075c40180710216035c1fc839907e60cf439e83f1185901c6336936f018203fc19e85ab009f30b41558154803b0b04027809d01a6037406f80e1003a0b8462e88ec809f0e94160872300e2317416783f9058a013c36a82c307320e7401c82f9262d013e1d282c1058a0fe4336800b05b2181c30782d703b2075c401804f01821f0401c95af024a26241ae42cf85820b3c1db4071874a0b04391825d00e20b5417084e70d0509761d282a12d6a0e6a038c2c1058a0e941fc83df03b2075c40187c10b5600e41ce8071024a145c10381072142154c12e835c87bf1cd41eec21907b90b1616282d105b10f6e97187e70c650f66212842d0f810f2e126935e87730bb4a5043b7856a002a165c2b50596002a166c9970d690b2e16582cd11d90dce281826b06e63f12170c19505820b821dad2110d8a3c021d9c2b727950eae15b880c8143096c9c7909307560284a98871503a90eae66081c0873f1a3c0ea438d988a0cdc7054387828e069a142c285044d095e6488c5d055a095a1c2c1e3049203c21bbc13f042d0dd674481691de10dce7e585971d810dc61908e5686d74eec0ee4367ab5e4b3c285436382020b9c535412d8b8a0d9c8628cd906c63f3c195935d02f23f04306861d1c2a135c205906d183e3f4c29b9163025a06cc7e381590b2e3b0a1b1d0c519b20d8c86743679f9a0d9c66c82f125350d9e7e6808b021e162c7e786211d1a0d3c2b18fc086cb0ccc7e643638a7a05d470a4315827606d40f581e30e2a0c521afc2b502b10d5e0b682d705c10056225801486ab115400a435189da00521a7c45300290d2e27d8014866f114400a433388ae0052195c45b00290ca62318014864f11bc00a432188ba005218cc467002901f603e8014861b19c400a430b889e0052184c46900290c1e2bf8014860313dc00a42fd889a005217bc46500290bc6236801485df11c400a42ed8aee0052173c67700290b8e2ca85ec801716d400542e18b6e002a16cc5b900150b5e244800a85ab122c0054197832e002a168c48d00150b3e2f0800a859b17a400542cb8bd6002a163c5df001506560ca800a858b148c00542c38a4a002a160c5c300150aee2df800a856f16f400542b58a3a002a03cd36f00f1090617e824083db10540f640ff874203fa159d36f07c903e69b780f885631bb434342ab8a324272153c15317f1077e9b78ebc80db174c03640198032077a14eceed0e163c220f0c1e100290a662048014852f054c21f8e08852313bc00a4133842604ca00cc0192d3d074600c81d0850b006482941df8032077a0d0c01903410a0e00c88e084fb006431f427980321ce2138c019209909b600c91b084d7006469c425b8032503212cc0192469095e00c8a34849b0064266424b80325bd211fc019174108e600c8b26846f0064574423580322d5a117c019175d089e00c89ec842f006451542058032290a0fdc01913f907d600c8b0e83d7006459841e980322ab20f3c0191569078e00c8af283bb006457f41db80322b420eac019160d073e00c89308393006459e41c380322dd20e0c019176d06fe00c8bd8837700645a241b580322f220d8c019158106ae00c8a16834f006452441a580322a520d1c01914b5064e00c8a7a831f0064536413780322822078c019153d01c60c9800a806b0c5c588401baca609b4716968e8033006c1d280190de619b401a83190cfe3fec34281350602231200dc01901e2006a036c5d50105006e0c781370db61c54038806d0cea00641c688890e96220c3e2801b048e0db488688bb01562ae209bc06d0cea068c09b801b05e2091c16b41a380da19d400c838d11121d2c44187d50f8a50c4123836d13fe471457a413780321bcc8c3407180da19d400c838d111a1fdc444874b11061f543e286f328620ee4123836d026e024c5698b0500e20f3419f8ac3075a0eda09bc06d0cea00641c688830f8a22243a59431048e0db444687f7026e1a340c78a2d231a27d20c7c01912121bcc00c9431253219fc18c8ec72b9e1a147fd96b301d2189a09bcf4300d903461888317159d01c63378255228a43fa02cd36f01b203a40d340558dae481412f95eb0746097c14d946280331bcc9b780190dde53ec02c801b00e25b6cb0386d71a9a4bc4068805480e3006402c832d05de220c3ea94270035016600c80710de6063c010842d061a0164123822d011e0cb477482ee811f023c00385c70dde4dbc36b81ab034a0a440d8813704f2308c0d1969a826f30e49b781370d0906c634e8267251906ae280816509fe) (q (ReplayFast.packedGroup 6 0x1f4c3ed825b202620ec7d480832b8e4dfa041c08305ae4be2060c71707561c6438a809103aa00b40da81e70492504c1da4091805a09c4141868f050a09a438a804e811f08fc0a38216809f0e1c0da402d805a52ec1c1804e80e3313c71a82ef1c7101766278e39064238aa027c02d009e017488f930104d6140c7e68e0f00e211fc66981790642049c7e440718f9e438c016805d223e4c0413585031c1e302c0278fcd29763bc40b481771d123f246d385550ab23b040e981431f963ef40e883770b2e0c2c4dc404f805a52ec1c1802d00ba013c28a8547085e4b5c88f930104d6140ca5d80871c1e11fc669956d02ea04bc8e6404f805a017488f930104d6140ca5d804f0c56151488b838308fe156402c404f8cca01c4027863280e300b402e82bb0e2e447c980826b00e208dc14481a480e3017498085cd018d013e048866500e21064016805d05761c5c88f930104d61a34047804f26220c14509408f811e0aea048c02d00ba0aec2e6911f2602085c102808f8e2e0242038c63300ba173498080c72761017604792dd018a01748f1802d0a2a3c9a02ec08f005a031402e85150cda01c2047c0e7018a061c01680c500ba023ca5d85150cda0e8c8f180c107064ea413e867f020218b429e812d01c1031669d80e7005a52ec28a80c51a1e3a540a7838302524ea413e867f01a5031601680cb018a038429e863281cf00b400240e18a0609ac06fce891f9205cc0b88cd322163bc2069c1010259032e69d802d01a65b6c0cf80cb29760494319853d01a61bb438f802d01be06f487092490b520e2c0a18d1f06e5037e95d923b01a700b487740cb811e18cc214842f018352ec8ec81251b4e43840a780d701810316a5d802d0705030633693c0811f14fc319808f00ba049429d853f0a2a4ff2047c02d0a7614fc31686330b960aec2e285150cfe1bb468482b10ada42845bc8d1f088e0da406e808e816f00cc19d9081047607fcb31409d836209240c7408f85c60aec429402d805a1ba42c694bb0a2a023c06285a927f640f421380eb21c2587a047c58d009252ec1be8438805b1ba42c680492976345c33e81230e3e1cbc1fd93d90c5a18bc0168c0680e303dc96e40599f6a334c19b8fbc80ab0c04741404f86d608ba00ec0552a861daa004c68d0469001e09d83b8800b001c347800700e2317404e85cf000a002402c801d009e1c5c9b7808f060202da04ec07118ba016400e8009009e144438b80070cda096c13580b705da02749b181c1062a079a05bc1c9092a07a204ec71705da0712047c1850e2e49f423c86890d060a8c1ca869326be199408081350a9609f2038c0710326007438b800700e21a3c02c826903e901c6003868f00b2007438b8007074a1c6c3ee8071031e0c9406540718cda096475a81e7000e01640dd866d073e007438b826880b3001c347801d0e2e0cd41d2807107320eb4003866d28aa0e74147805904b240d202cc7170d1e21f43e4805880e319b40558259030a0074004804f0e2e001c03881930d1e00f493e8665050101c6004804f013a001a02ccef303250026336936f074a01c40048429230e34ec76b90c900b20f7476a86ae801319b40388c5d0b9a001400e819126de173428a80e724ea0022038c07102be48dc39a407182be1cd488f815f0e6a4dbc0a5814d003a00242138d0e805700cc01b800980720a8c342868909c24d02003c66d018208dc1d2802b011e30e47cb902b0c3617240e7807101a616ac0048007016e4f34077901b016242ec9978380816f19b405b81db00560e9412c83ad079a1fbc3ea85c90362037c9c78139181d023e05b866d00560e940608237064609640ed85c9039e075406980e10b560cd41ed81b106fe0e4404740e18cda00ac1d281a3016e01c419185c90012038406b818d078a03ec1ed837f00b6413c64f40e18cda030411b802b074a02dc00385c9039e037c1e193cd09fe3e5c10d80ef2036188405888ad03bd037e02c83c6801319b405b81d5064609640ed800903620dfc047c3af1f05002633680c1046e00ac05b80d300e217240e780fd04ca0f64004808f0979034e864916880e319b41d280b703aa076c12c81a304fa51345ca83ad00e206c2060c66d016e076c34680c10362003c0ea40c1866a1a3433680b703b6068c18b802b0b920e949e6850f03aa1c5400e88930e3640d484d87f7075a0f441cc83970416061415185a103364e7475440b798ba00ae015866d06020772015c66d03ba00740ea85d5005602dc0f180c1046e173c0028185265a210442c95c70bed030633681d5003a02dc0f181dd2b8e175409d954a816f007433681a30056173405581dd016e00140ea818d0322175428a8383048610ac03e81df19ae139c17140b7805619b405581dd00b607542ea824d04b607740d182e70a060e0c63c809f297e4642015c7350cda07540ed81dd27ca00742ea80c100561cac0d8402b8cda073c9f280c1003a057c027851103aa1c5419a80b70d2600ac23c86890546440c33283ca816f4f9405b80c18cda096a05bc01d02be013c288866d03aa236c015c1dd0baa00aa04ec3a5003a0cd438b82a906263acc42383ad07320e5c0c2828f253e11e434186930a5101c619a839726b603f2027c0f105ce19b40f18311003a1c5c01e401d832a0072002d4550cda0e94391800501b6) (ReplayFast.packedGroup 6 0xec016843f278e0a9c2c792110d1e502452b8a5d13b6101c04140e3800a229442c803b005a10fc0248575074e163c0718aaf00aa27ba071c005007600b40a980970e621a547cd8e17075a0fd41fb9071208d02be6a18004812f4c74002406980fa311201dc03b01c603bc0348301012e001401d8219043e00b439893e528b2199402480e301de01a42ea857501a6082c972885d0e96217c1f5885720260d841d480af13f60c141fa83ad10ee4c7459740af95c603e45cf4069800a00ec111802d0092038c38b873106c24f942ba801301e2338c034883d1076062c3ee82a902062c949998ae7048e02ba078c0050076088c01680130e620d849f283a902762c9498e8bad035e2a42034c0050e6200ec11193e500d200b4078804881df0014398803b04464f94034802d009203bc0099521143203c60818fb517ca383a077c005007600b402480e30e2e1cc4a2c866527ca082c2ba83010bfa216442e885f106a1d2c154953517462bd434682cc81c7087c11183a90582065416583bf05420e6a067c4f316ed01a6002803b04461cc48168502807700141d4873107fa03f401d82c9019e140c002803b07521cc41fe80fd059201a4067c3a9005a3b82034c00507521cc41fe80fd007646ec03483e119a63bc40b78e89000a012439894590c5603fa034c00507521cc41fe80fd00760b248dd802d00925164b06862b058201f403d85510ab2347c8c28be903224c5201dc00501fa0ea439883f7005a0124083803b21062f94071820324e6059a01dc005020e56fc398802d28b2199402483a907fa033c07e850307ee0bcc0ce83c900f615442ac8123267a03c443492b900760f84077403b800201a428182750bae1e8403e82eb191200ec3004123800a0124281807b0ab2038a067c0cf020f001439883a907ee0ff407e90d905e6012498e863317ca074c1c98ffa81ff156403d40fd841a001207dc2ad000903de62283331c1503d68508fae81e300b4aa640ef800a34ac73a870b19fa05bc75340eb98760c2428d40c9800a01242c78503095a0322071c0050e62461403b80e281cf01f41738cfc81c3445c93340d38602515a065c07d05ce3152064d45b0009031ea7c850281830c241858cee81573fd419b8cfc81430284667808f8142023c7e0409587460e942a14091a8e60f3c55783ad075e39745344043828a06e4021408f864e3ef202bc00100ae1b3c91880a0809f02540f9403d997a0c647c2401983163cf2005c3010511002666a8fb7066e3efa002c02d001202ac04880c7000a006438d87dd0016004c10286d90391002e0028019012221844398009001602ac14d80c1009e0a0c14a86e3235e228403683ad011e00f4279936723ed030600c80910e361f740058341065a0aca048c0c10e2a075406486c70d8a1c5c38a80c7000a4dbc0df804f0122091c1a187db10760bb429540c98e2a06d2063c0090016031c3998717056e41ca063c00900161ccc12b8019023a427c19680c8818b0b9c11940a5a16e0292060c2a5001502960f2887d0f923c0c81282bd02920b9407a80a507761f943ad403185ae3d1c1ab401d840e0b8a00cc01d003217bc9cb4019801600743468031047e006434681c10baa19b412f821708f237d200cc00b26de00643b5800a8033093c00c4031839a002a00ec00500160734004800b26de1a3411f80c1042e0ecc09886ed003a03243b592b304be00c43e986d5065a091c324847921360abc92b85752d510026004800a80330acc00c825e81831a3411740bf86664c7c70540b9992a324c1a78c8e815b18e431e8cdb00020bfc99a40a181420c841aa8cd281430d9466c409d871a3822048c00901220f041d1819705360e6a048c0090c2e4814459405f856a4ea201ec29b24a60cec19e92b304be13841d1839b26de00f402f8197012202e40f74091817e008c9a0405f8536494c19e92b304be13841d1839b01f2598c82382d705a500f614d9253067a0e8c1cd825f01ae02b4b31801985a216aa004c02d07460a6c0e6818105be091c004801903d607cc17d81b48033002400c802d0369006638a874521260afa004c66d0a4e002406282b3065a1b4c45b837f23350026004868d039a0702004d36f0a4e19b41d1829b0d12073404c86852d7e06041ac80090c8e1a4c1238d4d003a3dcc16890931c9e08e2005c00501220064347800b005a0964136803d050a03c402f8f02807b0b9c01e401980320246055800a803300b413881d50e2a00640d092071e050066016827103f6073c005825b00320d141238633258e09dc877401983b61f543f7825907a9002e0168091001607ec0f181b103aa076c36c800f075e0f5a005c091005a1a3c06280c10032027402781bb299254c438b82b5056e0b1c0ac82d70016028486e409d805a02443478cc12126031c141809d0689031e3478cc1212600b4007824b271d030634780c1018b069c09b800f0355006600c8715037d030606080c50e2a070c0da8313202d031634795310282092a060c1bb03ea1c540a040918182024401680c70d1e0aa441d80c51e06091c31984190a5e0e12062c0c1018e1a3c3a29093012203149c781ba818b0eac06380c501820244347889320263c0c1238633013a106411381e90dc636240418278818f068c062c0c1012200b41a681e3036207549c795310dc6)))) (q (q (ReplayFast.packedGroup 6 0x54044855900b201447078cd3011e032477881f71a86583c9f88437183a3e2c016807d0c56499c0c140c98112334c0bd81751cea3f24707805101fd030e00a808919a608a40a98ef102ea383a044c00521c635ec3e78ef127924fe488b808900ee383c7da8f2f01b23e2c0bb837506363f245f985590aaa1d7c1a386eb1f7a3f2c2a791070f521004267844105ba18dc3e88000814b01f41738cd8810700142ba81e10cca1c2c14e8c95066e3baa03fc07f000f0054061800701062abc53e80a5039a2a5a061c005002a1ba40038147033a149c53e8083155e29740498323028222dc5fb4007800e27bc061866d01062abc52e868f2b09030e00286e912221c5c1d28195058a0fe41ed88ca800f030c00389ee818700540a3872101062abc53e82ed014a2a5c0b6871726fe04cc41e8a5d0fba0ef2052c2ed02760a4498490a725b1001e0418aaf0b9e0b0454b868d000d020e03f8005002a020c54b813b0e5e025c68b8ab30202062c3468a7d013211e424d882510f2403452e81a911310266002872f1a2e1a0c6578f47266a3a8204bc58f0009020e002858f002a00143978a7d0106083c9f289ee81070054002809714ba1a3c049872f1a2e2acc0808a7d0b8e469c1e8806f09d21fbc349861f0106210434185d3085211e416b92571541025e002872f0239020e2e3822d096a438c49680f280ff00b45504079862e0b9c8d3406b8026040c183937a80ab00b4018c00500aa0674009806b00f21064a90813b0cda2c048e1807f0e2e0654018407f802a2dbc189871b1d661fdc6d790eb014901e602a806b09aa004a035c68f0cda2c0202aca45005a011c0a3806b090a481c02a406b8d1e1a3458081cd1761015600a80550e96051c24283b52a42005c17b86bd039a54f202ac1470fb220e40d6401985ce1a3400c404f80fa519ca394049800a01f40658c450e163142023c015000a012402a834703e60c5c173804f0cfa011c03c858f1a8601ac0c5834b06a201fca3987ef0fe21f543bf87b518f201f4145828d04a60ba4123808317460ec4b5b813f052605f2041c015000a13a4397867d19fe171c8b4889120960394b6181fd069e1ff203fc015041e07ca035c015000a07cc18b82e7009e19f403c8047041e001400a80411a86163c39783ad03e60c5c173804f0cfa51cc8d387ef0fe61a34420874b0d761a4c341826308f224b4118806b0abe143c84b85990b8e1c945d14079802a07cc18b80130602027c65c404f800a0054ad88013009e08a41808ee724623c42023c01500f207cc89087f30e961fbc42082e7062e054c03f86bb0d264c2c3418685125a0e4c023804f0452373491893131d5d011e002858f1a8601ac1ad81ed0712011a03fc015000a1ba427483010026163c6a18041124e0d6c1a98c2d08f61b5c23c84030ad501e600a800503e644843f9874b062e054c03c872f0b1e345c47e807f0f9e597487185e71a7d01fe002801503e60c5c03c872f0b1e345c6a182e704c601fc2748927185a24b4118806b01e605942af8f1f095241a203fc1530d761a4c9858685188e37ec2848e1a80f30054009804f04520c0477d92311db90156024805500f200543eb81f280f3001400a871505ce07cc03c80130e5e0d2459786970d2a2aec754811d0d1a2c8203cc0150e2a0b9c0f98317042643f418089a70fea2c8442f806d0bf50156599801503e60c5c72d4049802a001402481f311f2299421f820f00aa1cbc550858f2b62345c38a8665153a1a5474e94010076294a02ac015000a054c0f9820f00aa004c1148301013e2fd44b38dcd1b9e32e40a081850a061c2cb4a833904c1015600280151a863b7a024caa1002a00140f9804900261cbc2c795b11a2e199454e8695172a0b6c7b983052d2a091c30b4049802a07cc1d78347042652c474e87ed20264b2c34980050dd2001418f8a9c8083001400a812080770eb472e8a64802b001402a873101861c5c1d4902b008201fc0168083092a005403c8ae2802b001402a873101861c5c03f802d01f6004c0208495075240ac01d84f3002a01e45784015800a012400a870b06f6016c02080550e620ea481580fb0cd609541b74083800a0154024873101860ea4815803b00fe00b407d80130aea2a3454e8aa109e6454a020c00500fe00b407d8013002a015439883a920560dec59084f314ca00ec0618b2f0e2e19ac1448041157501560028055002a00b403f80fb0026012438583011d96039c064862c80ab001403f802d01f6004c00a837b009215d421f8a6513ca4e3c3ed885f00a9010600280fb002a012438585030082039a03fc145000a0054024870b0aea18bca46862c8077001400a837b005a01fa00ac0050132020c01d802d02a6025c02487310dd2163c3878013002a311403e88f913ca2a841088dc520e24c8c07183a101dd038e01d802d02a6025c00a80e3188903be002803b005a054c1088dc5009215d410e87ad23da105c7034099810600ec016843f027e0b9c12b8103119e025c153800b13ee0e9c04c40838106051401d802d02a6025c034c069002b4fe4b2e8089010e382470780db004600542248e0a8107001401d802d02a6025c0248575087e020c4f5858f155606e410888591b8a010c2fe87cf20e2038e19480f7207a0a5a041c005009215d40dc80e3000a01242ba81b9114a) (q (ReplayFast.packedGroup 6 0xeb400e80050042413c01b80330e3e0524462800f24f2055c0a580aa805701641788cbc802b00ac00a82f1069e3372015ccdf1fb20cac7ee401599c20ccc7ed4011800a008482780f2801f00dc0178021066100160028021010d0016016800500be18ca002c01101b6549c00284a518590016039862b2a4e02a406d8037002211240078033023602cc01596e5096605b4055814b0e4619940028141012a040c21f800b2dd90016002801502ee092418883010206375a055c05901ee0c0408140a980e6036c01b80110892046408580f30c5604741d194b6814f0bc41a78cce80e7004401b80a900e600b4a9340738066008400880db01b21a7c0ef405f8022036c06c869f014d00ae33680b1023a046a008c0c30021001633280b905e20ccc002401d8076057a008c139002204e40a6871f003a0fe406b80bc803b003c09c8033004205340a4871f005a0ad400e8503021a05541c0401d8272053438f802f004200ac05890bb02560e02007c109022a036c0398037015621a4007871f031200b406f84490cae00848368117021e082c31792791d8e1a24830805f08f2143c2b0920f016e23140c281b3075a167c42487f70252318c04a807f003a040a094cc6306020f3c08940ab806e036c0398449018602aa07ac30100a902ae01b80db00e641b42248db10cb901ce0878117021201cc07a8299027602ac0a640f580e6053c725803a815700b438e80f30c5e549c05584b880e7030c06d80d9022e043c079802d0d3e00bc03995268183011c51940ab81e6018409d81b70e06029e11d8684812b00b4001c09500b2000c06080ff014e030402c80ff00064f2407a80ab037503d602c803b018203fc001854d0c624c5409493cc8183030404a81a68183000c06080f5279203cc016933d20a103d602c819b000600b4b6f40c180b2000c07f8059005a066c07a40ab818202aa0ddcce71fd60c847ef40a797ca029c317414197c6305c1958c12812b000c01680590282052c07a4015802a025201ac0150069015e00a8056836b00541b341b1802a228a002c29d000902e605c800481a3005406841af802a460a032c065000902ee05d800481ab005406a41ad83fa00120d5c209000906a600a91d2834f345c00241a5802a15ca0d1c01504f5024e00a8092834311ec002419f802a15020cecea10009066e00a8d32833300549c54197802a368a0cad0750009064e00a8d9883230054697418f9b0600120c6c0150331061e00a923083074ddc0024181941a00120bec015251d05ee00a8f7a82f300549674177802a329a0b9c0152a0105c600a964482df448c002416dacae00120b5d1c3000905a600a911082bf4da40024159802a46d20a7d05700090536386800482971c1c00241498e5e00120a1c7010009050637e8004827f1bac002413b8dd2001209cc6e7000904de00a8b58826700545b64131802a07ca096c01516a9049e00a89de824b00544f84123802a0892090c0150451047600a83228227005453b4107802a29e207fc70b000903f6387800481f71c4c00240f98e220012077c0151499039e00a8ad281c7005456740cb802a2b32045c0151621020600a896c80f300545b94071802a2dba02ec7050009003e82f80048007001402e8e39043a003c715832b189e4fe4001400f802a000c02e8e390046313c03880790c563774007827f1b4637fa007c00500ba38e4016821d00fe0c1c0074071800a017433e8e388047001404580db0cfa40f2001c00500ba38e410e8e250632313c043800500e237fc02e8e39043a389418c8c4f21c6000c17e8e2b010237bc5fd802300a621a46ee8e3b04e604f434a807e80e30014712805d1c72087418c8077189d0176332805d00e2032c6ff405d8cca38ac02e830b27f23892038c0e3002a44ac6ee80e71c4a0184205936f0cca01648ff911700e215340e540e78612445c62740e38d5238ea065c005002a032c37380e30cba198417a886f00e2156400a886f22760802071c01501964dbcb27832300e20174b088551026a44cc2ac94fb07e1032e18e80151c72313c02e83091c4a368c81e4079800a087418c832b1c4a40f4715400f802a001403c800f00261cbc0f9871501c61724347902f14a65a5403e80ca81c7005400280f1008e1cbc0f980190d1e289c08e89f680f3001400780130b1e0054002800f0026039c03c80591a6617243978d170e1a187c54e8665211501e600a81f3002a001418b85c900b20b9c03c805b04160c8c071965681cf00540f9871501ce03c202dd65b000900ee00a837c801f005401d81f30e2a016c0078a6501cf0b9c79e405b80761a3c02d80e701dd016e00280150076016c347809f03e601641d782fb048e448c31786330e163f74ad781310116294c1918bb481e3011c4f240ef808e280a073c66d157500ee00a809f068e07cc10a806325aa218c3fb952d28e6005401d91d2803b17bc2ea801d002a38dc752816902d63c3c9ca8cfa81cb005493b40e38e163e82065c005002a032c661965b0645037ead88004819700142e4872f0b1e3ab2064c4e50d3d030e33e800481134cbc00286ff2141016600280c91de20164044847f01be4a240168d430186071c06580050112016423f86e901be334c7e6830902263ed2065c7050e450166002802d1a8601647e4808f860e027c0094059800a) (ReplayFast.packedGroup 6 0x5bc0b581351eea006a006c00d222e0054016801d188a008400a8001003a31140048347001e15642a8892d18ca335c6688067023e07c40b084cb0eea007c8d981a301364cd465e8c89010a336a00fc01500020024006801d02f6003c09f854d20c2007c6668347188a1564632811f0aa2335c0f881610ee6205c4968cd11e2e016200fc02d081601847ba9228801f003400f8015003a311400785031912009466684af004650e2012c0150012140c667830b0052336200fc07b0c56028200ec001001a00b400f9314801b00540048001003a31e4667800d00ca3364050871d0e3e0c2c0078503015a333464480d5095e012c01f81d8801b31e400e8009005a017400681530112009c03d400d98f200540168c45001a0086081930b0602336c39d8058801b005463c8c45005a0034012818d023a008465e40258206140c02c8145019d00369ad800d0d09008608e8c9f028a06a200ec0090a9a2cfc000401580fa005400480010ab2153409f833517bd005603a8009005a007419b8333064201640108175004a005404e805d02a6009e9f28502804b003c00480010a0612bc25284ad004a15540b2816300a2008c1af8e0d1c26598c6da402580ea00248c280892989008e00480512e1500860078075001200b40418ef70a061294256805d011246146e2855502063bd41af85d527ca432a00ec009003a15547438021001e5082010c07500120164050807b011202fa00ec075000242b400e8fc300421cec03d40218012064c776932f02ea382a00ec001215a0024016801d265e382c985817b010e0004004932f1c164254ab6931e803b01d403d8fb1003a140c00483091f82017403a802d02ea0e349f28152801f002400081f902d100060078009012e00048f791db02cd000600780090ab2025c09d802300b2028403d80c32ca255b4000812f0042059c216842501ba16aa011cbf3001d0076004807b0332020a00dc16b005a009a00bc8592a5a1ac496a400f815e003c00d801714d2021c19780c3003a18b420c806a802f006c00b80250301003e00d80af005602bc1808059010e008c00b80092cba066410a8c8900525974057801b0332021c09c801701fa53140da817306123a1400783d88047008c017c02d026100ae18082e700b259740c3809b018633643678f9104fe31b479a40238a4e008a012c0090e3a1c7c02e928b0149008e00d8017015e002418080592cba06648c2933d2a9a060402e8173036a04d43e0401b802e02bc011850300b2008400d8000804702bc00b8025004629a4555810100fe044c34a82db172a3dcc5b88a56804b02bc00b8009060201640da809b04de0094014c05d27c90096057818718f2002401281a32989009600b810106c619b40088e78804731e400b80af00124f9400d805d00ae1b3c8138197089100860c58087060216bc5d64017805a005a00ec0c325b9005e057801702420074081830100b25974066401d85ce054c70a80c300d1005e0578153024210fc0bb8dc4802b3ee47d88321199900460688a590626041a002d0fb26ea432494c8053000a00e2004c19500124ce40c7801126e60022008c00904ce098a004c15f0e3a02bc00a8011002e01640c78037005e0022008c01d21c60054070815f0e3a02bc88e802d0c66014c0088250802b4fe40ca80af003a18ac64f8021002a1c540438059095e499c00080231f1a3cc46be81a5027a01b40694023805a02bc0474021832a13a4019802105e2029c015864d016900867df864d1fa10076057818700b2057c00e8197031e009200ec19700e5005600e80af00aa061c00a401d831e01fc00e8079032a0c5c7c680211f0e24b401e90e32072008c25b843100b100861a782fd065601647c290c5197900760ca8035005203b406c807f0062017c0108059003a142a01ac02905fe5cf2014d37300fe000412a802901f604fc01a822a805300a4018c07f21c6011487a8665005a02bc93380310152024c1809673120501168f08059015e03d2014c07f2bd200a499a80c9014e0162014c07f2bd2000412a8045005202ac01ec02b207e00f2055c07f006a04fc0c180f90e3a1aac02c8037a07e00da014c001008a00a432094108153047438a80931811021e1f0850300b101ce08891bb21c6067a02fd5e921f643d2006d35b05fe003201bc4d7125a031a00bc037002e0bc466640379f6e0ca466a4033869e0ccc66a402f805e333c18c8fb0805f0bf41958ccc804b008466a832906663edc81e8fbe8043005c178834f199a40f4667401d8292057a00ac30100b10046008803720a2005409c80c3034e1c7c6d8862f24f2197411e83970e3e07fc0ac4015800a00848278037006600bc09f85db003a05347d781491b621b5c00a8e6b06f20394012401d804200dc01785db0022030c0d040158022008401b802f0bb60682008c0050042413c07995270022052467f85c7244a02ec0914011804200dc017801500e600442ed8005209e03cc00e811d00be021c315829f0489021e07680e9004200dc01785db027e01cc93c80fb05321b5c15a830305c6372a039c1390186198202fc01500be49e4b098ffa80bf00540108005209e03cc31589ca803b00540108037006600bcb088d4d018600442ed919e802b36c40618263002300840028011209e00cca93801d002a05e490481de803b))) (q (ReplayFast.packedGroup 5 0xae40ce401b803a5024007802d281201fc38a80030cca006c546818b26210076026800c801f0514183802a801b00b403f8715001e000c332800d0262294c347808c801b01fc38a800f003a0034a049582803b0074077400d8006003c03f800d004200d40a28345004e1f6c52b883b060e02649bf82d6806b1c5400ec68f2b05003e00e805b005a03c421f8307068a1f6c41d800e803b19b40168003004210fc0bb81530242023c6e74009805a0022001c0df005a00740018145026200d418b8038806b00b400e8003028a04c4081952d0fde1f5401a40398cda10fa01ac62f048e0a1a00ec02d000605140988103042a00e438a800d027e047401b801b003a1a3ca0b8a530b9e090c01a8028807300b40068003028a04c4550831701be040c10a952d0fde1f543178247067e0cd415986c7200a007201bc02d000e5bb201ac02d0aea023c0a4814c8007037c0018035005a04c42bd862d0c5e1064123956a806b000c01a802d0262023c01540358d1e1a3406581cd025900ce9e480288063083c021402980fa0b9c0d64027842a15ec014906b0372174c15a877d1ca25bba001c02d01be023c01680df0006004c0dc87ef00561a34347800d004e083c01883a302fa19b40518a2880631a343478a5712564f445739121204e18b41d6842d0661009e048947314ad000e01680030e2a085401380312a5a51cc00b81a90cda03c2018c2150fea217c18085fc804f00b406f808e802f56140dc80168007000c06f807f00aa0854016808f009d000e01680df004e04c404580710af600c409b84f30a06000a018c02d010204c4015868f0146039a015d2110d8a1b1c9be4029842a15ec0a885f8804f0d1c006400183560002012c14b0001008e0a18000804303fc000401f808e27da00ec13129b6006e1108130802b01f46288c43060e0642006c03b0001001e0a982a5001a001c00a811d0626006c03e8c791885006e152811d062603c418380971c010056003800d02a60c4c152811d02422fdc6e1834d02ed001e098800d000e005412483450fb620ec03e808f294e1b340624015800e04840a9800d02ee000409881130af606e43be817f02b6373c07f8dd3008601d401d832706e203ac04a854d081647a492e4007826200540938307000e1c5434785a4802b003412483450fb620ec0988307001f4dfc020400d8362003421f88750d2e432a006c2a5216a05bc000843f119e0a940cd803b2532030c0b58ec7219625c438a8e4b25c205340a494710205000605780008013011c51b4001802a0034000813f0012030c00785590cc10056006800128fa003e006800104ca030c006800126de) (q (ReplayFast.packedGroup 4 0x27c00180c30cca00340028301000e00bc03c81450e2a01f43c0800b01aa19b40714007801a0c5c00d8301013e000c33280070c2a018c392800e80370c0404f80030042003408e8f9f2cba00a2009c02d0025006601680c0801300b40a9400582ba0012003c07d00aa0854021866d00110016006802d000a001c0168005003e0064092814700361a540734019800a00740d7802d003e000c010811d02a600dc00c401d805a001400a801e80330c1c7004015860e01f40184005805a00140068003023a024c010801515ea051418380178066380200ac00d04921a3c00a87d9067e1b1c43e4015800619943e4874b06d900160068017005a000c0118021023a00140a2801500325b7c875401b805a000c010811d0c6e0064123830700fa001400a8d031e3a5534ade4019805a000c010811d060e01f40028015194a553494c937512f9005e006830d002e006c9f240178d2a18dc00b802d02621c5400c4017805a04c45718003061e0924010807d002e0414037401b804a000a00bc01702e201dc68140179f4a321c0d6400f862e0c049ff92d4800b000c01080051fad00360168003004a006c00693e501e1003601680030186003400e807f0e2a091c0118021028a0c1c007868f037203bc52c86330fde229434a96df002e44bc7208a570ba6) (ReplayFast.packedGroup 2 0x301860014003802f000200440044007801a001c00180c3000a0c5c00480bb003100260018021001a05141838001023a005a000c307028a001c001800d0002012402d8008800f000c061800d000a001c099801300aa051438a8015069a29043368afc800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41364 : (runProg 6 (evenMask 217) (s41364,get4 s41364 0) p41364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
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
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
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
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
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
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h46 h56 h64 h76 h84 h90 h93 h100 h107 h114 h117 h120 h127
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
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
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
  have u29 := (R u93 Z1447 93)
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
  have good : Claims4 f s41364 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,Z7849,(R u1 Z3 1)⟩,⟨(R u71 Z746 71),(R Z4954 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),Z6359,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2482,Z7124,Z2482,Z2482⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3858,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z983,(R (R Z5128 u84 84) u100 100),Z983,Z983⟩,⟨Z1899,Z6776,Z1899,Z1899⟩,⟨(R u117 Z2761 117),Z7244,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4164 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),(R Z5297 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2071,Z6879,Z2071,Z2071⟩,⟨Z3106,Z7463,Z3106,Z3106⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4496 u100 100),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5665 u100 100),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u12 Z2258 12),Z7005,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3439,Z7683,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3674,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z799,(R Z4997 u100 100),Z799,Z799⟩,⟨(R Z1737 u50 50),Z6715,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨Z2502,Z7143,Z2502,Z2502⟩⟩,⟨⟨Z267,Z3880,Z267,Z267⟩,⟨(R u117 (R u93 Z1064 93) 117),(R (R Z5156 u84 84) u127 127),(R u117 (R u93 Z1064 93) 117),(R u117 (R u93 Z1064 93) 117)⟩,⟨(R Z1949 u46 46),Z6799,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 Z2879 56),Z7276,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u1 Z392 1),Z4215,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1229 u84 84),Z5454,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6897,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3209 126),(R Z7502 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z654,Z4562,Z654,Z654⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5715,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2321,(R Z7043 u28 28),Z2321,Z2321⟩,⟨Z3489,Z7725,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z851 65),Z5037,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1791 u43 43),Z6736,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2632,Z7169,Z2632,Z2632⟩⟩,⟨⟨Z296,Z4063,Z296,Z296⟩,⟨Z1104,Z5220,Z1104,Z1104⟩,⟨(R u7 Z1981 7),Z6832,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),(R Z7357 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u12 Z453 12),Z4330,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5501,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2183 u122 122),Z6926,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3324,(R Z7578 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z686,(R Z4648 u127 127),Z686,Z686⟩,⟨(R u93 Z1582 93),Z5772,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u126 Z2382 126),Z7069,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3522,(R Z7752 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z943,(R (R Z5090 u84 84) u100 100),Z943,Z943⟩,⟨Z1830,Z6752,Z1830,Z1830⟩,⟨(R Z2663 u113 113),Z7203,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4122 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),(R (R Z5257 u100 100) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),Z6852,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3029 57),Z7437,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z519 u43 43),Z4439,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1376,Z5615,Z1376,Z1376⟩,⟨(R u107 Z2230 107),Z6964,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3376,Z7608,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4909 u84 84) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1641,(R Z5991 u28 28),Z1641,Z1641⟩,⟨Z2429,Z7092,Z2429,Z2429⟩,⟨Z3575,Z7799,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3647,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z754,Z4964,Z754,Z754⟩,⟨(R u1 Z1675 1),(R Z6495 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2487,(R Z7129 u28 28),Z2487,Z2487⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3862,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R Z994 u28 28),(R (R Z5136 u84 84) u100 100),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u117 Z1905 117),(R Z6783 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z7252 u28 28),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4182 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1184,(R Z5431 u100 100),Z1184,Z1184⟩,⟨(R Z2080 u120 120),Z6885,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3116,Z7470,Z3116,Z3116⟩⟩,⟨⟨Z621,(R (R Z4510 u100 100) u127 127),Z621,Z621⟩,⟨(R u93 Z1475 93),(R Z5682 u100 100),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u12 Z2262 12),Z7017,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3446,(R Z7691 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3689,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z807 u76 76),Z5005,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u114 Z1755 114),Z6719,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2506,Z7152,Z2506,Z2506⟩⟩,⟨⟨Z271,Z3885,Z271,Z271⟩,⟨Z1079,(R (R Z5171 u84 84) u127 127),Z1079,Z1079⟩,⟨Z1955,Z6807,Z1955,Z1955⟩,⟨(R u56 Z2885 56),Z7287,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u65 Z421 65),Z4227,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5463 u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6902,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3233 u64 64),Z7517,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z674 u46 46),Z4582,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u126 Z1542 126),Z5730,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2328,Z7048,Z2328,Z2328⟩,⟨Z3501,(R Z7734 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z875 26),(R Z5056 u127 127),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1814 u100 100),Z6740,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2645,Z7182,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z306 7),Z4079,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1114,Z5237,Z1114,Z1114⟩,⟨(R u7 Z1990 7),Z6838,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),Z7400,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u26 Z460 26),Z4343,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1358,(R Z5588 u100 100),Z1358,Z1358⟩,⟨(R Z2188 u122 122),Z6934,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3333,Z7586,Z3333,Z3333⟩⟩,⟨⟨Z691,Z4667,Z691,Z691⟩,⟨Z1606,(R Z5788 u127 127),Z1606,Z1606⟩,⟨(R u126 Z2390 126),Z7074,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3531,(R Z7759 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3787,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z964 u84 84),(R Z5095 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1834,Z6756,Z1834,Z1834⟩,⟨(R u56 Z2672 56),Z7211,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4138 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),Z5266,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,Z6859,Z2030,Z2030⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7444 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u12 Z547 12),Z4463,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1384,Z5630,Z1384,Z1384⟩,⟨(R u107 Z2236 107),(R Z6972 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3385,Z7623,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z716 7),(R Z4914 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1646,Z6059,Z1646,Z1646⟩,⟨(R u107 Z2438 107),Z7099,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3611,Z7808,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3656,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u12 Z771 12),Z4983,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u65 Z1698 65),Z6611,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2491,(R Z7133 u28 28),Z2491,Z2491⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3868,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1044 u29 29),(R Z5141 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1924,Z6787,Z1924,Z1924⟩,⟨(R u62 Z2792 62),Z7258,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4188 u84 84) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u56 Z1195 56),(R Z5442 u127 127),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u57 Z2089 57),Z6889,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3120 u122 122),Z7481,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u93 Z631 93),Z4523,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1485 93),(R Z5691 u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2280,Z7025,Z2280,Z2280⟩,⟨Z3454,(R Z7695 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z814 1),Z5014,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1760 u100 100),Z6725,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7156,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩⟩,⟨⟨Z288,Z3923,Z288,Z288⟩,⟨Z1092,(R Z5185 u84 84),Z1092,Z1092⟩,⟨Z1965,Z6813,Z1965,Z1965⟩,⟨(R u56 Z2894 56),Z7294,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u65 Z428 65),Z4248,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5471,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6910,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3303 126),(R Z7527 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4621,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1563,(R Z5737 u127 127),Z1563,Z1563⟩,⟨Z2339,Z7054,Z2339,Z2339⟩,⟨Z3508,(R Z7741 u28 28),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3754,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5062 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1822,Z6744,Z1822,Z1822⟩,⟨Z2649,(R Z7192 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z317 7),Z4091,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1125 u118 118),Z5245,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1996 7),(R Z6842 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2956 121),(R Z7413 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4363,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1365 u28 28),(R (R Z5597 u100 100) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2220 107),Z6940,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3341,(R Z7591 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z696,Z4703,Z696,Z696⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5830,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2396,Z7079,Z2396,Z2396⟩,⟨Z3547,(R Z7765 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3826,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,(R (R Z5115 u84 84) u100 100),Z969,Z969⟩,⟨Z1838,Z6760,Z1838,Z1838⟩,⟨Z2676,Z7222,Z2676,Z2676⟩⟩,⟨⟨Z334,(R (R Z4144 u84 84) u100 100),Z334,Z334⟩,⟨(R u71 Z1161 71),Z5272,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 Z2042 56),Z6865,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7448 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4474 u100 100),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1389,Z5645,Z1389,Z1389⟩,⟨(R u107 Z2240 107),Z6980,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3422,Z7632,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z723 7),Z4924,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1652,Z6083,Z1652,Z1652⟩,⟨Z2459,Z7103,Z2459,Z2459⟩,⟨Z3616,Z7823,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z787,(R Z4991 u100 100),Z787,Z787⟩,⟨Z1712,Z6679,Z1712,Z1712⟩,⟨Z2498,Z7138,Z2498,Z2498⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3876,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1056 117),(R Z5149 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1937,Z6791,Z1937,Z1937⟩,⟨(R u56 Z2834 56),Z7268,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4208 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u56 Z1202 56),(R Z5447 u100 100),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 Z2117 121),Z6893,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3181 62),(R Z7491 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u93 Z644 93),Z4547,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R u93 Z1496 93) u125 125),(R (R Z5707 u100 100) u127 127),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R Z2316 u46 46),Z7038,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3469,Z7714,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3712,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z840 65),Z5029,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1787 u43 43),Z6732,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2619,Z7165,Z2619,Z2619⟩⟩,⟨⟨Z292,Z3967,Z292,Z292⟩,⟨(R Z1100 u30 30),Z5211,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1974 u118 118),(R Z6819 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R u56 Z2902 56) u64 64),Z7303,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z440,(R Z4322 u100 100),Z440,Z440⟩,⟨(R u121 Z1277 121),Z5486,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2173,Z6919,Z2173,Z2173⟩,⟨Z3318,Z7548,Z3318,Z3318⟩⟩,⟨⟨Z682,Z4642,Z682,Z682⟩,⟨Z1578,Z5763,Z1578,Z1578⟩,⟨(R Z2346 u125 125),Z7061,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3515,(R Z7746 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z938,(R Z5068 u84 84),Z938,Z938⟩,⟨Z1826,Z6748,Z1826,Z1826⟩,⟨Z2659,Z7197,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z321 71),Z4103,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,(R Z5250 u100 100),Z1129,Z1129⟩,⟨(R u71 Z2012 71),(R Z6846 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3018,(R Z7424 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4427,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1372,(R Z5607 u127 127),Z1372,Z1372⟩,⟨(R u107 Z2224 107),Z6955,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3359,(R Z7595 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z702,(R Z4731 u127 127),Z702,Z702⟩,⟨Z1637,(R Z5852 u127 127),Z1637,Z1637⟩,⟨Z2425,Z7086,Z2425,Z2425⟩,⟨Z3568,Z7777,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3831,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z976,(R Z5122 u84 84),Z976,Z976⟩,⟨Z1871,(R Z6769 u28 28),Z1871,Z1871⟩,⟨Z2686,(R Z7238 u28 28),Z2686,Z2686⟩⟩,⟨⟨(R u7 Z338 7),(R Z4152 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),Z5290,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2048,Z6874,Z2048,Z2048⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7452 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4485 u100 100),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1393,(R Z5655 u100 100),Z1393,Z1393⟩,⟨Z2254,(R Z6995 u28 28),Z2254,Z2254⟩,⟨Z3428,(R Z7647 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z739 71),Z4929,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1656,(R Z6131 u28 28),Z1656,Z1656⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7118 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3620,Z7828,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,Z7851,(R u1 Z4 1)⟩,⟨(R u71 Z748 71),Z4956,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),(R Z6363 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2484,Z7126,Z2484,Z2484⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3859,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z986,(R (R Z5130 u84 84) u100 100),Z986,Z986⟩,⟨(R u117 Z1900 117),Z6779,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z7248 u28 28),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4170 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1177,Z5305,Z1177,Z1177⟩,⟨(R (R Z2077 u100 100) u120 120),Z6880,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3107,Z7464,Z3107,Z3107⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4506 u100 100),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5667 u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2259,Z7011,Z2259,Z2259⟩,⟨Z3441,(R Z7688 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3675,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z800,(R Z5000 u100 100),Z800,Z800⟩,⟨Z1743,Z6716,Z1743,Z1743⟩,⟨Z2503,Z7145,Z2503,Z2503⟩⟩,⟨⟨Z268,Z3881,Z268,Z268⟩,⟨(R u117 (R u93 Z1067 93) 117),(R Z5165 u84 84),(R u117 (R u93 Z1067 93) 117),(R u117 (R u93 Z1067 93) 117)⟩,⟨(R Z1950 u46 46),Z6801,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 Z2881 56),Z7283,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u1 Z398 1),Z4223,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5456,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2126 121),Z6898,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z7508,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨Z657,Z4564,Z657,Z657⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5716 u127 127),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2323,Z7044,Z2323,Z2323⟩,⟨Z3491,Z7727,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z854 65),Z5040,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1802 107),Z6737,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2635,Z7170,Z2635,Z2635⟩⟩,⟨⟨Z297,Z4071,Z297,Z297⟩,⟨Z1105,(R Z5221 u127 127),Z1105,Z1105⟩,⟨(R u7 Z1984 7),Z6834,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2941 57),(R Z7360 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),Z4331,(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5502 u127 127),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2185 u122 122),Z6928,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3326,Z7581,Z3326,Z3326⟩⟩,⟨⟨Z687,Z4654,Z687,Z687⟩,⟨(R u93 Z1590 93),(R Z5773 u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u126 Z2384 126),Z7071,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3524,(R Z7753 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3764,Z88,Z88⟩,⟨Z954,(R Z5091 u84 84),Z954,Z954⟩,⟨Z1831,Z6753,Z1831,Z1831⟩,⟨(R Z2665 u113 113),Z7204,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4123 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),Z5258,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),Z6853,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3031 57),Z7439,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u107 Z535 107),Z4440,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1377,(R Z5616 u127 127),Z1377,Z1377⟩,⟨(R u107 Z2233 107),Z6965,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3380,Z7613,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z710 7),(R Z4910 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1642,Z6011,Z1642,Z1642⟩,⟨Z2431,Z7096,Z2431,Z2431⟩,⟨Z3579,Z7800,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3649,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z758,(R Z4979 u100 100),Z758,Z758⟩,⟨(R u65 Z1689 65),(R Z6551 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2488,(R Z7130 u28 28),Z2488,Z2488⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3863,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R Z995 u28 28),(R (R (R Z5137 u84 84) u100 100) u127 127),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u117 Z1911 117),Z6784,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),(R Z7253 u28 28),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4183 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u56 Z1189 56),Z5433,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6886,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3117,Z7472,Z3117,Z3117⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4511 u100 100) u127 127),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1476 93),(R Z5685 u100 100),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u107 Z2269 107),Z7020,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3449,(R Z7692 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3690,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z809 u76 76),Z5010,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1756,(R Z6721 u28 28),Z1756,Z1756⟩,⟨(R u114 Z2602 114),Z7153,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨Z284,Z3886,Z284,Z284⟩,⟨Z1082,(R Z5173 u84 84),Z1082,Z1082⟩,⟨Z1957,(R Z6808 u28 28),Z1957,Z1957⟩,⟨(R u56 Z2888 56),Z7288,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u65 Z422 65),Z4228,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5465,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6903,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z3234 u64 64),Z7518,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4583,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),(R Z5731 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2332,Z7049,Z2332,Z2332⟩,⟨Z3503,(R Z7735 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3750,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z887 u50 50),(R Z5058 u84 84),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1819,Z6741,Z1819,Z1819⟩,⟨Z2646,Z7188,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z314 7),Z4082,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1116,Z5239,Z1116,Z1116⟩,⟨(R u7 Z1992 7),(R Z6839 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),(R Z7401 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z473,Z4350,Z473,Z473⟩,⟨Z1361,(R Z5591 u100 100),Z1361,Z1361⟩,⟨(R u107 Z2216 107),Z6935,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3335,(R Z7588 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z692,(R Z4670 u127 127),Z692,Z692⟩,⟨Z1614,Z5818,Z1614,Z1614⟩,⟨(R u126 Z2391 126),Z7075,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3533,(R Z7760 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3789,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z966 u84 84),(R Z5097 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1835,Z6757,Z1835,Z1835⟩,⟨(R u56 Z2673 56),Z7216,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4139 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R Z5267 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2033 56),Z6860,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u121 Z3048 121),(R Z7445 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4467 u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1385,(R Z5631 u127 127),Z1385,Z1385⟩,⟨(R u107 Z2237 107),Z6975,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3386,Z7625,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z719 7),(R Z4916 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1649,(R Z6063 u28 28),Z1649,Z1649⟩,⟨(R u107 Z2440 107),Z7100,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3613,Z7810,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3658,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z774,Z4984,Z774,Z774⟩,⟨(R u65 Z1700 65),Z6635,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2493,(R Z7134 u28 28),Z2493,Z2493⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3873,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1047 u29 29) u53 53),(R Z5143 u84 84),(R (R Z1047 u29 29) u53 53),(R (R Z1047 u29 29) u53 53)⟩,⟨Z1925,Z6788,Z1925,Z1925⟩,⟨Z2825,Z7261,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z367 71),Z4195,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u56 Z1197 56),(R Z5443 u100 100),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u57 Z2100 57),Z6890,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3121 u122 122),Z7483,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z632,Z4526,Z632,Z632⟩,⟨(R u93 Z1487 93),(R (R Z5692 u100 100) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2294 u76 76) u100 100),Z7027,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3455,(R Z7696 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3707,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),Z5016,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,Z6726,Z1765,Z1765⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z7158,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨Z289,(R Z3927 u100 100),Z289,Z289⟩,⟨Z1095,(R (R Z5186 u84 84) u127 127),Z1095,Z1095⟩,⟨Z1968,Z6814,Z1968,Z1968⟩,⟨(R u56 Z2897 56),Z7296,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4251 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5472 u127 127),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2164,Z6912,Z2164,Z2164⟩,⟨(R u126 Z3306 126),(R Z7528 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z679,Z4623,Z679,Z679⟩,⟨Z1571,Z5745,Z1571,Z1571⟩,⟨(R Z2342 u125 125),Z7055,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3509,(R Z7742 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z917,(R Z5063 u84 84),Z917,Z917⟩,⟨Z1823,Z6745,Z1823,Z1823⟩,⟨Z2656,Z7193,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z318 71),Z4092,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1126 u118 118),(R Z5246 u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1997 7),(R Z6843 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),Z7418,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4367 u127 127),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1368,Z5598,Z1368,Z1368⟩,⟨(R u107 Z2221 107),Z6942,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3351,(R Z7592 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z699,Z4704,Z699,Z699⟩,⟨Z1633,(R Z5831 u127 127),Z1633,Z1633⟩,⟨Z2401,Z7080,Z2401,Z2401⟩,⟨Z3563,(R Z7766 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3827,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z971,(R Z5117 u84 84),Z971,Z971⟩,⟨Z1839,Z6761,Z1839,Z1839⟩,⟨(R u56 Z2683 56),Z7223,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4147 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),Z5275,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u56 Z2044 56),Z6866,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3071,(R Z7449 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z555 12),(R Z4476 u100 100),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1390,(R Z5646 u127 127),Z1390,Z1390⟩,⟨(R u107 Z2241 107),Z6986,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3424,(R Z7633 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z725 7),(R Z4925 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1653,Z6099,Z1653,Z1653⟩,⟨Z2463,Z7104,Z2463,Z2463⟩,⟨Z3617,Z7824,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3666,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z788,(R Z4992 u100 100),Z788,Z788⟩,⟨Z1723,Z6683,Z1723,Z1723⟩,⟨Z2499,Z7140,Z2499,Z2499⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3877,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 (R u93 Z1058 93) 117),(R Z5150 u84 84),(R u117 (R u93 Z1058 93) 117),(R u117 (R u93 Z1058 93) 117)⟩,⟨(R Z1945 u46 46),Z6793,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2863 117),Z7273,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z386,Z4210,Z386,Z386⟩,⟨Z1203,(R Z5449 u100 100),Z1203,Z1203⟩,⟨(R u121 Z2119 121),Z6894,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z7494,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨Z647,(R Z4551 u127 127),Z647,Z647⟩,⟨(R (R u93 Z1497 93) u125 125),Z5709,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R Z2318 u46 46),Z7039,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3472,Z7715,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z35,Z3713,Z35,Z35⟩,⟨(R u65 Z843 65),Z5031,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,Z6733,Z1788,Z1788⟩,⟨Z2620,Z7166,Z2620,Z2620⟩⟩,⟨⟨Z293,(R Z3971 u127 127),Z293,Z293⟩,⟨(R Z1101 u30 30),Z5212,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1975 u118 118),Z6824,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7322 u28 28),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R Z4323 u100 100),(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5487 u127 127),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2175,Z6920,Z2175,Z2175⟩,⟨Z3319,Z7557,Z3319,Z3319⟩⟩,⟨⟨Z683,Z4643,Z683,Z683⟩,⟨(R Z1579 u29 29),Z5766,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2347 u125 125),Z7062,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3517,(R Z7747 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z940,(R Z5071 u84 84),Z940,Z940⟩,⟨Z1827,Z6749,Z1827,Z1827⟩,⟨(R Z2660 u113 113),Z7198,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u71 Z322 71),Z4114,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R Z5251 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),(R Z6847 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3019 57),(R Z7434 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z493,Z4429,Z493,Z493⟩,⟨Z1373,Z5609,Z1373,Z1373⟩,⟨(R u107 Z2225 107),Z6957,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3372,(R Z7596 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z703,(R Z4904 u84 84),Z703,Z703⟩,⟨Z1638,(R Z5868 u127 127),Z1638,Z1638⟩,⟨(R Z2426 u43 43),Z7088,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3569,Z7778,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3832,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z977,(R Z5125 u84 84),Z977,Z977⟩,⟨Z1893,Z6772,Z1893,Z1893⟩,⟨(R Z2690 u50 50),Z7240,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4159 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),(R Z5291 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 Z2049 56),Z6875,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7456,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4486 u100 100),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1427,(R Z5658 u100 100),Z1427,Z1427⟩,⟨(R u12 Z2255 12),(R Z6996 u28 28),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3430,(R Z7648 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z740 71),Z4930,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1657,Z6151,Z1657,Z1657⟩,⟨(R (R Z2478 u46 46) u64 64),Z7119,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3632,Z7833,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z749 71),Z4958,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),(R Z6411 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2485,Z7127,Z2485,Z2485⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3860,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z989,(R (R Z5131 u84 84) u100 100),Z989,Z989⟩,⟨Z1902,Z6780,Z1902,Z1902⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R Z7249 u28 28),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4171 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,(R Z5306 u127 127),Z1182,Z1182⟩,⟨(R Z2078 u100 100),Z6881,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3114,Z7466,Z3114,Z3114⟩⟩,⟨⟨Z599,(R Z4508 u100 100),Z599,Z599⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5670 u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u12 Z2260 12),Z7012,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3443,(R Z7689 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3677,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z805 u76 76),(R (R Z5001 u100 100) u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u114 Z1744 114),Z6717,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2504,Z7147,Z2504,Z2504⟩⟩,⟨⟨Z269,Z3882,Z269,Z269⟩,⟨Z1076,(R Z5167 u84 84),Z1076,Z1076⟩,⟨Z1951,Z6802,Z1951,Z1951⟩,⟨(R u56 Z2882 56),Z7284,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u65 Z415 65),Z4224,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5457,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),Z6899,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3231,(R Z7512 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z663,Z4570,Z663,Z663⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5725,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2325,Z7045,Z2325,Z2325⟩,⟨Z3498,Z7729,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3738,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z859 u113 113),(R Z5041 u127 127),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u107 Z1805 107),(R Z6738 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2637,Z7173,Z2637,Z2637⟩⟩,⟨⟨Z298,(R Z4074 u100 100),Z298,Z298⟩,⟨Z1108,(R Z5235 u100 100),Z1108,Z1108⟩,⟨(R u7 Z1986 7),Z6835,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2943 57),Z7370,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z4339,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5508 u127 127),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2186 u122 122),Z6932,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3327,Z7583,Z3327,Z3327⟩⟩,⟨⟨Z689,Z4655,Z689,Z689⟩,⟨(R u93 Z1591 93),Z5781,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u126 Z2386 126),(R Z7072 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3528,(R Z7754 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3784,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,(R Z5092 u84 84),Z958,Z958⟩,⟨Z1832,(R Z6754 u28 28),Z1832,Z1832⟩,⟨Z2666,Z7208,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z328 71),(R Z4130 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),Z5260,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),Z6856,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3033 57),Z7440,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u107 Z538 107),Z4443,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1379,Z5625,Z1379,Z1379⟩,⟨(R u107 Z2234 107),Z6969,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3382,Z7614,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z713 7),(R Z4911 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1643,Z6031,Z1643,Z1643⟩,⟨(R u107 Z2432 107),(R Z7097 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3606,Z7801,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u12 Z765 12),Z4980,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u65 Z1692 65),(R Z6555 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2489,(R Z7131 u28 28),Z2489,Z2489⟩⟩,⟨⟨Z194,Z3864,Z194,Z194⟩,⟨(R Z996 u28 28),(R Z5138 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u117 Z1914 117),Z6785,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7255 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4186 u84 84) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u56 Z1191 56),Z5435,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R Z2082 u100 100) u120 120),Z6887,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R Z3118 u122 122),Z7479,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4512 u100 100) u127 127),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1481 93),(R (R Z5686 u100 100) u127 127),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u107 Z2271 107),Z7021,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3451,(R Z7693 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z810 u76 76),(R Z5011 u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u114 Z1757 114),Z6723,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z7154,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨Z285,(R Z3903 u84 84),Z285,Z285⟩,⟨Z1088,(R Z5176 u84 84),Z1088,Z1088⟩,⟨Z1961,Z6810,Z1961,Z1961⟩,⟨(R u56 Z2890 56),Z7290,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u65 Z424 65),Z4235,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,Z5466,Z1235,Z1235⟩,⟨(R Z2160 u58 58),Z6905,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R Z3235 u64 64),Z7520,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4586 u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1553,Z5733,Z1553,Z1553⟩,⟨Z2334,Z7050,Z2334,Z2334⟩,⟨Z3505,(R Z7737 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3752,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u114 Z897 114),(R Z5060 u84 84),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1820,Z6742,Z1820,Z1820⟩,⟨Z2647,Z7189,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z315 7),Z4083,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1119,Z5240,Z1119,Z1119⟩,⟨(R u7 Z1993 7),(R Z6840 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),Z7407,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z484,Z4351,Z484,Z484⟩,⟨(R Z1363 u28 28),(R Z5593 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2217 107),(R Z6936 u28 28),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3337,(R Z7589 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z693,(R Z4671 u127 127),Z693,Z693⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5821,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2393 126),Z7077,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3545,(R Z7761 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3800,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z967 u84 84),(R Z5100 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1836,Z6758,Z1836,Z1836⟩,⟨Z2674,(R Z7217 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4142 u84 84) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),Z5269,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2036 56),Z6861,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7446 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4468 u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1386,Z5633,Z1386,Z1386⟩,⟨(R u107 Z2238 107),Z6976,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3388,Z7627,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z720 7),(R Z4919 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1650,Z6067,Z1650,Z1650⟩,⟨(R Z2451 u127 127),Z7101,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3614,Z7812,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3661,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u12 Z777 12),Z4986,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u65 Z1703 65),Z6655,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2495,(R Z7135 u28 28),Z2495,Z2495⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3874,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1049 u29 29) u53 53),(R Z5146 u84 84),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1928,Z6789,Z1928,Z1928⟩,⟨(R u56 Z2830 56),Z7265,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z368 71),Z4203,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u56 Z1198 56),(R Z5444 u100 100),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6891 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7484,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u93 Z635 93),Z4535,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1490 93),(R Z5700 u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2295,Z7031,Z2295,Z2295⟩,⟨Z3456,Z7707,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z823 1),Z5019,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1768,Z6729,Z1768,Z1768⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z7163,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩⟩,⟨⟨Z290,Z3947,Z290,Z290⟩,⟨(R Z1097 u30 30),(R (R Z5192 u84 84) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1971 u118 118),Z6815,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7297 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4319,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5481,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2166,Z6913,Z2166,Z2166⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7529 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z680,Z4624,Z680,Z680⟩,⟨Z1572,(R Z5746 u127 127),Z1572,Z1572⟩,⟨(R Z2344 u125 125),(R Z7058 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3510,(R Z7743 u28 28),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3757,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z926,(R Z5065 u84 84),Z926,Z926⟩,⟨Z1824,Z6746,Z1824,Z1824⟩,⟨Z2657,Z7194,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z319 71),Z4094,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1127 u118 118),(R Z5247 u100 100),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2007 71),(R Z6844 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),Z7419,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4422 u100 100),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1369,Z5601,Z1369,Z1369⟩,⟨(R u107 Z2222 107),Z6946,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3352,(R Z7593 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z700,(R Z4707 u127 127),Z700,Z700⟩,⟨Z1634,(R Z5837 u127 127),Z1634,Z1634⟩,⟨Z2404,Z7082,Z2404,Z2404⟩,⟨Z3564,(R Z7768 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z141,Z3829,Z141,Z141⟩,⟨Z973,(R Z5119 u84 84),Z973,Z973⟩,⟨Z1843,Z6762,Z1843,Z1843⟩,⟨(R u56 Z2684 56),Z7224,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4150 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),(R Z5276 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u56 Z2046 56),Z6867,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7450 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4482 u100 100),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1391,(R Z5652 u127 127),Z1391,Z1391⟩,⟨Z2242,Z6988,Z2242,Z2242⟩,⟨Z3425,Z7639,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z733 71),Z4926,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1654,Z6111,Z1654,Z1654⟩,⟨Z2472,Z7105,Z2472,Z2472⟩,⟨Z3618,Z7825,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z794,(R Z4994 u100 100),Z794,Z794⟩,⟨Z1734,Z6713,Z1734,Z1734⟩,⟨Z2500,Z7141,Z2500,Z2500⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3878,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1060 93),(R Z5152 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z1946 u46 46),Z6795,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2864 117),Z7274,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z387,Z4211,Z387,Z387⟩,⟨Z1210,(R Z5452 u100 100),Z1210,Z1210⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6895,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3202 126),Z7497,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z652,Z4558,Z652,Z652⟩,⟨(R (R u93 Z1498 93) u125 125),Z5710,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R Z2319 u46 46),Z7040,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3475,Z7719,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z845 65),Z5034,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1789 u43 43),Z6734,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2623,Z7167,Z2623,Z2623⟩⟩,⟨⟨Z294,(R Z4052 u84 84),Z294,Z294⟩,⟨(R Z1102 u30 30),Z5214,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1976 u118 118),(R Z6829 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R u56 Z2904 56) u64 64),Z7337,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4324 u100 100),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5492,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2177,(R Z6922 u28 28),Z2177,Z2177⟩,⟨Z3320,Z7561,Z3320,Z3320⟩⟩,⟨⟨Z684,Z4644,Z684,Z684⟩,⟨(R u93 Z1580 93),(R Z5767 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u126 Z2377 126),Z7064,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3519,(R Z7749 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3761,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z941,(R (R Z5072 u84 84) u127 127),Z941,Z941⟩,⟨Z1828,Z6750,Z1828,Z1828⟩,⟨(R Z2661 u113 113),Z7199,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u71 Z324 71),Z4115,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),(R Z5253 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),Z6849,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),Z7435,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z496 12),Z4431,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1374,Z5610,Z1374,Z1374⟩,⟨(R u107 Z2226 107),Z6959,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3373,Z7605,Z3373,Z3373⟩⟩,⟨⟨Z704,(R Z4906 u84 84),Z704,Z704⟩,⟨Z1639,Z5959,Z1639,Z1639⟩,⟨(R Z2427 u43 43),Z7090,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3570,Z7787,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3833,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z980,(R (R Z5126 u84 84) u127 127),Z980,Z980⟩,⟨(R Z1894 u53 53),Z6773,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u114 Z2694 114),Z7241,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4162 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),Z5293,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2052,Z6876,Z2052,Z2052⟩,⟨Z3104,Z7457,Z3104,Z3104⟩⟩,⟨⟨(R (R u12 Z567 12) u28 28),(R Z4494 u100 100),(R (R u12 Z567 12) u28 28),(R (R u12 Z567 12) u28 28)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5661 u100 100),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2256,(R Z6997 u28 28),Z2256,Z2256⟩,⟨Z3433,(R Z7649 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z742 71),Z4935,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1658,Z6155,Z1658,Z1658⟩,⟨(R (R Z2480 u46 46) u64 64),Z7121,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3633,Z7843,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z751 71),Z4959,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1674 1),Z6431,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2486,(R Z7128 u28 28),Z2486,Z2486⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3861,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R Z992 u28 28),(R (R Z5133 u84 84) u100 100),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u117 Z1903 117),Z6782,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7250 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4172 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1183,(R Z5312 u127 127),Z1183,Z1183⟩,⟨(R (R Z2079 u100 100) u120 120),Z6884,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3115,Z7469,Z3115,Z3115⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4509 u100 100) u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5671 u100 100) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u12 Z2261 12),Z7016,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3445,(R Z7690 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3679,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z806 u76 76),Z5002,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u114 Z1746 114),Z6718,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2505,Z7148,Z2505,Z2505⟩⟩,⟨⟨Z270,Z3883,Z270,Z270⟩,⟨Z1077,(R Z5170 u84 84),Z1077,Z1077⟩,⟨Z1954,Z6804,Z1954,Z1954⟩,⟨(R u56 Z2884 56),Z7285,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u65 Z418 65),Z4226,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1232 u120 120),Z5462,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2136,Z6900,Z2136,Z2136⟩,⟨(R Z3232 u64 64),Z7515,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z673 u30 30),Z4571,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 Z1541 126),Z5727,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2326,Z7046,Z2326,Z2326⟩,⟨Z3500,Z7732,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z864,Z5049,Z864,Z864⟩,⟨(R u107 Z1808 107),Z6739,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2644,Z7181,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z304 7),(R Z4075 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1113,Z5236,Z1113,Z1113⟩,⟨(R u7 Z1987 7),Z6837,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2944 57),Z7398,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u26 Z459 26),Z4342,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1341,(R Z5587 u100 100),Z1341,Z1341⟩,⟨(R Z2187 u122 122),Z6933,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3328,Z7584,Z3328,Z3328⟩⟩,⟨⟨Z690,Z4666,Z690,Z690⟩,⟨(R Z1604 u127 127),(R Z5782 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2388 126),Z7073,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3530,(R Z7757 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3786,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z961,(R Z5094 u84 84),Z961,Z961⟩,⟨Z1833,Z6755,Z1833,Z1833⟩,⟨(R u56 Z2671 56),Z7210,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4131 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),Z5261,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),Z6858,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3046 121),Z7442,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z540 u76 76),Z4451,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1381,Z5627,Z1381,Z1381⟩,⟨(R u107 Z2235 107),Z6970,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3384,Z7616,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z714 7),(R Z4913 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1644,Z6039,Z1644,Z1644⟩,⟨(R u107 Z2434 107),Z7098,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3610,Z7804,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3653,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u12 Z770 12),Z4981,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u65 Z1694 65),Z6583,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2490,(R Z7132 u28 28),Z2490,Z2490⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3866,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z5140 u84 84),Z1023,Z1023⟩,⟨Z1919,Z6786,Z1919,Z1919⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7256 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4187 u84 84) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1193,Z5441,Z1193,Z1193⟩,⟨Z2083,Z6888,Z2083,Z2083⟩,⟨(R Z3119 u122 122),Z7480,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z629,Z4515,Z629,Z629⟩,⟨(R u93 Z1484 93),(R Z5688 u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u107 Z2274 107),Z7023,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3452,(R Z7694 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3692,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z811,Z5013,Z811,Z811⟩,⟨(R u114 Z1758 114),Z6724,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z7155,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨Z287,Z3915,Z287,Z287⟩,⟨Z1089,(R (R Z5177 u84 84) u127 127),Z1089,Z1089⟩,⟨Z1963,Z6811,Z1963,Z1963⟩,⟨(R u56 Z2891 56),Z7293,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u65 Z427 65),Z4247,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5468,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6906,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3302 126),(R Z7526 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4587 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1560,Z5736,Z1560,Z1560⟩,⟨Z2336,Z7051,Z2336,Z2336⟩,⟨Z3506,(R Z7740 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3753,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u114 Z909 114),(R (R Z5061 u84 84) u100 100),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1821,Z6743,Z1821,Z1821⟩,⟨Z2648,Z7191,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z316 7),Z4084,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1124 u118 118),Z5242,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1995 7),(R Z6841 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7412,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4362,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1364 u28 28),(R Z5596 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2219 107),Z6937,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3339,(R Z7590 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z695,Z4702,Z695,Z695⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5822 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2394 126),Z7078,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3546,(R Z7764 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3823,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z968 u84 84),(R (R Z5101 u84 84) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1837,Z6759,Z1837,Z1837⟩,⟨Z2675,Z7220,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4143 u84 84) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),Z5270,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2041,Z6864,Z2041,Z2041⟩,⟨(R u121 Z3059 121),(R Z7447 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4470 u100 100),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1388,(R Z5637 u127 127),Z1388,Z1388⟩,⟨(R u107 Z2239 107),Z6978,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3390,Z7628,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4920 u84 84) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1651,Z6075,Z1651,Z1651⟩,⟨Z2454,Z7102,Z2454,Z2454⟩,⟨Z3615,Z7813,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3663,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z782,Z4989,Z782,Z782⟩,⟨(R Z1706 u113 113),Z6675,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2497,(R Z7136 u28 28),Z2497,Z2497⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3875,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1054 93),(R (R Z5147 u84 84) u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1931,Z6790,Z1931,Z1931⟩,⟨(R u56 Z2832 56),Z7267,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4206 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u56 Z1200 56),(R Z5446 u100 100),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 Z2115 121),Z6892,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7490,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u93 Z641 93),Z4546,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z5701 u100 100) u127 127),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2310,Z7036,Z2310,Z2310⟩,⟨Z3458,Z7713,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3710,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z828 1),(R Z5020 u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1771,Z6731,Z1771,Z1771⟩,⟨Z2613,Z7164,Z2613,Z2613⟩⟩,⟨⟨Z291,Z3955,Z291,Z291⟩,⟨(R Z1098 u30 30),(R Z5210 u100 100),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1973 u118 118),Z6816,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R u56 Z2900 56) u64 64),Z7298,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z436,(R Z4321 u100 100),Z436,Z436⟩,⟨(R u121 Z1276 121),Z5483,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,Z6918,Z2171,Z2171⟩,⟨Z3317,Z7547,Z3317,Z3317⟩⟩,⟨⟨Z681,Z4631,Z681,Z681⟩,⟨(R Z1574 u29 29),(R Z5752 u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2345 u125 125),Z7059,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3512,(R Z7744 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z932,(R Z5066 u84 84),Z932,Z932⟩,⟨Z1825,Z6747,Z1825,Z1825⟩,⟨Z2658,Z7195,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z320 71),Z4095,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1128 u118 118),(R Z5248 u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2010 71),(R Z6845 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z7421,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4424 u100 100),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1370,Z5606,Z1370,Z1370⟩,⟨(R u107 Z2223 107),Z6954,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3353,(R Z7594 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z701,(R Z4730 u127 127),Z701,Z701⟩,⟨Z1635,Z5845,Z1635,Z1635⟩,⟨(R Z2423 u43 43),Z7084,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3566,Z7769,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3830,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z974,(R Z5120 u84 84),Z974,Z974⟩,⟨Z1844,Z6764,Z1844,Z1844⟩,⟨(R u56 Z2685 56),Z7227,(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4151 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),Z5285,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u56 Z2047 56),Z6869,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7451 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4483 u100 100),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1392,(R Z5653 u100 100),Z1392,Z1392⟩,⟨Z2253,(R Z6993 u28 28),Z2253,Z2253⟩,⟨Z3427,(R Z7646 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z736 71),Z4927,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1655,Z6127,Z1655,Z1655⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7108 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3619,Z7827,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z798,(R Z4995 u100 100),Z798,Z798⟩,⟨(R Z1735 u50 50),Z6714,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2501,Z7142,Z2501,Z2501⟩⟩,⟨⟨Z247,Z3879,Z247,Z247⟩,⟨(R u117 Z1062 117),(R Z5155 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1948 u46 46),(R Z6796 u28 28),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7275,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4213,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1222,(R (R Z5453 u100 100) u127 127),Z1222,Z1222⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6896,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3203 126),Z7499,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z653,Z4559,Z653,Z653⟩,⟨(R (R u93 Z1499 93) u125 125),Z5712,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2320 u46 46),Z7042,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3488,Z7723,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z849 65),(R Z5035 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1790 u43 43),Z6735,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2629,Z7168,Z2629,Z2629⟩⟩,⟨⟨Z295,Z4055,Z295,Z295⟩,⟨Z1103,Z5215,Z1103,Z1103⟩,⟨Z1977,Z6831,Z1977,Z1977⟩,⟨(R u57 Z2938 57),(R Z7356 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z4327,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5493 u127 127),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2180,Z6923,Z2180,Z2180⟩,⟨Z3322,(R Z7568 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z685,(R Z4647 u127 127),Z685,Z685⟩,⟨(R u93 Z1581 93),Z5769,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u126 Z2380 126),Z7068,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3521,(R Z7750 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z942,(R Z5089 u84 84),Z942,Z942⟩,⟨Z1829,Z6751,Z1829,Z1829⟩,⟨(R Z2662 u113 113),Z7200,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4119 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),(R Z5256 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),Z6851,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),Z7436,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z499 12),Z4432,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1375,Z5612,Z1375,Z1375⟩,⟨(R u107 Z2228 107),(R Z6961 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3375,Z7607,Z3375,Z3375⟩⟩,⟨⟨Z705,(R Z4908 u84 84),Z705,Z705⟩,⟨Z1640,Z5963,Z1640,Z1640⟩,⟨(R u107 Z2428 107),Z7091,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3572,Z7798,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z164,Z3854,Z164,Z164⟩,⟨Z982,(R (R Z5127 u84 84) u100 100),Z982,Z982⟩,⟨(R Z1897 u53 53),Z6774,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7243,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4163 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),Z5296,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2058,Z6877,Z2058,Z2058⟩,⟨Z3105,Z7461,Z3105,Z3105⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4495 u100 100),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5662 u100 100) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u12 Z2257 12),Z7003,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3434,Z7674,Z3434,Z3434⟩⟩,⟨⟨(R u71 Z745 71),(R Z4936 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,(R Z6311 u28 28),Z1659,Z1659⟩,⟨Z2481,Z7123,Z2481,Z2481⟩,⟨Z3635,Z7844,Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41364 ok41364)
