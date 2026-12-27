import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s14113 : Store4 := (node (node (node (node (node (lf 155653) (lf 11879702699) (lf 136355080093896) (lf 15302311990)) (node (lf 1155085) (lf 12685107373) (lf 3260687) (lf 101166882029576)) (node (lf 10256777044239291965446) (lf 1646665) (lf 3424615) (lf 828750302432985110)) (node (lf 1318945) (lf 1549304248956297288) (lf 13691314262) (lf 15570763952))) (node (node (lf 1335435) (lf 105564995944592) (lf 8121147479) (lf 13691846728)) (node (lf 1187975) (lf 864796144299262110) (lf 3178785) (lf 1044942874816839688)) (node (lf 12416458889) (lf 119310502109321) (lf 3383707) (lf 130857454190614)) (node (lf 11476967587) (lf 123160269275294) (lf 7084369465202851627036) (lf 127556637884486))) (node (node (lf 10000343173) (lf 11437512784544503578662) (lf 141303956054201) (lf 136354475212896)) (node (lf 2214731789) (lf 9445602264933595545776) (lf 3440955) (lf 7305577262904345001996)) (node (lf 12550643867) (lf 5302214727) (lf 123154362794024) (lf 8191327234213792120864)) (node (lf 56628540153895) (lf 15504007363) (lf 125357211877440) (lf 56628540153895))) (node (node (lf 1368199) (lf 136902151184567) (lf 3285391) (lf 792716006916276232)) (node (lf 10134659219) (lf 125907840311491) (lf 3162443) (lf 7305631310497920057364)) (node (lf 846764701413179532) (lf 1605780) (lf 1008908580172857402) (lf 855785095410728998)) (node (lf 97318390292645) (lf 131407277777063) (lf 15435874356) (lf 97318390292645)))) (node (node (node (lf 286739) (lf 11745452199) (lf 16040706222) (lf 109963645616186)) (node (lf 95118293082253) (lf 12684992669) (lf 3227925) (lf 127555161096200)) (node (lf 10805764245) (lf 4899528713) (lf 3252619) (lf 882802294054748182)) (node (lf 10625756967207516225552) (lf 1777865) (lf 15301926998) (lf 909835988191756358))) (node (node (lf 1597603) (lf 3557187603) (lf 974903) (lf 126457259802696)) (node (lf 1302667) (lf 21475369022) (lf 3162407) (lf 1044953869933281288)) (node (lf 828750302433935496) (lf 1044953874296258696) (lf 3539327) (lf 7969885237237047148570)) (node (lf 12013854883) (lf 6510338081) (lf 15302098972) (lf 130856783380574))) (node (node (lf 11074117765) (lf 105015777091735) (lf 1121531562716496056) (lf 792710509358055432)) (node (lf 270353) (lf 5033730115) (lf 3440961) (lf 1044916486805815308)) (node (lf 18143888236565) (lf 16040714443) (lf 109960223064116) (lf 891809494249029668)) (node (lf 819750800901554310) (lf 127558718603460) (lf 125359359361120) (lf 819750800901554310))) (node (node (lf 9740205152083120300038) (lf 1531963) (lf 3211529) (lf 7969687068957837836296)) (node (lf 12013756563) (lf 15369609413) (lf 3178833) (lf 7305658332095684329492)) (node (lf 2080595991) (lf 48934106488855) (lf 900825487650652224) (lf 972878685722574886)) (node (lf 103915728511141) (lf 135805726941351) (lf 1026922981836144694) (lf 103915728511141)))) (node (node (node (lf 1138821) (lf 16040452263) (lf 811059) (lf 8486403099391829803072)) (node (lf 7526974222789667537028) (lf 4362592311) (lf 3277079) (lf 972878683709308936)) (node (lf 12416376969) (lf 5973286921) (lf 3449251) (lf 855785094336987158)) (node (lf 15100813469) (lf 16711950553) (lf 1035951068658057312) (lf 891817192172601406))) (node (node (lf 1409359877) (lf 12550824099) (lf 2039929) (lf 15034056800)) (node (lf 1433735) (lf 106115691421873) (lf 3375413) (lf 5903624713299868942348)) (node (lf 972878685320429704) (lf 112713566560397) (lf 819740903148535836) (lf 891809493980594208)) (node (lf 8338730055520019054755) (lf 141302345441441) (lf 100061329932328) (lf 1044953873557159998))) (node (node (lf 13221798021) (lf 105015642841239) (lf 25636552798) (lf 7969624018563054534664)) (node (lf 10805715081) (lf 15235326147) (lf 3227973) (lf 828753600296828940)) (node (lf 1279039888305635348) (lf 6510207049) (lf 900819990092513334) (lf 7969885242734605287460)) (node (lf 8486322024707295297670) (lf 127558718357668) (lf 12214255668) (lf 8486322024707295297670))) (node (node (lf 106507) (lf 105015911276715) (lf 3326217) (lf 7305631303900850290696)) (node (lf 1220755) (lf 98530627489893313900199942) (lf 3342673) (lf 7305766418486741418004)) (node (lf 12819112095) (lf 103367511432038939215151126) (lf 12886007872) (lf 7969885243834116915238)) (node (lf 792728653582860428) (lf 9076843046387410583718) (lf 8486403093894271664182) (lf 792728653582860428)))) (node (node (node (lf 1204359) (lf 105564995961004) (lf 16510632114) (lf 125357211172928)) (node (lf 385055) (lf 106115691405495) (lf 3244315) (lf 7305766411889671651336)) (node (lf 14563942549) (lf 110514274869385) (lf 3187075) (lf 130854232965142)) (node (lf 2617548835) (lf 1654938) (lf 1867915) (lf 891820490707484740))) (node (node (lf 4630618117) (lf 169328347856916) (lf 141303956299961) (lf 125359358738518)) (node (lf 1695919) (lf 106115557171377) (lf 3522869) (lf 792714907673067532)) (node (lf 10404224882845061103626) (lf 1695823) (lf 1116978478555529244) (lf 8191210140623480274976)) (node (lf 94569074278532) (lf 1859683) (lf 1867816) (lf 1044953874094030918))) (node (node (lf 319495) (lf 9076626847213796245654) (lf 17249018049) (lf 7231790284410349322248)) (node (lf 1204243) (lf 1459205866317692932) (lf 3227975) (lf 1071964472849498124)) (node (lf 88521223348365) (lf 14564237461) (lf 125356540485686) (lf 101166882275366)) (node (lf 6862972516324592599178) (lf 1612353544697462822) (lf 126450683002932) (lf 6862972516324592599178))) (node (node (lf 1155211) (lf 855787295844221082) (lf 3326221) (lf 792724803009429512)) (node (lf 10537312389) (lf 8486430125394151096454) (lf 3318163) (lf 1044943975133790228)) (node (lf 14966579355) (lf 66526426882121) (lf 1008916276754251848) (lf 104465954111550)) (node (lf 1433647) (lf 136904835915977) (lf 13691699254) (lf 1433647))))) (node (node (node (node (lf 286725) (lf 11879702695) (lf 136355080077512) (lf 864793388808405050)) (node (lf 9887580933094851559428) (lf 12685107357) (lf 3293455) (lf 882802293115224072)) (node (lf 84023517546408279781031942) (lf 4899528773) (lf 3457383) (lf 6125057705276382412822)) (node (lf 53330676293661) (lf 16711950553) (lf 123158993625184) (lf 15973417136))) (node (node (lf 1597579) (lf 1466419) (lf 8121147447) (lf 13422477384)) (node (lf 1302673) (lf 864796144030826654) (lf 3211553) (lf 7969885227341442498568)) (node (lf 14563942537) (lf 128106595131529) (lf 3408255) (lf 828753601236353050)) (node (lf 12013838499) (lf 1843297) (lf 7084387479601361141788) (lf 130855172767814))) (node (node (lf 11074084997) (lf 101717107957927) (lf 136904835801273) (lf 16644866168)) (node (lf 139277) (lf 9445602264933327044768) (lf 3522875) (lf 7453151215494289850380)) (node (lf 12550627475) (lf 6375989319) (lf 15301926952) (lf 1071975469308117024)) (node (lf 88858040197222780681601030) (lf 15504007331) (lf 112163609215048) (lf 88858040197222780681601030))) (node (node (lf 1630343) (lf 16711622839) (lf 3318163) (lf 828744803935240200)) (node (lf 10403094675) (lf 15369543875) (lf 3195211) (lf 1071944682176774164)) (node (lf 2214846491) (lf 14497120404) (lf 125356808921146) (lf 882806693175001126)) (node (lf 103915728511147) (lf 135805324288167) (lf 16643981364) (lf 103915728511147)))) (node (node (node (lf 548883) (lf 12819226795) (lf 131407076245678) (lf 13691732026)) (node (lf 95118293049477) (lf 864795044787617948) (lf 3162391) (lf 855785093397463048)) (node (lf 10134659209) (lf 48933166964745) (lf 3375481) (lf 891809493309505558)) (node (lf 106113677910173) (lf 2040025) (lf 126452897726550) (lf 972886382975057990))) (node (node (lf 7158066364012550996100) (lf 12550856883) (lf 16712130791) (lf 136352864600136)) (node (lf 1433739) (lf 175926223028256) (lf 3227943) (lf 130857454075912)) (node (lf 972865490509791368) (lf 1044953874296242312) (lf 100064618266635) (lf 828753601639006240)) (node (lf 15235080355) (lf 6510288929) (lf 426024) (lf 15973810360))) (node (node (lf 13221601413) (lf 101717107859607) (lf 1153058409375531192) (lf 828739306377019400)) (node (lf 9731940489) (lf 5033746499) (lf 3522881) (lf 1071938084570038284)) (node (lf 18143888236557) (lf 14966972615) (lf 9060401204) (lf 127555161325604)) (node (lf 1035923583015338118) (lf 127558718603428) (lf 1035951071141085280) (lf 1035923583015338118))) (node (node (lf 13490004101) (lf 1414164371814629402) (lf 3227913) (lf 792721504474497032)) (node (lf 801725406134829203) (lf 15369543813) (lf 3211601) (lf 882802293920530452)) (node (lf 6375596059) (lf 47834326425623) (lf 105562176667712) (lf 999900283486847014)) (node (lf 97318390243469) (lf 131407143297191) (lf 864791189785149494) (lf 97318390243469)))) (node (node (node (lf 1204357) (lf 16040583343) (lf 2023651) (lf 109964048269376)) (node (lf 7527046280383705464964) (lf 34638576148527) (lf 3293463) (lf 999900281473581064)) (node (lf 14563860617) (lf 12101460469257547055112) (lf 3473785) (lf 891813891356016662)) (node (lf 15100813457) (lf 14966939803) (lf 15033491552) (lf 972881985465417790))) (node (node (lf 2483101701) (lf 12550824083) (lf 206716307161176) (lf 1867980)) (node (lf 1695879) (lf 106115691389105) (lf 3391797) (lf 6051198665889813790732)) (node (lf 972878685320413320) (lf 13758972100) (lf 900805696441352220) (lf 882806692772347936)) (node (lf 1351717) (lf 140752589668568) (lf 864793387331960872) (lf 7969885260326791331908))) (node (node (lf 1105927) (lf 7010591510958326464662) (lf 25636552766) (lf 5534689829625983565832)) (node (lf 11879456905) (lf 13624729795) (lf 3342661) (lf 882802293383659532)) (node (lf 88521223397517) (lf 647241) (lf 112162400952374) (lf 8191327236412815376420)) (node (lf 22542605918217) (lf 1892455) (lf 12885426228) (lf 22542605918217))) (node (node (lf 221195) (lf 105015911276699) (lf 3178765) (lf 7969714090555602108424)) (node (lf 10537312403) (lf 98531217785703672605851654) (lf 3359063) (lf 7305793440084505690132)) (node (lf 14966595743) (lf 1777753) (lf 1116998269764829248) (lf 8191327237512327004198)) (node (lf 846773498580123788) (lf 9076870067985174806694) (lf 109963377180726) (lf 846773498580123788)))) (node (node (node (lf 1335431) (lf 97318457409680) (lf 2023543) (lf 1116998268757917760)) (node (lf 647215) (lf 7084410014100092207262) (lf 3326235) (lf 7969849198544423469064)) (node (lf 12416360585) (lf 119310502125705) (lf 3219847) (lf 7305766419586253045782)) (node (lf 2885984291) (lf 14899822746) (lf 136354743771256) (lf 972885284000301124))) (node (node (lf 2483200005) (lf 169328347742228) (lf 136905775456441) (lf 126459138850902)) (node (lf 7600842271574581133446) (lf 106115288670369) (lf 3359031) (lf 828743704692031500)) (node (lf 10671595675) (lf 647243) (lf 109960223064104) (lf 1071964474191675424)) (node (lf 1026915284114751620) (lf 15504023779) (lf 900819992575541302) (lf 130857454583878))) (node (node (lf 581639) (lf 9076653869361651826838) (lf 17248821441) (lf 7305577260705321746440)) (node (lf 1543675923) (lf 1459205866317692932) (lf 3260743) (lf 7969885229540465754124)) (node (lf 720662262378037388) (lf 1769668) (lf 1116992772206690358) (lf 891809494383247398)) (node (lf 783720904639398026) (lf 131407277777123) (lf 704564) (lf 783720904639398026))) (node (node (lf 1269899) (lf 855787295844155546) (lf 3162383) (lf 828753600028393480)) (node (lf 10256632915856606773254) (lf 1035937878814244998) (lf 3440993) (lf 1071965572898013204)) (node (lf 12819095703) (lf 66526963769417) (lf 125357748445256) (lf 107764488994884)) (node (lf 3154468903) (lf 136904835899593) (lf 1008906378532274230) (lf 3154468903))))) (node (node (node (node (lf 548869) (lf 12819243183) (lf 16040902862) (lf 8265006138411358617658)) (node (lf 9887580933094851559428) (lf 12953559213) (lf 3326223) (lf 891809492369981448)) (node (lf 12282159251) (lf 40136939708425) (lf 3285391) (lf 792724803948953622)) (node (lf 10625612834976808796176) (lf 1843417) (lf 136353133158520) (lf 891817191635730494))) (node (node (lf 1335443) (lf 3691421747) (lf 974951) (lf 8486511190180933402696)) (node (lf 1433745) (lf 860289795624386718) (lf 3244321) (lf 1044943974328483848)) (node (lf 14564139169) (lf 128107668906121) (lf 3441023) (lf 891809493577941018)) (node (lf 15235063971) (lf 6510338137) (lf 109961632350236) (lf 999917876880851032))) (node (node (lf 13221568645) (lf 101717107957911) (lf 1153058410315186392) (lf 136354877866086)) (node (lf 2214731785) (lf 9445602263833815416992) (lf 3244351) (lf 7969660049559096819724)) (node (lf 6862900449933387776138) (lf 13893198023) (lf 100064618266676) (lf 828753601907441700)) (node (lf 88859811084653856798556166) (lf 128108474425541) (lf 1035937877001551944) (lf 88859811084653856798556166))) (node (node (lf 9740061023700435124228) (lf 16711688377) (lf 3449251) (lf 7305586267904576503816)) (node (lf 10403111059) (lf 13758963909) (lf 3244363) (lf 7305649324896429572116)) (node (lf 2214846487) (lf 52232775721031) (lf 1035930177937129530) (lf 891813892429758502)) (node (lf 97318390292621) (lf 128108608413863) (lf 837769592020877366) (lf 97318390292621)))) (node (node (node (lf 77978150488493595035746308) (lf 16040452267) (lf 131407076245678) (lf 123157785346106)) (node (lf 112711552966797) (lf 1564735) (lf 3211543) (lf 882806691161735176)) (node (lf 12416458903) (lf 5973286981) (lf 3408249) (lf 972874286602321942)) (node (lf 10805813393) (lf 136904298930377) (lf 136348502523990) (lf 130855172702278))) (node (node (lf 1089541) (lf 12282388643) (lf 16712130743) (lf 126457528238166)) (node (lf 1695883) (lf 175926223028256) (lf 3309863) (lf 5534689831825006821388)) (node (lf 972878685320429716) (lf 1486230763019452426) (lf 123154362793995) (lf 7305658338692754096160)) (node (lf 12013887651) (lf 1585320401457315872) (lf 837769590141796392) (lf 7969885257028256448574))) (node (node (lf 11074183301) (lf 135802102669479) (lf 2105533) (lf 7231754255613330292744)) (node (lf 10805715085) (lf 13356277955) (lf 3547567) (lf 792716007184711692)) (node (lf 15944730714125) (lf 16040714439) (lf 136348502523956) (lf 891813892295540772)) (node (lf 1035927981061849222) (lf 1044961022799544484) (lf 126459139424358) (lf 1035927981061849222))) (node (node (lf 13490069641) (lf 105016045559979) (lf 3260681) (lf 828750301493461000)) (node (lf 1220629) (lf 8412634141899923931268) (lf 3244369) (lf 891809493175287828)) (node (lf 4228112407) (lf 52232641372183) (lf 1008911878707740736) (lf 127555698212902)) (node (lf 103915728511117) (lf 9076870068535266394310) (lf 8265006136212335362102) (lf 103915728511117)))) (node (node (node (lf 1335429) (lf 106114751783085) (lf 2023603) (lf 112163071639616)) (node (lf 385035) (lf 4228341815) (lf 3326231) (lf 127555697967112)) (node (lf 14564139159) (lf 119310502125765) (lf 3506553) (lf 999900282413105174)) (node (lf 15101075617) (lf 1818826) (lf 1117015861950873696) (lf 127556101013566))) (node (node (lf 4630585349) (lf 837769598262853778) (lf 25233924214) (lf 15436709990)) (node (lf 1433759) (lf 106115691323553) (lf 3424565) (lf 6124985642184786214924)) (node (lf 1269787) (lf 13758972044) (lf 85770967367708) (lf 891813892027105312)) (node (lf 125905692565667) (lf 123709958062240) (lf 13422362664) (lf 1044953873959813188))) (node (node (lf 73735) (lf 9076653869361651925158) (lf 210014640521278) (lf 5903624711100845686792)) (node (lf 11879587985) (lf 15235342531) (lf 3162439) (lf 891809492638416908)) (node (lf 103914654638235) (lf 794697) (lf 100064618528822) (lf 130857454305316)) (node (lf 10994520702000933650442) (lf 1612353544697692230) (lf 13422362676) (lf 10994520702000933650442))) (node (node (lf 352267) (lf 105015911211163) (lf 3195149) (lf 1044923083607244808)) (node (lf 1286293) (lf 98531217821735768226848774) (lf 3227993) (lf 1071964473386369044)) (node (lf 10671579287) (lf 53332287348809) (lf 112163608911944) (lf 130857454321702)) (node (lf 846771849111306380) (lf 136904835916005) (lf 1008918478931623990) (lf 846771849111306380)))) (node (node (node (lf 1597575) (lf 864788446912544912) (lf 991351) (lf 123158187999296)) (node (lf 81605370723245044590002182) (lf 864796144299327662) (lf 3440925) (lf 7305793433487435923464)) (node (lf 14563844233) (lf 128106595147913) (lf 3416479) (lf 7969885235038023893014)) (node (lf 2886000675) (lf 1826911) (lf 1117019160485757030) (lf 972886383511928902))) (node (node (lf 4630683653) (lf 1499191) (lf 141303956185305) (lf 1867862)) (node (lf 1187857) (lf 141300197695665) (lf 3424567) (lf 7010429357724455305228)) (node (lf 102814874558611) (lf 647239) (lf 13691314216) (lf 7969885240535582031904)) (node (lf 125355399856260) (lf 15369789635) (lf 125356540788790) (lf 1044957173836922968))) (node (node (lf 1122439) (lf 9076653868811560468630) (lf 141303889002688) (lf 7969660047360073564168)) (node (lf 1812111379) (lf 13490495683) (lf 3342663) (lf 792716007721582612)) (node (lf 846764701413228692) (lf 1769620) (lf 900822189115768890) (lf 972874287676063782)) (node (lf 837765199746654346) (lf 135805726957799) (lf 15033172020) (lf 837765199746654346))) (node (node (lf 1400971) (lf 846779546229620890) (lf 3211535) (lf 7305658325498614562824)) (node (lf 10256777031044682629126) (lf 1035941177416278150) (lf 3490145) (lf 6125039690877872898070)) (node (lf 14966579351) (lf 1549291054346977352) (lf 1035937874518523976) (lf 108864000622662)) (node (lf 4228243499) (lf 136355080093924) (lf 12214517814) (lf 4228243499))))) (node (node (node (node (lf 155659) (lf 16040468655) (lf 16040902830) (lf 1026926280639512634)) (node (lf 1206973497100812292) (lf 12953559197) (lf 3195157) (lf 972874285662797832)) (node (lf 819742003734659206) (lf 5973286983) (lf 3482023) (lf 828753600967917590)) (node (lf 10625756950164884652048) (lf 16711885001) (lf 123154362794070) (lf 891820490170613828))) (node (node (lf 1597587) (lf 3959857203) (lf 974935) (lf 15302459464)) (node (lf 1695889) (lf 1581121) (lf 3277089) (lf 8191327221019652587528)) (node (lf 14564139145) (lf 972888033719779464) (lf 3506559) (lf 891813891624452122)) (node (lf 11476983971) (lf 53332690018337) (lf 13691486236) (lf 130856380727384))) (node (node (lf 10000375941) (lf 105015777091751) (lf 1153058410315055288) (lf 5460866824533992112136)) (node (lf 139273) (lf 4765294659) (lf 3350935) (lf 8191020978444014092300)) (node (lf 1286173) (lf 14966972619) (lf 105562176487476) (lf 101166882258980)) (node (lf 88859811120685952352403462) (lf 128108474179749) (lf 1671340) (lf 88859811120685952352403462))) (node (node (lf 9740205138888510980100) (lf 136352328261814) (lf 3178761) (lf 7305604282303086018568)) (node (lf 12013723795) (lf 15369576645) (lf 3342667) (lf 828753600833699860)) (node (lf 4228128799) (lf 52232775720983) (lf 1116994971229945914) (lf 909828290939273254)) (node (lf 95119232770189) (lf 131407143526567) (lf 8264979114614571089974) (lf 95119232770189)))) (node (node (node (lf 1106053) (lf 12819226791) (lf 974899) (lf 15302344762)) (node (lf 6346382602072256233604) (lf 4362592315) (lf 3227927) (lf 891813890416492552)) (node (lf 14563942551) (lf 4899512329) (lf 3424633) (lf 130853696094230)) (node (lf 12953329821) (lf 15101272265) (lf 125359359058016) (lf 130856380661848))) (node (node (lf 872488965) (lf 12282388627) (lf 16577781943) (lf 1671254)) (node (lf 1302663) (lf 21475368992) (lf 3195179) (lf 5682263784414951669772)) (node (lf 972878684649324680) (lf 927853687049044106) (lf 85770967089180) (lf 882802294725836832)) (node (lf 15235113123) (lf 123710025179297) (lf 864791188308672552) (lf 8191327250706466537534))) (node (node (lf 13221666949) (lf 135802102669463) (lf 2097340) (lf 7305541231908302716936)) (node (lf 11879456909) (lf 13624713411) (lf 3195205) (lf 792721504742932492)) (node (lf 18143888187405) (lf 16040845519) (lf 864791193073483830) (lf 130854233079844)) (node (lf 1035927981531652230) (lf 125909249589412) (lf 1867948) (lf 1035927981531652230))) (node (node (lf 900799099506311300) (lf 105016045559963) (lf 3293449) (lf 7231844327605877866504)) (node (lf 1243008891726479364) (lf 56630687899719) (lf 3260753) (lf 891813891221798932)) (node (lf 6375596055) (lf 65427317907479) (lf 1035933476472012864) (lf 130854233096230)) (node (lf 846773498580123812) (lf 9076870068535266394278) (lf 1026926280371077174) (lf 846773498580123812)))) (node (node (node (lf 1138823) (lf 106114751766673) (lf 1859763) (lf 13691781184)) (node (lf 385031) (lf 96111964126363120197550110) (lf 3162395) (lf 130854232850440)) (node (lf 12416458901) (lf 128106595147973) (lf 3539321) (lf 127555698081814)) (node (lf 8265006124671624773776) (lf 1818778) (lf 126459139121254) (lf 130854635896894))) (node (node (lf 1409392645) (lf 169328347856932) (lf 25233924184) (lf 16644669560)) (node (lf 1695903) (lf 141300197744817) (lf 3506485) (lf 6272559594774731063308)) (node (lf 85231410240267290920763402) (lf 13758922892) (lf 10470088732) (lf 7969849211738563002400)) (node (lf 125905692565637) (lf 140752589619360) (lf 123151745466408) (lf 8191327255104513048646))) (node (node (lf 188423) (lf 9076653869361651925142) (lf 17249018081) (lf 828743704423596040)) (node (lf 792721505079361672) (lf 1613893) (lf 3211591) (lf 891813890684928012)) (node (lf 86322065875085) (lf 1513262256589701136) (lf 1008906381149601846) (lf 828755801064947750)) (node (lf 102815948431523) (lf 1612353544697692198) (lf 1671220) (lf 102815948431523))) (node (node (lf 614411) (lf 855787295844221098) (lf 3244301) (lf 828752500516749320)) (node (lf 1220741) (lf 927851487757353094) (lf 3277145) (lf 7969885233938512265236)) (node (lf 12819095707) (lf 66526963769431) (lf 109960223178824) (lf 891809494651682858)) (node (lf 846773498580074636) (lf 128108608659657) (lf 125358017265718) (lf 846773498580074636)))) (node (node (node (lf 1204363) (lf 105564995960976) (lf 8121147495) (lf 15302393920)) (node (lf 1187979) (lf 864796144299327646) (lf 3490077) (lf 7969876220142187741192)) (node (lf 14564139157) (lf 128107668906181) (lf 3359103) (lf 8191327228716233981974)) (node (lf 11208532131) (lf 6510338135) (lf 6863008536317934354460) (lf 999907981276201030))) (node (node (lf 9463472261) (lf 34638307581975) (lf 141303956185273) (lf 15302656096)) (node (lf 1140957193) (lf 7121298999747529801888) (lf 3391803) (lf 7231790286609372577804)) (node (lf 10537361555) (lf 778319) (lf 9060401192) (lf 1071965573703319584)) (node (lf 30239321546787) (lf 15369789603) (lf 900825490133680192) (lf 130857454731352))) (node (node (lf 1237127) (lf 12953526455) (lf 3227907) (lf 8191020976244990836744)) (node (lf 1812127763) (lf 13758931139) (lf 3490121) (lf 7305586274501646270484)) (node (lf 846764701413228684) (lf 14497120404) (lf 102263641784378) (lf 127555161341990)) (node (lf 837765199679471754) (lf 131407277777095) (lf 1867828) (lf 837765199679471754))) (node (node (lf 1663115) (lf 12953559227) (lf 3244303) (lf 7305676339897124077576)) (node (lf 10256777044238822162438) (lf 1035941177349128326) (lf 3514795) (lf 792721505414021142)) (node (lf 14966841503) (lf 1549304248486510664) (lf 1117002667811340360) (lf 118759605272664)) (node (lf 4228243495) (lf 128108541542600) (lf 123157516910646) (lf 4228243495))))))
set_option maxRecDepth 524288 in
private def p14113 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x223603e820b0175120602b848091170f1c0de4889885e1062443c0b9014e072c00a806e910b05d407281068fd705dc13a820b053509ce13a87ea84430a8413988508433088405282188fdb1fb42644883853208ac13b4881811a058243fc459089d038e071814490fb0e2c1ae487b869e102a43cc265088d21de1748360898313043f6881490eb03e41b04873877e0ef4015487182820e5a437c421086621b641082aa90d703d41ae48698502113a24ec49d0a1e10ca152c20b04ea0a92251c2cd062a0bda0c2c4a30309219e025809090cb01340de447588ea135a239c03700ae03044328503091611ca432c14f01090c1601a830505e6218e41e806690c305d4072814490bf029c052840890bb034c3e6c0450f99216e0b6823f01f5021e0618039010d121e021832500dd0b5616a84188387066427c848703850be618b82f890b3017c0bd80ba90af0ae4227482b805e0c3c033882b0109214615082a30506214242ac3250259214e15a821e90a308ac13e484f840a087a3ecc17f0fb121361d5835681c30384083484b830e128e042847509451f761a787dc8fb3084c3ec484986960bf2421c2cd101f0d2c17b480b8756061a404c31705ed201e16682f6900b0c4403442db88be0b6a3eec2130815146e16682fe8a330b1c179451188ee1224077450989960aaa168c2d10831141e03288071015096e10982a284a7094c20a825a813b018404e448f80e2123a0e2c059038914160b28804810701c4041450382ca210a280c165101113fe19e880e89fb0c443ee406580aa0192033c05500cd01a602a8068826f01cc09b41c380b2070a043c071010d04e6039813885e7016c17942f180b60bc217ac05b05e9071e02c81c681fb015c07e40ff80ae03fa080c057020103ee02b80fa810b01c4042432d80ee0cb227ac5110a0112f628884bc801b142400644e18a1213d2244c5090911118e28c8462899b146427044cb899a132a261c4cd098512e626684b889ef13fc27e44df89fe137a24fc4ff093d13c62838502898f131c27844d3898e134a267c50509ed129e28284a688bf146c267400d88be0032405c0df00ae202a423c163108d207e030881e8ffb10ac3fe47eb80fa1faa049c0790125072603081c8865f01fc19741d180c207420e6c0610399072e03081ca839f01840e741df80fa077a0ecc07d03b1077603e81dc85f3018c17c410780be041a048c0790121023e03c808e80df0174037414580f6051217dc06305f50bf603182fc8fb70b4c3ed47cf80861f3a423c07301ba052409b47df88b61f7a17fc06305fd131640684c4908b0ebc161c17307410afe161844d057d139e26384e6892f146424b484381b603ea420c1f5019e087a41fc25f043d124e1a684929027083420645a380ba010c037459f871e0eda247c813010d11fe2cf82910b4511ee103821e813b015404e805508fe1424247847b01f5040e03a8102907b135423344e38a36138a41dc07d040202ea41cc0551071120604e848101f920e6033800505e120de0678061040602ea249c211092520d605380b9043520ce1088408906308fc001482f814e087a407c05506120bca242c4850139202602a80fc88f708f40e4446388f602720e2c463038916b614785ac8bcb0a442f244f980aa074c0198064895b02dc05a840889270fac206446f854e087a001c05508de13e425681c30012000c404446f80aa11bc249880e89a3142426844dd898e1372409c813013911f623e809c905b2084157408380aa02fc0418067105711ac23b480180c22002414c0b51051075603a81d48a3b0a3c15444bf8a3a12fa414c0a3043d209e06a821e904b080c10f4823832a0eda410c50f0991207e10181c8903b0ba41e7481b870a0d72400c203100113ee27d83ac9033107421a481787ea0f2a287c5110a1d205611382388fef109c1cf84548a43089c11b42a582ee0a9228fc5210a3e1fda255c509095511ae284846a8207015c04e8481020511d628d8474895f146c257481388f61464239481188fe027226cc50909b1203e032800101f51186230809c901b14242474481891e142423f446188c21202245c5190915201602b8033018a12a60328491813a2014233446188c2124407d4487890e12a2405c16901f5135628c84d4901303ec03288078916121e28c84668907146c2434463895a02742318482900b146423d4803814602941524801833e07223e2c7c508651ffe03182cd05f51f1e173835a853f10743e3429d853e02d414e41ab835206ac20c47fd870e1fee1fc84448ff303b409547f7883a11523fac50d0967147425947f385ca0d6a232c50f08ca13241544261885a116413084468fe310a422a44bb8a4212ea3f7c0b9074112d625a82ab08ca1322279c52109e5076e13c827b0462076a3f6c51109691fae10581d886670ba419947e98706115c22244fb8a1e144427d47e788520a4412047e584f209f403e81a10416076a3f1c45708951f86140827c8fbf0a1422747dd860e1a9217bc06305ed06962828490815b02b4059802a8347068c0d284188fb7018c1a282f68fb30d3c05d47d7885611223eac0a1015e065a3e9c38d08951f4620183ff085610623e7c05d01a601ba3e6c05d064601ba3e5c20708151f26144844e8f8f10d422987c58a161f0e290851e8f83115c1318391088d) (q (ReplayFast.packedGroup 6 0x59406d80c50062018c029846308fa118423384af00ca0c4c0df81e703aa1dda32dc14900c61c9c29687248ca70e141db44df857203b41a8c05f00ba04a2189c0630dfa074c3a4426f80ba018c02f866505721a3c13783130ce2059406d80fd101a12940648355030e051c0a7864f00ba018c050800f011e0d4433f81e50d090d46064805d00c6017c332816501b603f440684a5091a12bc030867d015e006403a81fb033a12040ea835104d2061c0a281490ccd079e050800f03ce023a189c06300ba0c4c09286a2862703b41b9835c84df0ae4189848e82ab02bc00c815504de0512247c0ed06b90c4e1c2831286df053c425431380ba018c02f8665091e1a8c1c5805d00c60ae4347805f0cca123c35181250ce2137c1d4836f01da0c4c2ca44df80c6017402f8665091e0ae4076822106aa1654210831386c20b5c21984df0625123e1b3837506f208842ca42b98ca6123c031805d05721dc434742b9891e0ae232bc06300ba19bc1818670860b018c02e86a506061a8215cc2b906091936181864c8cab0c0c3414653861e194a15cc11f0571194e031848f06121e6415c811f0de515061dd83c8891f0ae41ac848f0cae150402f805d070a049418486530cbe1952296c8bb057b0af442b448f8cae0ae42a0865d06aa018c02e865b0df21a1c19f805f0dbe01843748301003a003c09286e1091e0bb438a83c70a5a1b940e98504891f018c1ce848f0d820cc41ca448f80c6017c36f805d0cb61a1c0b7833f018e014c017848e8d0f018403186e903fe1bb437882b3117519761ac82b88caf0ae4031805d06b2195c18486ee8b0f108421942b98a82017415c87a50cba1e2c343830700c601741ce805f0d4619941d283670f72161a3c5c3090622018c3c547b9822e0ed237bc4350fea08e232ec0630cba0c2418886f68cbb018c02e865d0cb50ae63dc87a5057222ea3dcc7b90f4b018c3d2830911311ee622782bd1175197e1d4836d0b0d150641883090a8119660ce81c48a83197c2a08659106222e418880630f721e720e1c1d3038522e622d830900c622ec450c3110f152266188879c906319642a0865f00c601743d288310f72116c45d868490631e9418387b900ba116c45d86868f7b147c40c47b9822e0eda3d2c06300ba1a3c18386908ea32284453421b8162028410d4659870a150632c865f06b21504184805d0ea21dc6181868c8ea3196408f865e8cb3150418480b3015e017432c83a10d4d15063b8865f0ea21504031811f04e11dc632f875100c6017408f868e8ea30d6c2a0c355044216542a0865e8cb30d5411086590b2915062a0865986f2161a2a0c3590ee2018c02e801b0d461cb432c85410ea11dc6031806111721dc23a8c3110ea11cb618887b88cbf0d54180806300c2017400e800f0cbe1ba432d83050df21cb43de82ed078e1e923dec3550e5a0c14174858e8f4b1504372472d8cbe1c56031805d0cb60c441c286f68cbf0c2432f454183a6150232fc05d0cae197c32a81250cbb0c1c32e465f80ba017c0c0812b070a0174460865e8e070eec1e544df89be145234ac40308020eec1e7467983fe20c232cc3c710c9165e259823a8b230f1c0f581ba8b17122c07d4579883a1142046c08d066d1566165832c8a7f05a444c45118a22021229ec2710d1d0dfe02e869484430e2c110430580c60c14184830f0de50c16031805d0cb60c0c32c427186120c3c3cc422191820884031806100ba003c00d86a70ee61edc184827103a61e943a987bd04c60c140de427180c60174138422180c6017411085410a7e0dd4138c53b064e0b9429e422180c6018402f822108b2098413288c10ed6111c3cf87150856162a110c37f085a02c4057806100be0174131813104a609643ea82a104e208821bfc06300ba0dfc2bc832907f60fe42ac458b86d2162a2bcc37f01620284031805d0af20c1c188821f0d0915e62bd806300ba0c1427e8551038215f42158838860b0fd42cb83550b210b1e163830486ff10c405880a100c6018402e800f003615e419483fb037a087c33c86fd067a22e4030805f018e1cb4381836906fe133c26d472d80c2017c019870500ce0da423684cf06fd1bf603180610eb515e645c806300c215e41d586fd0eca231c39646fd80c2017c2bb83690e0e1bf4463c11706b922e6031806100ba0c1c188867c8b2f0fd41fd88b88ab315640e08596918b0b1c16c48c3851a09722c8c5570382164216dc2db08d1162e2c58555038214fa460c0b3015e0e8245fc2910fe222f615484cb0a5122061448880917702c4050821e8e8f074c3a348b98aa207042be483980c601841dd83f089b711b426d8309107122de140827889a30cb416c84d109c922d61f2889a916706ac0e448b183f6071a457c0cb00dd220e13f8882915b0e1c3f944f382e222320adc07900f6063c0ad437189e60dc2455c2390972145c21948a980f201f40f948a7844a08e2452c07f00f60e621edc3db0831228e0f980ab013e087a450c4b90a2e10d244fc209034e072a44ec203113506be0258092835b06b40d784189137067c0e542f9859a0be244cc0df090105de0bb82750289225e2128452912b03540b980ba9127080410d41d9840207840d081d891231cd43be879102e2081415a829a8a3f147c285486390c60bc209bc16901be04da447c03d01dd) (ReplayFast.packedGroup 6 0x4431480d90da10d21d6c207112908e611c813e8507060c1d640a983ee07d410a81de802f0a0c03d807d015202ac42880168ff70ef417183c88fef105c209825687d30fa420c47f5885e0fc23f8c3bf036a0f2a3f6c8c308c91f4e11387d28fcf03d440d433785d20cda3f2c2e306c109f603d807d04f91f4e147826a89fb00e427e47c581b603f238ac20f039514fe1b6853e827f0a3c15540ad827e02b42d9c715073102b61ca8397065e04fc056413d827a03ac087815c8b5f10bc3de84188b5b16cc2d685ae84ab09543dec22d0f790a8603080b105411ef6117802a8b670a4414a85b28f5f00ac079835c8bcb0a3c2f247478eb21d1c3404235846a0b423d2c3f508560fc23d0c26304a915862b0839f0abd1e7e0e087e68af30a3c44b42a180be02bc1508252855b0ab42bc4799870a0d6a3c5c34b06511e2621085768f0f0b7c1ad4785814a028c1514777840a0a8a3a6c39d07651d262158457071a1fea3a0c457071a0eda39cc457072221e2120c3c10481147e20e851e86e30dc4285473781ea21f211cc7ed04711cc617286e485ab0b5417f472d842222ca393c26308911bf637e83988e4b079c3c14715868e0cba1e6c3bb079910a61dd888882ab10a40aa433580f201fc19a401780f6005c37c470b83b609da0a0c28302811bf61a383a08df309e413d807d03b51bce03d807d04f51bc61d283ab0e7108ce39b83a90f5d076e118823300550506452887102820e641a381db07411bbe17486ed859e0cba374c3f508911b9607a838906c51a0e14c868287df0fc41f786e1869a0bda0edc0b502fe076a36fc0ed11551b561cf86a586ee06122c1c583086d1a5614684648d270a443fb468b81ea0d82343c42f078610622abc1830aad01461c4835c809b014402683608d0b08ac21684188d07097c1eb446588ca10d2157c2af06e606041da467f87b207042d5467d845610bc12c467783020aba337c41f086919b611282368cd704d41cb466584fe08ac14c82788cc7014c2a8466180920242284c5090a510fce21583f28cbf060c3a0465d816e0a8a32dc28510fd195e1c5835a8cab014c2bf456980a615a2326c69507a1192e1c487f2840308040ef464988ae113a2cbc82d08650ab61568524896b12d4453459587ea0eec2c7454187ea15022c8c4430cd9109621284508b1f10ac1f645838b2e14322b6c7c309bd155e157882108690dbe1b781308a3f147c2194549836e0f3a299c25f04a514b602985488a57014c299450f83060542281c42507a9136e06384da827305ac09c44fd8186021227cc0c31055020e0178082837701440dd421b8676086a26fc2910fe1096e0bf825a8993015c28144bd88ae1f4a252c03f115d123e1a7820d0175114e1a584a2880f03b41b04405833e07221ebc22b04a90ec610181ce875f009400981bc86ff067c0e6436f81c204ca0cec19d11610d4e21783bb07d90c4e069821e860b09f40f087e485770aec27e86a885770c2439641bb83c20f1c0d081ba857305e4071426f88320b44120c3c30055061620e818484370b2419641e7880a02e4203415588a6149425e84f5048210441eb405380a60c2402e815500be079c296866082a7054c04841858f8a11420aac26f070a05541aa85830666163a0aac01d02aa02cc197415583ce14b4137815503ce049402e866b030a0cc40aa805d0c92059415c803701820d541b7418580a6055402e865502aa09bc0f3812500a60ae4180805d0cae0c140b28443043622ec34a82a703d6193401b814f0182061215ac4c9055b143c40c426f891e0ae20f3c05305720174007801b02aa0c0c1bf868d0d02079c01b803b0c96164433b41e780ba055415c805f0cc61e94029826f06da1a040f3848d0906137c02e805f0cc6036c030867b015e02840778147070a065c15a82530d1608fc2aa426f89be055402e87a500c2017c34983af06aa08842ca826f0aae094c14687bc84df08842ca805d00be198c030867b047e1ef20f3c4df02aa017402987a50572017c33180db00c219ec42d808f0d260ebc1aa82210f7a16520aac30900a504de02f812e811f05bc1b680fc80a7018c13782bb04e2018c15d87a100c60aec13780610eca003c00d80c700a6119c27c888b0e99014e15d826f0572017c031871301b6079c18980c7055a0ebc3cf816f067e014c14683b103020284007848b092e03ec11e889104d2113c0aa828305021c9c0478137029a1b5a156c2bb00c61df415d826f0572017c031871301b6079c06382ad0f3e05bc19f805301620284429405380be018c38980610eca014c129879103fe08fc2958460855b0aec03181e700be1c4c189837300c21d941ce822106aa1654156828d047e094c2ab42ad80c61df40c08791056a15b41568821086d0c4e15c805f05760174076812e8577079c13780630576228409281e685770aec45d41e780c6079c39a852d0e61079e031805f03ce0c4c1a981650e150d4e13782b9018a00c41aa8187094a1224031805f0e16036c07741e780c6017c0f387130a5a1c2a0f3c06300c2079c3b2852d0eb5079e15c81470cb6053c03181e70dae14b436a41e784de0ae40f383138a5a137a0f3c1e70142003c048830f00c60cc43c341e7862602bc00c814504d2018c32e835303cd197603b87888627018c00c81ff03f61e140bb877683cf))) (q (ReplayFast.packedGroup 6 0x2c36584930d820cf427f810d07a60f72168c6a50a021afc168806706020c2436086c907ca0bea344c16d000a000401980fb0d66125444e84dd07a613fc34486c08e2f0d342568207114a0f7a37cc0c500cd1bc6271821a8dbf0b3440446a5818e0324352466b87a619aa352c6b10242191a34fc6c907c21b2a237c46f039512b625686ca8d130f94364456b8d5a069c35b819f0d6600a4010801b0d9613a43ec86c706da1b041f5856a89d31b2c35c846f09d119e60bd81068cb31964104465f84121ada32cc0d3040620fc35d4505833e222a277c2030d7113a627780bd01a6191c06a86b109d21ad405286590d8214140e5465981aa1ac4069864702ca015405e830909b60db407e86c708d6043435e85858fba1b2a282c029014e0bfa277c33b067a1b0c14b86c089d301d40b281fb03a6070c2828679047a0cfc35d86bd0d8e1b2c12dc2b304b511be1f086c887bf017406980ba87531adc12ac1e10431043603a81fd102101ae03581150752043435d4189867a0cec36086c30d96130414b4115822a1aea035c11100be0cf419d86c10d861b2c03f82d3052e1f6c0c4842f07d601ac12a43a9867204cc12782450d920cf436086cb07be0b520c4c33900fe0cf419f86c10d8e1b2c16982f700da1f6203dc65f0d72017406983a90d8e06240b381630d7a1abc03d87d90d95062606985850192016c19d80770756088427484ef08c6129c0fc846f03110ea6064833b07520d5c27684d90cb119ae20586ca8cbf0c1c2c2465982a20db41b286ad02261b12090c1210d75181e12586ba8c0b091c35d45ef863201122f6c0750cb117a611e85e78d6e1fac35745858d8a049c35d44c187be1b221eec89f0d6d09ae260826a87b70f741ed4089851202240b0458186060c2434f45738ae617bc14a86068ae70a4414785e88adf17b414a86048adb036c230456b869a0bfa178c00b05e115a614782910bcd15860698045808a01ba1f6c07900fa11340fa4239882a105c1f64227844e08e213ec22b04f9157e0a581868aab01f403d828104f5153e10f81f0893f0e6424f83948a970a042a581d70e15152e01581430df1152617585488a8f07d429cc0cf01210236174808c81ff036c07f4537907a054229ac16d0f8914ce06385008a6310bc12e452f8eda1c5c11f87948a4f0e6415c83948a3f0ba41e4451585d20d6a1d6c34f0759143e344875f03a61d2a27bc04f06b503f6019806681bf037c07e44df83462192269c28702bd131642c8130896f00bc033449f82f2051211ac029004e08d224ec765047e1e4223cc4d308f1114602183c903790e1e22b83b686f7032440542338de208ca1b8c3bb102d08260d3820903910dae0698824852f0d1416982fe850722f444b4229840e20bc3e54221860e21320c2c211039d05461a082cb05e100760a8801d04420dcc2c9839f030908862c0815186ba164c05980af0742018c030805f072e0a0c1108387084e05442a683770f6e1dcc38f836b06e21514435852f093e1f5432f854682a305442c982290442161432a4229884e0e5c09a80ed015e018c030805f00320ddc3db87730e3e0dac1b88451028e0dec0a282691156147c11481ff02da216c262829688a301841cb80af00be006443581450a6208ac25b825c870f014c2b042838506164a1bdc49d0a1d0a0e1cf8053074e212a0a8c37b0e6e05443ea859306f60884141837300be0174098843b00a620c4425437b8b260a0c1bd882c8507054426f8387044219541c482210b261454228852709ee0a0c4358538870f054426f85150b2602c405788570b1a10b415185550522014c42583870f2610ec3d845158b2615cc299822089bf054428a84df0b2614ce1cf856a8a2b164c26f8515073a0e5c09a85330306164c1ce841b0866143425f839f0a6e09ac29a4537851e14d629a88710abd14ce20d85968a2b137c2c9839f0a95137e2c98151083602cc05784330a161f0c26f842f07421454212856e8a2b106c219851509ee0a0c217850b0f86147c147853710e214ca26fc41b0866142c3e1854f0ad2137c2a245698b26106c219851509ee153c141805302a215b42b485508adb153c20d84330ada142a2b4c05f00ba0e2443587d50a6204ac11286de8a9f054420d805f00ba151c2a78569044a0e2443587d50ff222aa2c0c3890acb014c2bb41518b2600740a8837b86e60ddc1bd856186b615dc172858082a305440c2801c8a6710942b244b7851a147a24fc0af00be017400c825f093e0a640a2818f01ea04a224fc06100be14ca028c0f500a10e9e3f9858084d7089c1354151873a1a942c9801d00a6212c0a88561044e106c1d3885311550e9e057801906e60d74415839682a3164c029884b10ae0e74352801d083621c429a88630aaa089442988a7115612dc1d3849f0cd60542431c06100be0a642994857873e164a429c0ed00a11a962c9854b073e1a9400e43718a3e08fc1b8858688a3106c228401d8b26014c41682211182212c45680b3003a2146197839490970e7c2bb483180c60174194482d80a615fc1c485858fe61612415c0f5028915561cf85548f8f0e243e3482380c2017c20b841304b11fd6031806100be10bc3fa841704b91e961dd806300c21e923e0c42d0f81118602b84609043116c4114501861e00d403344db89b60c240d285010016) (q (ReplayFast.packedGroup 6 0x13d40f380750bb610b42e8841b071a16ac0e083d90bbe0fec39083690f7d01ee1c1838680eb01ac2f1806502fa0e0c3e080e106b901ce07a813280d701941ce82ac80d30eec40e406580ca115c2f1841d08b6174c21a851709960abc032845b0ba6115c2f1841d0b2e06041c283b480cb0e141d9403980720b6423c808480b30a7c32a405782ca061a023c3e1030900ce0af804702b900b60238090803f17942f540198eea1d540e986aa80131994441829901ca227c12e40078b020c3c3514003819e07944494001800208f400486b500d61ab404e86b910021acc274865e800301ec003809d01ae002435a806b0d5a027400086bd00061adc27486b3033e007a001c0010d7a002435a800300d61ab403d8647000e027405e8019034e015c3578507005a00cc35981e10371000604e80090d6a000c03586ad00f6191c000809b013202f434486cb00ca119c1f5858a80af05dc044827280131aec03586ad00f6191c003809d017a00243598033000207fc35e86b9056607ec35b8003003208640f186c900ae08f428386af02c205da02bc267088604aa004c00103fe1af435c82b303f60ea2001c00100f6191c00186b503fe07ec0e986b90d7a1adc35986bb05660952001c001013601ec32380030d7a1ae402b80588007000404d8002800f027406a86b88003062400480010d6a000e302806b0d5a027405e80a500f6191c0e481cf0d721b2406a83e50d621b042b584da80031ae4000800900d61ab404e80bd00f6191c06a86b102ca000c35d823d0566001c03a80730bcd001e03586ad013a03543588165017a029c03d864700aa118c2548467006a01a440280eb0d7d0006004806b0d5a027405e80a700f6191c02a81d30d721b2435986bb01aa0acc3588165000e118c408846709b2140408686bf000a000423081c109fe1b7c360400780d61ab404e80d50d62059403a80730bd2001a086c09d017a029c03d86470a02019c35f831101d70c2436284a30d81002603586ad013a02f4053807b0c8e015435e816d0d7203ac35a823f03861b2400486b281d71ae407586bd00b301ec32388010d6600cc04e805900d61ab40b680bd00aa207c10486c903521adc1f1810d08d60b42081c0a5039103ae07586b50d7201ec02b864681d708f403586ad0d7a05b404e80bd014e01ec323805503861acc36486b90013001c231881108c2119c25580010012140403381c70d7e0c241e982f90d81001e04e806b0d5a02f403d864700ea001c35b80fb0376069435f846d0a0101ae35c8019095a041c03581390d7901ae04e81030d820064256810700d608f405380a5022a1ad4335809d017a01ec32381ff03861acc06a86b102ce015416386bf0d9206ec07586b6822b00642568607020d040e08a8019095a041c04e80a700f61b2c35c80d50266093c12284c105a9027604e86b881d70434255819c81d3082440081f4813b1b2c23d82bd0d7501ee03d86b8812f0c741f2888705f901ee45286cb02421ac42568717012e1b0403d86c2812f0d2410383de812b0cf4181851880b30ec402bc6bb047a092c123824d04861ab41ee86bc803f080c124401982d61b0419e801900ae1ac200cc01f00321b2c0b786c7075a1ae202bc09702861a9402b80590d5a025406c81650901025e35286cb00ae025c35a80590d5a025406c8213041a1af435b816d047e040a02bc6a502d61b0402c86ad06d21b140b786c700ae059435883050d95015e07486bd040a09b402c86ad012e1ad404e86bb047a03a435e816f0d8e03ac3578057012a12b423e84af03a206640df86b905661fac14d86b704d207520ccc0970d6a03ac35780950bda071435b819904ea1acc0ec86b883a30f4c2c240e980b21ab404b86b5047e02760b786c701d61abc12d805904361ab204bc4ef0d4a03ac35780e900b21ab404a80d9004a027432381210d62059436580970286074411e8460813b016435686a5012a0364012826d013a05b435e802504910c161a7884484db05bc36380eb0d5e096e03b83930d8505be36586b900b21ab40b7816b0d820db404a80d9040e1a94240814381d61abc01280750d6e050c0ef40eb8d721b2c07586b500b21ab40b4807302d61b0404a80d90d4a0cf435d853f08c21b1c11e823f04b61af2075c1350d3e016401286cb0422074411780ea849318140e4421b81b202542304205840a1ae20b5c16b09821b2a0b5c02705fe0164356809501b20ce41a583450d8e1b0c0b780770d4a120435280590d5a015c19c834b0d8e05bc04a83450d8601dc2318467004e0d9c17d86c5062a0c6c35f85010c8d016602c86cb040e1ae202cc6cb00b21b2407383db081504e612486ba80b3039402c86c106960d141cd405982721ad4352833900b203943578073012a1b2c1a783490d8e1b0c0b582cb090a139c19641398c0e00940e440958d9602540fc802508dd025e1f383e8812b07e436584090d6a07ec35b81f9004a077c36583490d860d3436082cb069e1b1c00c81fb0d6e1ae40ff86bd012e025406c80270026007c13481db04ea09b435781390932126c273821b0d7e0c143598199001a00cc323885d0d9108b6116868687d705b423580570d4a043435b846709aa001c005846303fe1ad435c86590c8e227c1e983eb09fe1b021eec16d00ae1a9434482d108ce11ac26a848b01f6) (ReplayFast.packedGroup 6 0x166007845b032a167a00cc3910031006e1c28019801e017c02e81950261003e00c85430036003c0438099003206f402c826301620284030805d043e0ff428740198032018c02e838905ce0c9a02cc019013210bc02c83f710710166043809900b2098c2b8859b08ca10842c4405980c2026402f828d0a6200643fa83f7045615c414785628033021c04c826300a615c4030805f00320164146853104560a3c2ae4019810e0264131865500321004029857b036615c4030805f07961c0c20b84130afa097420f86948033021c04c852d04c61954029853b001e006c04d809d0afa19bc20f850d0a2612cc27882370a421044111855d003206e41ea80530caa02cc02f82ad00b20a340ce857710260db43904019816602c4030805d081a006204ec053085e20e42bd409b8ae2021c04c852d04c619540298401085e026c11b84b90a2e1e2421a409b80c2017c111840f0fd9026604e8053013215fc29d855101620284030805d013602bc10f850e815f014c2a8852d044a14ec2b8800f003606cc0de866d0f4a12c42be84bb0f3d026e0298577010e110c029853b01620284031806100be087c2bd87a5013615f204ec09d010e099c3a0801c813b02740438117015e028440d8196813b017c02e838901ea04ac0c8801c81370704382875b06d21d7204cc13f010f026404e80af0142017c02e8389010e04c407a8196813302741c783a7017a017402f809d071e04c40c085710132018404d854504a60a340a140bd8132108402e805f013a0e3c0988181010e03b403080bd04a6108432586f7044a154a05ec571051a203204cc09d0132017c02e8389010e04c407681810b1a02642a685710136089c2ad856700c2017c129867d051a05ac2ce409b8ae202c4057823d05220a8c04d409d8ae202f404c86550206164c1a8805300c6017c02e813101ea0dcc295857703060274380836d0e69040e02f805d070a04c205ec10305ae1e6405780a10179040e029857b0ae2026408181110302017c0308253051a195402985770232021c1b9886e8233014c08c85150ae9044602f805d06a204c41c2835901ea164c39981830a55040e08180530af6044408c836105d215d2088c0990caa014c2a8842306e610cc28684b306a203b4453852c8207014c2a8857100be0174081828d025e04c429680ed030212d2081c0530aee15c4148809b80be026c38883690f2502f634581968133026441186850541026e031806100be02f204cc09b0132198a080c42b088d026604c83f9016202cc20580a1043e1e0a04dc571016202bc15180a1043e0a443bc4099813602c405782a3013102f624e871a8133014c04c8550813712f400e409980c2017c297409790c21a0c4424095882e10541f8872d0471021e02e813680e30efc0cf83ca80d7010c0cf817700de0294053889b00d6025c403819880d7010c0bb806f00d6029c419406b833e010c0bb810300de029444d81870a0a01ac1b9835a80d701ac038811b023a1e72038c06b02ee129403886db024e1b5a038c06b02ee054c39f806b012a010c0bb819f020608f423986fa80d7010c0bb819f020601bc052889b030e141404a8099008605dc03780a51136067c08183d3017a1f3c0a984a500d604743c7406b847a01c400086cf0da601ac2644071867a01c4043872f0dd605942b64095808605dc03780a51136067c081818707a61f3c0a984a50202026c37f86cd0e1a04740de86dd078e053c38484fd08ea0252080c09b0e3a049c389409b82ee1f3c08881130efd02660bb87cf0f1a0264021817700de029444d819f0206061c1e9823d02a6040404d81a50e8604740de86e3078e036c39d806b01f506960bb84a5008601bc0cf8103014a226c1e981a5023604743d341a5847a06f41e381a508e6132436c806b80d612520d2c0010dea021e0438094820305dc3e7870f02221e0a04dc09b013208f41b48101092a137418382f4833b0a0413b417782ee067c0d2819d0332067c021805d06fe072c08281bd015621cc228419d834a05dc0cf819d06fe1c540dd811b035106ee0d2819d06fe067c38a81770352049c1af41a98fee11420cec1a50339069e086835e834b01b4243817706b506760bb819f0333010c0de83bb08a106260b88196830f067c1a981bc82ef010c0cf82e7037905be02181bc809301240de4075814e01d2043c475010d05b603e848e8207040c037416b8a12225a0b4c2b906b9058e1c2851482bf03b443b415d859a0d6a0a9c0d10b45050e15a82aa827f10c4133413988fe0a3c14a85a0826707fc0fe87568243052409f411581ce19e2086c0f101ee00aa060c1630181002611780088027009400940eb86821562056c079106d008e05f84b68023008c00840a9850a02a200bc3851041004e00980ac8023004400b40cd819a054a060c0c10abd037e0b480de81cb012c167833105d9038615882b7089d001e00383070b01001e003830d06221a72003c0070f65035e1c184570765033e10781ce813b13ec2c340858656146c194407581460e82032c0650baa0e243f985d680d7137404a406580ca0d542ee406580d6178c03287c10ba1019603a806b0bc601941ce8739117e174a03ac06b0bc601941ce841b085a10ac2e885db0bc2109429284f500ea1754177867e80eb01941ce806b0bc610ac2f084250a4a)))) (q (q (ReplayFast.packedGroup 6 0x5f41d0811d869e1dba084c03506b61db418080350ed2056c1728323062e19ec3b280270da201440164027804611c4263811d06d21c1c08480270e550476011846d099e119c245816306fa1d9c1d583a50e561dac084839302d61c1a01ac38906b21d8c0c3811d0cf600d4299846908be231416c876505921f6c3b34187861e047433d4183861e00d40bbc53305920b6a0b1c30b02c505ae06f872282c714dc011409d867e1dbc04e876a82b7217c3b74141862e1db209ec33b0ecd04ee1b4810b0e0d04a623e81650227044c3834121885a1e82082c42b0889040e21586e881730eec1fa842b07de101405c821105ee165207cc4cb0a3903ce3c2884e81c703443e640e1899612e426181208003000403340b1889a0864414805903e902be40e8008811f122c26a836d06860bc404740ab817220ba054c209076207c2050c8070f39004e17483d0802310043f880110ff6006c0788105031e004c0b5409f86b60b8c05e409b90aa04a2008c4010fe20a140db864d0796062c0258413002203ca038c1a300e102661c2818305c60d6a045c849052e0e52044c089077e147a044c197017a21da038c1ad03a1004e07a808880230a641eb400983f6002400883bb079e1524009401180120794008807106c20d6c34580930a4e047408f85c305a6070a038c1fb001200ce1dd82eb00270b8c45280b0802307ec004822b085100260048177006500262188009006601c422e87c9114a10c40388009006607ec00880f50fca004c0dd80f9003602bc04c813b083202ac05c80a703ba08740d88401049a1e02008c011028101c63f380328023004405482eb05c6069c04d4033806600242e3808b05ce01c2045c62f06f21882019c03305ce00242e38071879e027c1df83bd020500ce00484370a2e132c28984f10a1a12fc25980650c6a171c30b85a70c5e188409082ef0c16140c0c6828105d60b8c0b181d104ea02ca004c7c7001100660cc835d06b60b3c0494009801207ec21880330c9a0b8c17580a10026229404580b1003100ce004801700e220d401980ab81ea1f94070400980e207ec00483bb0b8e085c1e78867050a07d403e83bb079e10bc2a480aa801301c40fd84310b8e0a1410b82150c9a100443382eb07961fc40fa841303be01f400480ae81c30e8442840ab85c6026420c407183f601c41dd85c7050a07dc1e788a90096061a038c0e101c610c40fd84010c9a0f2c038841708260bac07a810502b602aa071c1fb0862171c14281ef027a0a140fb80e30826006209ec4010c9a1fc40c8407180e20f2a071c00904fe09f411580ab00961932070c25f03f5028614387c907da02a417182eb0136075c0f780e10141026e043809b00360d6409e40a9879e038c1b0408b877e02bc04580a883cb0b9c0f241fb8f8e078a0f2c3f70799040e1c4810283c7078c1aa862083c718c40f0c0170221076e0eb81d0832302a40c881de815702bc20c409f80fa01e404f80ab0a9d02163c5808483b315a42b741d58172197200fc01f052a179430141d18a8e07ba0e5c6fd072d07263dd83090d55071e0e3830d06221a820e3c7b5061e1aa20e2c1c5038d00be017867a8203116408041c78f3a0c24348402f86121d92000c031005e00020e1c1c30a79071618883070d1d070e1388770837f19d42c8867283770bac43a416381f20b3c1cc4111822206fc0b181c282431f4c0908814822306fc0e181110bfe0194174815f0bfa06cc1bb81ba838704442fc41bf822218020ddc4070b05057e19a8877103a03c407b80ae822304440af80650846089437b80ed10ee171a0afc1110b9d045e03e80791145044608b806502220894211815f0ded0446088861f0846019411286f701da16a440d84230aae18fa08bc1bb084610d428684b300ca045c45341bb8c2e044421185a70aae18c2088c423037610d428685170966132c0df811100c906fe3f38423037610d428587c30c621a4c31741bb83761f9c30e41bb8c2e1cc41aa8612831b0ee41e74089831a02220d4c4310801069e20087f081f316cc1cb40f383ea08040fb40e381f203cc0574073870a01ca013c0c901c5004e0138012832f0ef40cb411584a20452071c33d044102ce2aa80b281431bcc05040938a4e0cbc05b80e3012500ce0518032834b11340f7413d851204f20b6c16d03dd0666293835c832f0b841e4418b913e062a0cac0b905fd064605288668317072c10181ee830f0b8c0584183817a206a0bbc2e70dc905b633081f280e3105c209825904ae01c438a412b87120d74095835a81270e5c1a385268067062c143813b0066024c269416b825204b41b08389008905561ae835b05be02f20a1c3c3078202f41ae413f83de01240f9413789ee0d72039c19100e504ae16e80bc82330654329411781da206a088c8a701da19dc440410d908207ba007c00f02d9040e00781a6817b003c08640bb801e0902059c00f0a9502c600785ae815f003c43940a1801e1c2a04ec00f0759026e00787ae8133003c3de4087801e076a031c00f04dd018600784f280b3003c41d4053801e2232015c00f0fb1007600780ba8037003c015401988020f2a007c01b001e099400d80190039006e02c865500b2159402c8421003a003c00d881b04be03b4029852d0ea2154202fc7530d4e074c3b9405980b2007202ec1c102a9) (q (ReplayFast.packedGroup 6 0xb401e862700661502016c627007a00b401e800b0056188c2f886250c220e7c45f402b807a00bc32d802a805f16d4030802f00560f4c01e80650b4a184c02a860904560a0c146819d113e0482017c02b005e1882030c5f300ba0a44309402b80c200f415383d305060864148802b0b7501862df800b007901562bc80e10a5100f6313862b10321434259862110ee03b402a803c80b7009c20040578c5a176402b84b90a2e18ec28a8373086e0e2c32240578c7621dc076823b00ab06cc0af404f87ea10ac3f4404d809a001a013c065077610bc40c850d096602bc0d98026809b047c0e1404b813e0d72022c0b5020d010602080d30f0101060378041008a0d82024c20b00fa01842624047885a1c9a005c38b001500ee01d8064801b003415f403d8476019201cc04d0379003e00786968063067c024401785761ffc0e3400b84ca11642258261001600c400b83fb0be60d5401c401786b6002c22c84470826105422582610fa20b942fb400b802e0d6c080845908960984005803d0382000402383b10f05002e42e80e300961f3400582be807b00f422c844b07f616d4080835b0ffe071201ec01708b2040413085b90382000401e82850b9d005e32d84590896040400b83fb0b99005e32d80170202172c080865b06aa1712025c85d01c60b1201ec0cf07620b0201dc8150c1900e628a85f480330e243f98018806f0dfc0544035866a0222018c459023100be0468626805b0dc41fa87fb017100ae1318724804f08dc1118418803b0ba432b401187ea0412007c1d30e9d003615281f2801709fc4014005862e1ffa000c0010ec600340a0800e8003003c18080050dce002c33d8031000205dc3b3400f80021d9c007876300160042007c00d059a1b843b7400b801a015c005800506c5002e00581230e550036005872b001a043c01b400d8eca002c3958707001e00341b481230ed100363b280010ece0b2c1a0800d003a1232006c0010ece1d94383802702a20c041658341001e001437380db00b601dc0ad80ff01be14d411e87230ec2168c3a2803b065a1394006819b054a1d5a013c0010ece0b2c1a084d7003b138c196400f8cf600bc00286e7006200043b38765018e019c23384cd01d5002e005839d00020e52005c0010ece0cec005876b005a1dbc015876102ce002c3b4876b00021d9c03b80050dce056c00e867b0062031437c803d08da04cc253800f0756009a00ec76f00561d84005876b030200140ad80c9006a00740998039001d00d63b5805b0eca063401a8762807305f4096401d8ed61dbc1a7802b0ec2002c3b480050dce056c01c86d100f2012c0a4872302f2007410387588097059c000876700ee118c250837a807b015424886f8806b00043b382c9000a1b9c01e84d080571dac0ad80390da201e4015402d8ed20c0418683070ec6210c3b2400b8ed6002c0168035007200bc25286d0806b0014373876b006a19ec01880c500ce119c24b848b00021d9c00587650682016c03b80390da2013c38380db02ca03ec231804b02f205fc39187610526211a027c76b00721b4403c800b0eca001437380350cf600c4062806708ce056c0be804b02ce1d84015c02b0edd012e03c80010ece0d0402d807702b6118c0fc811d003900d601a802d02b6011201ac0010ece002c3b2834105961d8c01a846900960bcc02d80770a66032433d812907a607e443d876e8097135c01ac0010de21d9a016c02d063e1db2016c76300021d9c3b683250023060c33d400b800a114c1b04001800200141b04001806e0014373800b0da200b43b280350186053c0a6872b0e46048c33d802f0002119c0878707011e013a005c0370712056c19881af0096024416780e50f92001437380810cf600c40a38037005a1d9403f8309018e019c233846909aa120c07780d90016036c06e801b09fe1c1c39187f107a605d4083843d00e6004422e40818096056c01b832100dd015e0ad85ee809f0e4c3b54039800a1b9c0a78034806f00141ae40358eda00dc01a815b0f9900de3ac867b000a1b9c01b80db0e0e037439180350102020c180802f06220b343b482fb05ee2214087842f106a02ac04b828902c100de06180050dce00dc2884035800a1b9c01b876309f213f433d8477091200d41868769007203ba01ac763000a00d43734039800a1b9c06d8112806b13f423b84890186223c0058038805b0c543ed4027800a1b9c0be817302f21c1c39587230292015a002c00502d5008e198802c800b00143b280350ed20c1c07a81090746056c027867b018e009c276846b09c21db401180fd07021b443a28431005a0f1c1728402804f00d43b48307027a009c368404f8eca00d43b483070276188c191876c800b00d43b482cd000a19ec18c810b0e0e062c0b18622800b001436880350ed20c440118471098e11b425380bf02120e8c1ab833f06761dac3b3839300fe1c8c3ac80c1013a1caa002c0350ed203d40ad802d06621d9c19d804f0cf6031c188813d09da13ac23584e300ce0014196404f809e056c18c806e827b03d40ad802d006a1da408483a3018e0c44198813d06ad063618c884283170d9c407876a82d700d41ad416382b60c3418887630cf6013c0374109806a04240b1876502d6061e3ed839482d7210c1ad4163806a1da418381090c460d941b4876b0e0e) (ReplayFast.packedGroup 6 0x1de2007c7470f0202bc1d74001802600b4001802b006200dc07f803300c2003c0004033801600dc08c802d06de03ac44281e900660e5a01bc0310026002c0168005000600ac01b87470f0202bc3c183af008a102a01bc1e700c100c6009800b110a001414086f304f208c4095401380162214016811301fa045405f80490fc1002e0168013022603f405f82810132013c0988053025e00c4005815903e5004e009802b03cd00c614080ee80271e0c0018005006e00043cb802d023202ac01c8059033a105404f80c907421a5c00980a903a602bc3a781eb0061004e02e80128073046406a836e806302ac08c8059033a1054118809f007202c2016c005005600b408c80ab01fe034c08f8059006200dc0ce84150462027c05480b1015e05ba01bc7970f5602bc0854031805a04240f68033006222141cb4031800a192c002802d006e02a4069803f023202ac08481ed0066047c01580ff00b214e4018827b009500de016802b01fe046408f80ab021207b401980d300b210540ce804a806703bc0334031910a03340ab809a805b00140168031000a036c22681f7019600fc3258081012100c6002864b0062036c22688a9000a01b401981a1025500ce06d844d010205b2018c005005b0c8c1ad40058056001400b804d0f9e158404f80db08260f3c1ff4005800a00ae06080e10166027c02380298156013401e8033100e0152001c0370006082401580290182040c04f8031034900a601b800300f207340678029030a01d400a808f0f461e9c3cb802d0e31000e01b80030057046405580ac800700dc00180c3013e1134054802b00b5000e06180a9113e000c0204037806e030c04f80a9006a1134032889f01660f9400b810100a901960fa81f300d6080c44e88b50166015201bc209006e0304081809f089a03a402d4061823a1e5a027c17102f604c2026c0ab0099011e07080418166005a016c369003d00ae0578017806a011c0158041002e024c3be4017806a00b43bd4005800a005a023c047006b1dfc01a80e10166030404f80ab007a013606987cf094a02c201ec03d014200ca01ac1e70f4d00a60e681cf00520652002c033007a0014027879c806700d401680330d1900d63cd80350d2100f6015803d0d21012e3cb805d003d011e0198680804b0094019802b0d31009634d803d0f59008604580a7014600a40128021002a01a41ad83a110d60e541cb81450096011c07e808d0dde0192025c029002a008401280a310d6029c045806907420e5c0a28087072a0d6c3778025004200541ff80bb0fa100260308033007a0022021c043009a052c394803d0cd1010e025814b0085022e01480a705ee022c06880a7014a10240128021002a005c05d80f28117022c28a819301a2001c05382c30dda0e52045c3ff014e02940128021002a030405d822d1166102407c401b914a006c043808b01bd02161e384de803b03ec06e80850f71002e00581888013007400440138016004a086c00b021901860308008808f011c00440118022002203dc07b0011047e00587768163002c05840b981720022055c00b0155047600585ac8233002c41441038206002208bc00b022d044e00581d48223002c0ec401f8016007a087c00b0271042e00585728213002c189410580161702080c00b06d503fe005822881fb002c3c240fb8e92002207cc3f3001103ce2c7800881df192400440eb8016209a072c7fd0011038e3f1800881c31f5c00440df80160a2a06ec38d0011036e225800881b3111400440d7887e0022064c4570011031e21d8008818b10e400440c3885a0022060c42b001102fe005829c816b0fd400440b387f20022057c3fb001102a62248008813f111c004409d8882002204cc00b01e5025e131800881271f340538806811f00a4046c08703ae0672045c35b05c6145409b835d036a024c14081da8113210c0c3408387160022040c737001101fe3ff835a80fb035c00440778e9a22fa005c00b001101d60e781cd016a0094083405d8e321ea41b387a680af015c2fd805d0b6d01ce08d801680df0024222842b002d01a61c3800880cf02d43f74065805e1722030c1bf005619c202dc13f033e069202ac02b009f00cc347404d8db600f4328404b805600cc3274043805600cc333402b860e00aa01ec309005500d6187802a80670c44015402786ea00aa009c013052216c200ec73508861cf200bc01700550036032826b0c19002600680090c9600ac1c283550039002628a80090c8500760048640801b18dc004c0090066192c00e800c8013229401980090b8e06d404c80330f8e00cc004843100560034013808b03ce10043fd80350b46072201ac0a7009d00ce2e78035070a00d440c86330b32145c26587870fbe187c0aa82a90066005414680b30c1d00d631f86d50c79007632584310069001e00383270055004e30c8615003a185430c861b0026003401ac05b0069004e3258614801b044402a81e1009a004c01e88a50f9e010c25281b902a601bc142804b0146049c00681ca80ab0784009804d008600f401484a500de029c19b804f865e01d41ca404d807a078c43b82e900560ccc3ed804c802700f400480690352004a01ec1110b9e00bc3ef863e8067206407c8516805f0d54015402d861a00ae0158627005a013c01e402d805a00ae0158628805b))) (q (ReplayFast.packedGroup 4 0x32001c44d0006045c0034003800e000c09580150006192c226801b00a201c2001c00b089a00a400d8013000e045c018802d028600bc001815d07dd00c60148013000300041ae402f889a002c00381170052006c009802d0286000c1f8402d80521f1c38187fb01710046072800f010600441db802f0c71000603980008057046c000402981ae000200ec0c70001006e062800080270274000400f8002049446380008017025c00040078002020c005800f06c6046c003400f8002003c17582e300260f1406b80c701060d7422780f101ea006c20c400f8002004c06b800f0106025c2de810500ee1722005c00b0026003c041807f016a0074421807d0b910076041835a802f000404188c700d1004e0008013002e206c08d801c802f004c3e3800f0b91004e041835d06b62294044800101060d6c07b80f10236025c0378073018a0254031400f805e002e3e385ce800b020c1ae400181060002001c44d0412016c10188010219000600280030016038c057800101921d32005c0030f8e002c000c0010b7a22fc082400b800200d41d285c88007000406180a9015e173a000c0010186000c04f844d022e002c0958081002a01c2005c0010c96000e061809f0052005a000c003000a00b400588850026000405b80ab020e039c45b800f023a) (q (ReplayFast.packedGroup 2 0x92002c35b003a001400f8027114a0d7404482350056021408e80f501e202f424f810f004206ac011800d02d2010c004400d800a0e7c02f4005800a005c0884005801e01ec00280030022015a002c00f00f602fc002808300f60e5c1ae813501da0032002c39d084e115429184b3007603b4002400d8466) (ReplayFast.packedGroup 1 0x40018869000d0006005800f0002020400c40018106000c00280d901820002002c35b000a02fc1ae80890056)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14113 : (runProg 6 (evenMask 217) (s14113,get4 s14113 0) p14113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h52 h54 h56 h63 h64 h76 h84 h90 h106 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u118 := (R u54 Z2772 54)
  have u55 := (R u56 (R u54 (R u40 Z2881 40) 54) 56)
  have u24 := (R u56 (R u54 (R u40 Z2894 40) 54) 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s14113 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u71 Z1158 71),(R (R Z2717 u84 84) u120 120),(R (R (R Z5495 u50 50) u53 53) u117 117)⟩,⟨Z247,(R u126 Z1535 126),Z3386,(R (R Z6829 u24 24) u28 28)⟩,⟨(R Z518 u12 12),Z1818,Z3787,(R Z7192 u28 28)⟩,⟨Z758,(R (R Z2268 u12 12) u42 42),(R (R Z4518 u38 38) u107 107),(R (R (R Z7695 u24 24) u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z29 65),(R (R Z1234 u84 84) u120 120),(R u57 Z3021 57),(R (R (R Z5659 u38 38) u53 53) u117 117)⟩,⟨(R u71 Z319 71),(R Z1603 u127 127),Z3469,(R Z6861 u52 52)⟩,⟨(R u76 Z589 76),Z1859,Z3881,(R (R Z7292 u52 52) u55 55)⟩,⟨(R u65 Z843 65),(R (R Z2452 u107 107) u127 127),Z4953,(R (R Z7752 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z63 65),(R Z1363 u28 28),Z3116,(R (R Z5848 u53 53) u117 117)⟩,⟨(R u7 Z336 7),Z1654,Z3593,Z6894⟩,⟨(R u109 Z635 109),(R u7 Z1990 7),(R Z4162 u84 84),Z7483⟩,⟨Z926,(R u121 Z2547 121),(R (R Z5241 u22 22) u50 50),Z926⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1427,Z3324,(R Z6753 u24 24)⟩,⟨(R u65 Z415 65),Z1744,Z3661,Z7075⟩,⟨(R Z704 u110 110),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),Z4394,(R Z7588 u28 28)⟩,⟨Z1103,Z2646,(R (R (R Z5408 u53 53) u90 90) u117 117),Z1103⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u71 Z1167 71),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z5528 u53 53) u117 117)⟩,⟨Z287,(R u126 Z1546 126),Z3415,(R (R Z6837 u24 24) u52 52)⟩,⟨(R u76 Z573 76),(R u40 Z1825 40),Z3854,(R Z7240 u24 24)⟩,⟨(R Z783 u12 12),(R u106 (R u76 Z2283 76) 106),(R (R Z4598 u50 50) u107 107),(R Z7712 u24 24)⟩⟩,⟨⟨(R u65 Z33 65),(R u57 Z1245 57),(R u63 (R u57 Z3031 57) 63),(R (R Z5698 u53 53) u117 117)⟩,⟨(R u71 Z324 71),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z3498,(R Z6879 u52 52)⟩,⟨(R u76 Z593 76),(R Z1869 u104 104),Z3886,Z7379⟩,⟨(R u65 Z851 65),(R u40 Z2463 40),(R (R (R Z5043 u50 50) u53 53) u117 117),(R (R Z7767 u28 28) u55 55)⟩⟩,⟨⟨(R u65 Z67 65),Z1373,(R Z3121 u122 122),(R Z6720 u24 24)⟩,⟨(R u40 (R u7 Z343 7) 40),(R u1 Z1666 1),Z3616,(R Z6899 u52 52)⟩,⟨Z653,(R u71 Z2019 71),(R Z4266 u90 90),(R Z7515 u24 24)⟩,⟨(R Z964 u84 84),(R (R Z2607 u118 118) u122 122),(R (R Z5292 u22 22) u50 50),(R Z964 u84 84)⟩⟩,⟨⟨(R Z166 u12 12),Z1447,Z3352,Z6775⟩,⟨(R u65 Z430 65),(R u106 Z1755 106),Z3689,Z7100⟩,⟨(R u7 Z716 7),Z2198,Z4422,(R Z7593 u28 28)⟩,⟨Z1113,Z2657,(R Z5425 u50 50),Z1113⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u71 Z1174 71),(R u57 Z2946 57),Z5593⟩,⟨Z295,(R u63 Z1560 63),Z3427,(R Z6844 u28 28)⟩,⟨(R u76 Z580 76),(R u40 Z1836 40),Z3861,(R Z7248 u28 28)⟩,⟨(R u76 Z797 76),(R u76 Z2287 76),Z4654,(R Z7734 u28 28)⟩⟩,⟨⟨(R u1 Z37 1),(R u121 Z1279 121),Z3071,(R (R (R Z5734 u38 38) u53 53) u117 117)⟩,⟨(R u71 Z328 71),Z1634,Z3563,Z6886⟩,⟨(R u76 Z597 76),Z1957,Z4062,(R Z7437 u24 24)⟩,⟨Z859,Z2499,(R (R Z5093 u84 84) u107 107),(R Z7792 u52 52)⟩⟩,⟨⟨(R u65 Z71 65),Z1379,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),Z6727⟩,⟨(R u71 Z365 71),(R u65 Z1695 65),Z3635,(R Z6961 u28 28)⟩,⟨(R (R Z675 u30 30) u46 46),(R u40 Z2035 40),Z4322,Z7548⟩,⟨Z969,(R (R Z2612 u118 118) u122 122),(R (R (R Z5323 u53 53) u90 90) u117 117),Z969⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1484,Z3359,Z6786⟩,⟨(R u106 (R u76 Z470 76) 106),Z1787,Z3696,Z7138⟩,⟨(R u71 Z739 71),Z2212,(R (R Z4454 u53 53) u117 117),Z7614⟩,⟨(R Z1125 u118 118),Z2663,Z5449,(R Z1125 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1230 u84 84) u120 120),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R Z5619 u50 50) u107 107)⟩,⟨(R u7 Z314 7),Z1580,Z3445,Z6849⟩,⟨(R u76 Z585 76),Z1848,Z3866,(R (R Z7256 u28 28) u55 55)⟩,⟨(R u1 Z814 1),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R Z4680 u50 50) u53 53) u117 117),(R Z7741 u28 28)⟩⟩,⟨⟨(R u1 Z42 1),(R (R (R Z1311 u28 28) u30 30) u58 58),Z3104,(R (R Z5796 u50 50) u107 107)⟩,⟨(R u71 Z332 71),Z1643,Z3570,(R Z6890 u24 24)⟩,⟨(R Z625 u45 45),Z1977,Z4114,Z7458⟩,⟨(R (R Z911 u84 84) u90 90),Z2507,(R (R (R (R Z5179 u50 50) u53 53) u84 84) u117 117),(R Z7828 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1391,(R u126 Z3303 126),Z6740⟩,⟨Z387,(R (R Z1734 u38 38) u42 42),Z3645,(R Z7015 u55 55)⟩,⟨Z689,(R u106 Z2177 106),(R Z4346 u50 50),(R (R Z7578 u24 24) u28 28)⟩,⟨Z1070,(R (R Z2638 u52 52) u55 55),(R (R Z5385 u90 90) u107 107),Z1070⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z1496 u125 125),Z3380,(R Z6807 u24 24)⟩,⟨(R u106 Z484 106),Z1814,Z3756,(R Z7156 u52 52)⟩,⟨(R u71 Z746 71),Z2250,Z4486,(R (R Z7688 u24 24) u28 28)⟩,⟨Z1129,Z2700,(R (R (R Z5460 u38 38) u53 53) u117 117),Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u71 Z1161 71),(R (R Z2718 u84 84) u120 120),(R Z5512 u107 107)⟩,⟨(R Z268 u22 22),(R u126 Z1536 126),Z3388,(R Z6831 u24 24)⟩,⟨Z519,(R u40 Z1819 40),Z3789,Z7202⟩,⟨Z774,(R u106 Z2280 106),(R Z4526 u38 38),(R (R (R Z7696 u24 24) u28 28) u55 55)⟩⟩,⟨⟨(R u65 Z30 65),Z1235,(R u57 Z3022 57),(R (R (R Z5676 u53 53) u107 107) u117 117)⟩,⟨(R u71 Z320 71),(R Z1604 u127 127),Z3470,Z6865⟩,⟨(R u76 Z590 76),Z1860,Z3882,(R Z7322 u28 28)⟩,⟨(R u65 Z845 65),Z2454,Z4966,(R (R Z7753 u28 28) u55 55)⟩⟩,⟨⟨(R u65 Z64 65),Z1369,Z3117,(R (R (R Z5858 u50 50) u53 53) u117 117)⟩,⟨(R u40 (R u7 Z338 7) 40),Z1657,Z3596,Z6895⟩,⟨(R u109 Z644 109),(R u7 Z1995 7),(R (R Z4166 u50 50) u84 84),(R Z7485 u55 55)⟩,⟨Z938,(R u121 Z2548 121),(R (R Z5247 u22 22) u38 38),Z938⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u76 Z1430 76),Z3326,(R Z6754 u28 28)⟩,⟨(R u65 Z418 65),(R u106 Z1746 106),Z3663,(R Z7081 u55 55)⟩,⟨(R u7 Z707 7),(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z4398 u50 50),(R Z7589 u28 28)⟩,⟨Z1104,Z2648,(R (R (R Z5413 u53 53) u90 90) u117 117),Z1104⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u71 Z1169 71),(R (R Z2876 u120 120) u127 127),(R (R (R Z5538 u38 38) u53 53) u117 117)⟩,⟨Z290,(R Z1547 u90 90),Z3422,(R Z6839 u28 28)⟩,⟨(R u76 Z574 76),Z1827,Z3858,(R Z7241 u24 24)⟩,⟨Z787,(R u106 (R u76 Z2284 76) 106),(R Z4602 u107 107),(R Z7714 u24 24)⟩⟩,⟨⟨(R u65 Z34 65),(R u121 Z1274 121),(R u121 Z3046 121),(R (R Z5703 u53 53) u117 117)⟩,⟨(R u71 Z325 71),(R (R (R Z1629 u28 28) u30 30) u64 64),Z3501,(R (R Z6883 u52 52) u55 55)⟩,⟨(R u76 Z594 76),(R Z1870 u104 104),Z3915,(R Z7413 u28 28)⟩,⟨(R u65 Z853 65),(R u40 Z2472 40),(R (R (R (R Z5084 u53 53) u84 84) u90 90) u117 117),(R (R (R Z7768 u28 28) u52 52) u55 55)⟩⟩,⟨⟨(R u65 Z68 65),Z1375,(R Z3123 u122 122),(R Z6721 u28 28)⟩,⟨(R u71 Z361 71),(R u1 Z1672 1),Z3619,(R Z6900 u55 55)⟩,⟨Z654,(R u71 Z2021 71),(R (R Z4278 u90 90) u107 107),(R (R Z7520 u24 24) u52 52)⟩,⟨(R Z966 u84 84),(R (R Z2608 u118 118) u122 122),(R Z5293 u22 22),(R Z966 u84 84)⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z1470 u30 30) u61 61),Z3353,(R Z6782 u24 24)⟩,⟨(R Z436 u105 105),(R u106 Z1758 106),Z3690,(R Z7120 u24 24)⟩,⟨(R u7 Z720 7),Z2204,(R Z4434 u107 107),(R Z7594 u28 28)⟩,⟨Z1114,Z2658,(R Z5434 u107 107),Z1114⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u71 Z1175 71),(R u121 Z2955 121),(R (R Z5594 u53 53) u117 117)⟩,⟨Z296,Z1564,Z3428,(R Z6845 u28 28)⟩,⟨(R u76 Z581 76),(R Z1842 u52 52),Z3862,(R Z7250 u28 28)⟩,⟨(R u76 Z802 76),(R u109 Z2336 109),(R (R Z4658 u53 53) u117 117),(R Z7737 u28 28)⟩⟩,⟨⟨(R u1 Z38 1),(R u121 Z1280 121),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117)⟩,⟨(R u71 Z329 71),Z1637,Z3564,Z6887⟩,⟨(R u76 Z598 76),(R (R (R Z1971 u104 104) u110 110) u118 118),Z4074,(R Z7445 u28 28)⟩,⟨Z864,(R (R Z2501 u104 104) u110 110),(R Z5102 u84 84),Z7799⟩⟩,⟨⟨Z88,Z1388,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),Z6731⟩,⟨(R u71 Z366 71),(R u65 Z1698 65),Z3641,(R Z6984 u24 24)⟩,⟨Z680,(R u56 (R u40 Z2036 40) 56),(R Z4326 u38 38),Z7561⟩,⟨Z973,Z2613,(R (R (R Z5348 u53 53) u90 90) u117 117),Z973⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1485,Z3372,Z6789⟩,⟨(R u106 Z473 106),Z1788,Z3716,Z7145⟩,⟨(R u71 Z740 71),Z2242,Z4462,Z7627⟩,⟨(R Z1126 u118 118),Z2665,(R (R Z5450 u53 53) u117 117),(R Z1126 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1231 u84 84) u120 120),Z3018,(R Z5623 u107 107)⟩,⟨(R u7 Z316 7),Z1600,Z3449,Z6852⟩,⟨(R u76 Z586 76),Z1853,Z3868,Z7258⟩,⟨(R u1 Z817 1),(R (R u109 (R Z2347 u105 105) 109) u125 125),(R Z4686 u50 50),(R Z7744 u28 28)⟩⟩,⟨⟨(R u1 Z43 1),(R (R (R Z1314 u28 28) u30 30) u58 58),Z3106,(R (R Z5802 u50 50) u107 107)⟩,⟨(R u71 Z333 71),Z1649,Z3572,(R Z6891 u28 28)⟩,⟨(R u109 Z629 109),(R u40 (R u7 Z1981 7) 40),(R Z4142 u84 84),(R Z7467 u55 55)⟩,⟨(R Z913 u84 84),(R u121 Z2535 121),(R Z5210 u22 22),(R (R Z7832 u52 52) u55 55)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1392,(R u126 Z3306 126),Z6741⟩,⟨(R u1 Z389 1),(R (R Z1735 u38 38) u50 50),Z3647,Z7018⟩,⟨(R Z700 u110 110),(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122),Z4362,(R Z7581 u24 24)⟩,⟨(R Z1072 u117 117),Z2640,(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117),(R Z1072 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z1497 u125 125),Z3382,(R Z6808 u28 28)⟩,⟨(R Z514 u12 12),(R Z1815 u107 107),Z3760,(R Z7157 u55 55)⟩,⟨(R u71 Z748 71),Z2259,(R Z4490 u50 50),(R (R Z7689 u24 24) u28 28)⟩,⟨(R u7 Z1141 7),Z2706,(R Z5474 u107 107),(R u7 Z1141 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u71 Z1163 71),(R (R (R Z2872 u117 117) u120 120) u127 127),Z5514⟩,⟨(R Z269 u38 38),(R u126 Z1541 126),Z3390,(R Z6832 u24 24)⟩,⟨(R u76 Z522 76),Z1822,Z3823,(R Z7216 u24 24)⟩,⟨(R Z779 u12 12),(R u106 (R u76 Z2281 76) 106),(R Z4546 u38 38),(R Z7698 u24 24)⟩⟩,⟨⟨(R u65 Z31 65),(R u57 Z1239 57),(R u63 (R u57 Z3029 57) 63),Z5688⟩,⟨(R u71 Z321 71),(R Z1605 u127 127),Z3471,(R Z6867 u52 52)⟩,⟨(R u76 Z591 76),Z1864,Z3883,(R Z7346 u24 24)⟩,⟨(R u65 Z847 65),(R u40 Z2459 40),(R (R Z4998 u53 53) u117 117),(R Z7763 u28 28)⟩⟩,⟨⟨(R u65 Z65 65),Z1370,(R Z3118 u122 122),(R (R Z5864 u53 53) u117 117)⟩,⟨(R u7 Z339 7),Z1658,Z3609,Z6897⟩,⟨Z646,(R u71 Z2016 71),(R Z4254 u90 90),(R Z7491 u28 28)⟩,⟨Z940,Z2589,(R Z5253 u22 22),Z940⟩⟩,⟨⟨(R Z162 u12 12),(R u76 Z1439 76),Z3333,Z6757⟩,⟨(R u65 Z424 65),(R u106 Z1749 106),Z3665,Z7088⟩,⟨(R u7 Z710 7),Z2194,Z4402,(R Z7590 u28 28)⟩,⟨Z1105,Z2649,(R Z5422 u107 107),Z1105⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R u71 Z1171 71),(R (R Z2877 u117 117) u127 127),(R (R Z5568 u53 53) u117 117)⟩,⟨Z293,Z1553,Z3424,(R Z6840 u28 28)⟩,⟨(R u76 Z578 76),(R u40 Z1829 40),Z3859,(R Z7244 u24 24)⟩,⟨(R u76 Z795 76),Z2285,(R Z4614 u107 107),(R (R Z7717 u24 24) u55 55)⟩⟩,⟨⟨Z35,(R u121 Z1276 121),(R u121 Z3048 121),(R (R Z5720 u38 38) u107 107)⟩,⟨(R u71 Z326 71),(R (R (R Z1631 u24 24) u28 28) u64 64),Z3505,Z6884⟩,⟨(R u76 Z595 76),(R (R Z1897 u45 45) u53 53),Z3947,Z7416⟩,⟨(R u65 Z854 65),(R (R Z2477 u46 46) u64 64),(R Z5088 u84 84),Z7778⟩⟩,⟨⟨(R u65 Z69 65),Z1376,(R u126 Z3203 126),Z6723⟩,⟨(R u71 Z362 71),(R u65 Z1689 65),Z3620,(R Z6906 u24 24)⟩,⟨Z657,(R u71 Z2022 71),(R Z4306 u90 90),(R Z7524 u28 28)⟩,⟨(R Z967 u84 84),(R Z2610 u122 122),(R (R Z5298 u22 22) u50 50),(R Z967 u84 84)⟩⟩,⟨⟨(R u76 Z185 76),Z1475,Z3355,(R Z6783 u28 28)⟩,⟨Z440,Z1761,Z3691,(R Z7121 u24 24)⟩,⟨(R u7 Z722 7),Z2207,Z4442,(R (R Z7595 u28 28) u52 52)⟩,⟨Z1116,Z2660,Z5436,Z1116⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1210,(R u121 Z2957 121),(R (R Z5599 u38 38) u107 107)⟩,⟨(R u7 Z309 7),(R u63 Z1566 63),Z3430,(R (R Z6846 u28 28) u52 52)⟩,⟨(R u76 Z582 76),Z1846,Z3863,(R Z7254 u28 28)⟩,⟨(R u76 Z803 76),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z4666,(R (R Z7739 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z39 1),(R Z1282 u90 90),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z5743 u38 38) u53 53) u117 117)⟩,⟨(R u71 Z330 71),Z1640,Z3566,Z6888⟩,⟨Z599,(R (R (R Z1974 u104 104) u110 110) u118 118),(R Z4086 u107 107),(R Z7446 u28 28)⟩,⟨Z897,(R (R Z2502 u104 104) u110 110),(R (R (R Z5134 u53 53) u84 84) u117 117),(R Z7813 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1389,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6733⟩,⟨(R u71 Z368 71),(R u65 Z1701 65),Z3642,(R Z6985 u24 24)⟩,⟨Z681,(R u56 (R u40 Z2047 40) 56),(R Z4334 u107 107),(R (R Z7566 u52 52) u55 55)⟩,⟨(R Z1044 u22 22),(R (R Z2634 u52 52) u55 55),(R (R (R Z5359 u53 53) u90 90) u117 117),(R Z1044 u22 22)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1487,Z3373,(R Z6791 u52 52)⟩,⟨(R u106 (R u76 Z479 76) 106),Z1790,Z3727,(R Z7151 u55 55)⟩,⟨(R u71 Z742 71),Z2247,(R Z4470 u38 38),(R (R Z7632 u52 52) u55 55)⟩,⟨(R Z1127 u118 118),Z2694,(R Z5457 u38 38),(R Z1127 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1232 u120 120),(R u63 (R u57 Z3019 57) 63),(R (R Z5634 u53 53) u117 117)⟩,⟨(R u7 Z317 7),(R Z1601 u127 127),Z3454,Z6856⟩,⟨(R u76 Z587 76),Z1854,Z3875,Z7274⟩,⟨(R u1 Z823 1),Z2401,Z4702,(R Z7750 u28 28)⟩⟩,⟨⟨(R u1 Z44 1),Z1341,Z3114,(R (R (R (R Z5803 u50 50) u53 53) u107 107) u117 117)⟩,⟨Z334,Z1650,Z3575,Z6892⟩,⟨Z631,(R u40 (R u7 Z1984 7) 40),(R (R Z4146 u38 38) u84 84),Z7470⟩,⟨(R (R Z914 u84 84) u90 90),(R u121 Z2541 121),(R (R Z5216 u22 22) u50 50),(R Z7849 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1393,(R (R Z3315 u120 120) u127 127),Z6744⟩,⟨(R u1 Z392 1),(R u106 Z1740 106),Z3651,(R Z7042 u24 24)⟩,⟨(R Z701 u110 110),(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),Z4374,(R Z7584 u24 24)⟩,⟨(R Z1073 u117 117),Z2644,(R (R (R Z5399 u53 53) u90 90) u117 117),(R Z1073 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z1498 u125 125),Z3384,Z6811⟩,⟨(R Z515 u12 12),(R Z1816 u107 107),Z3762,Z7189⟩,⟨(R u71 Z749 71),(R (R Z2264 u12 12) u42 42),Z4494,(R (R Z7690 u24 24) u28 28)⟩,⟨(R u7 Z1143 7),(R (R Z2714 u84 84) u120 120),(R (R (R Z5477 u53 53) u107 107) u117 117),(R u7 Z1143 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u71 Z1165 71),(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z5515 u50 50)⟩,⟨(R (R Z270 u22 22) u38 38),(R u126 Z1542 126),Z3413,(R Z6835 u24 24)⟩,⟨(R Z545 u107 107),(R u40 Z1823 40),Z3830,(R Z7217 u28 28)⟩,⟨(R Z780 u12 12),(R u106 Z2282 106),(R Z4594 u107 107),(R Z7705 u24 24)⟩⟩,⟨⟨(R u65 Z32 65),(R u57 Z1242 57),(R u63 (R u57 Z3030 57) 63),(R (R (R Z5694 u50 50) u53 53) u117 117)⟩,⟨(R u71 Z322 71),Z1606,Z3472,Z6878⟩,⟨(R u76 Z592 76),(R Z1866 u104 104),Z3885,(R Z7355 u28 28)⟩,⟨(R u65 Z849 65),Z2461,(R (R (R Z5008 u38 38) u53 53) u117 117),(R (R Z7765 u28 28) u55 55)⟩⟩,⟨⟨(R u65 Z66 65),Z1372,(R Z3120 u122 122),Z6713⟩,⟨(R u40 (R u7 Z341 7) 40),(R u1 Z1663 1),Z3613,Z6898⟩,⟨Z652,(R u71 Z2018 71),(R Z4262 u90 90),(R (R Z7512 u24 24) u28 28)⟩,⟨Z943,Z2602,(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),Z943⟩⟩,⟨⟨(R Z163 u12 12),(R (R Z1442 u84 84) u90 90),Z3351,Z6772⟩,⟨(R u65 Z427 65),(R u106 Z1752 106),Z3670,(R Z7097 u28 28)⟩,⟨(R u7 Z713 7),Z2196,Z4414,(R Z7591 u28 28)⟩,⟨Z1108,Z2652,Z5424,Z1108⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u71 Z1172 71),(R u57 Z2941 57),(R (R (R Z5573 u50 50) u53 53) u117 117)⟩,⟨Z294,(R u63 Z1557 63),Z3425,(R Z6841 u28 28)⟩,⟨(R u76 Z579 76),(R u40 Z1831 40),Z3860,(R (R Z7247 u24 24) u55 55)⟩,⟨(R u76 Z796 76),(R u76 Z2286 76),(R Z4650 u50 50),(R (R Z7729 u24 24) u55 55)⟩⟩,⟨⟨(R u1 Z36 1),(R u121 Z1277 121),(R u121 Z3059 121),(R (R (R (R Z5721 u38 38) u53 53) u107 107) u117 117)⟩,⟨(R u71 Z327 71),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z3519,Z6885⟩,⟨(R u76 Z596 76),(R Z1920 u117 117),(R Z4058 u90 90),(R Z7436 u24 24)⟩,⟨(R u65 Z856 65),Z2487,(R Z5089 u84 84),Z7791⟩⟩,⟨⟨(R u65 Z70 65),Z1377,(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),Z6724⟩,⟨(R u71 Z363 71),(R u65 Z1692 65),Z3633,(R Z6935 u24 24)⟩,⟨Z663,(R u71 Z2023 71),Z4318,(R (R Z7530 u28 28) u55 55)⟩,⟨(R Z968 u84 84),(R (R Z2611 u118 118) u122 122),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R Z968 u84 84)⟩⟩,⟨⟨(R Z190 u84 84),Z1476,Z3357,Z6785⟩,⟨(R (R Z462 u12 12) u42 42),Z1773,Z3692,(R Z7130 u28 28)⟩,⟨(R u7 Z723 7),Z2208,Z4450,(R (R Z7596 u28 28) u55 55)⟩,⟨(R Z1124 u118 118),Z2661,(R Z5437 u50 50),(R Z1124 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1222,(R u121 Z2962 121),(R (R (R Z5604 u38 38) u53 53) u117 117)⟩,⟨(R u7 Z312 7),Z1574,Z3441,(R (R Z6847 u28 28) u55 55)⟩,⟨(R u76 Z584 76),Z1847,Z3864,(R (R Z7255 u28 28) u52 52)⟩,⟨Z808,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R Z4674 u50 50),(R (R Z7740 u28 28) u55 55)⟩⟩,⟨⟨(R u1 Z40 1),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R Z5748 u38 38) u53 53) u117 117)⟩,⟨(R u71 Z331 71),Z1641,Z3569,Z6889⟩,⟨Z620,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R Z4106 u53 53) u117 117),Z7457⟩,⟨Z909,(R (R Z2506 u104 104) u110 110),(R (R Z5158 u84 84) u107 107),Z7827⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1390,(R u126 Z3302 126),(R Z6738 u28 28)⟩,⟨(R Z386 u104 104),Z1712,Z3644,(R Z6994 u28 28)⟩,⟨Z683,(R u40 (R Z2052 u38 38) 40),Z4342,(R Z7568 u28 28)⟩,⟨Z1054,(R (R Z2635 u52 52) u55 55),(R (R (R (R Z5369 u38 38) u53 53) u90 90) u117 117),Z1054⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z1495 u125 125),Z3375,(R Z6796 u28 28)⟩,⟨(R u106 (R u76 Z481 76) 106),(R Z1813 u107 107),Z3729,Z7154⟩,⟨(R u71 Z745 71),Z2248,(R Z4478 u107 107),(R Z7636 u24 24)⟩,⟨(R Z1128 u118 118),Z2695,(R (R Z5458 u38 38) u50 50),(R Z1128 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1233 u84 84) u120 120),(R u57 Z3020 57),(R (R (R Z5639 u50 50) u53 53) u117 117)⟩,⟨(R u71 Z318 71),(R Z1602 u127 127),Z3456,Z6859⟩,⟨(R u76 Z588 76),Z1858,Z3880,Z7287⟩,⟨(R u65 Z840 65),(R u63 Z2407 63),Z4952,(R Z7751 u28 28)⟩⟩,⟨⟨(R u65 Z62 65),Z1358,Z3115,(R (R (R Z5839 u50 50) u53 53) u117 117)⟩,⟨(R u7 Z335 7),Z1653,Z3591,Z6893⟩,⟨(R u109 Z632 109),(R u40 (R u7 Z1986 7) 40),(R (R Z4154 u84 84) u107 107),(R Z7473 u55 55)⟩,⟨Z919,(R u121 Z2542 121),(R Z5235 u22 22),(R (R Z7851 u52 52) u55 55)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u76 Z1426 76),Z3321,Z6745⟩,⟨(R u1 Z398 1),(R u106 Z1743 106),Z3658,Z7046⟩,⟨(R Z702 u110 110),(R (R u106 (R Z2186 u105 105) 106) u122 122),(R Z4386 u107 107),(R (R Z7586 u24 24) u52 52)⟩,⟨(R Z1075 u117 117),Z2645,(R (R (R (R Z5404 u50 50) u53 53) u90 90) u117 117),(R Z1075 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u126 Z1530 126),Z3385,Z6822⟩,⟨(R Z517 u12 12),(R Z1817 u107 107),Z3763,(R Z7191 u24 24)⟩,⟨(R u71 Z751 71),(R (R Z2266 u12 12) u42 42),Z4506,(R (R Z7693 u24 24) u28 28)⟩,⟨(R u7 Z1146 7),(R (R Z2715 u84 84) u120 120),(R (R Z5490 u53 53) u117 117),(R u7 Z1146 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14113 ok14113)
