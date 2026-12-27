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
private def s39947 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94567060045864) (lf 8560289130689348747284) (lf 90117)) (node (lf 11476983971) (lf 116553870114856) (lf 11476983971) (lf 11476983971)) (node (lf 14765605004) (lf 8634103167064992415834) (lf 14765605004) (lf 14765605004)) (node (lf 2023651) (lf 1130514570432561222) (lf 2023651) (lf 2023651))) (node (node (lf 9740205152083120300038) (lf 125351036878859) (lf 8560027928508030550048) (lf 9740205152083120300038)) (node (lf 26941055131661) (lf 1026920782142144556) (lf 26941055131661) (lf 26941055131661)) (node (lf 12618104422856248573974) (lf 134702523580428) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3318163) (lf 6125012661583527231496) (lf 3318163) (lf 3318163))) (node (node (lf 5570224147) (lf 116557292945492) (lf 882806693175001126) (lf 5570224147)) (node (lf 1107986675685277846) (lf 1026937269984591924) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6913024035) (lf 1130531059885998102) (lf 6913024035) (lf 6913024035)) (node (lf 3326257) (lf 8191246156226359771144) (lf 3326257) (lf 3326257))) (node (node (lf 87421711769747) (lf 900805692213329948) (lf 127555697705040) (lf 87421711769747)) (node (lf 56629748359235) (lf 1026937276158738516) (lf 56629748359235) (lf 56629748359235)) (node (lf 66527500509225) (lf 1130534359360454692) (lf 66527500509225) (lf 66527500509225)) (node (lf 3441003) (lf 7453376395475658784780) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1138823) (lf 5771689995) (lf 891813891356016662) (lf 1138823)) (node (lf 55528894341157) (lf 109964048269352) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040714443) (lf 1130484879457419272) (lf 16040714443) (lf 16040714443)) (node (lf 2007269) (lf 1103509465611436106) (lf 2007269) (lf 2007269))) (node (node (lf 95118293082253) (lf 119858982379610) (lf 882793493264105504) (lf 95118293082253)) (node (lf 97318390243469) (lf 8486403088396713525292) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610379350171) (lf 1130491477332590612) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162383) (lf 7453205256490795139080) (lf 3162383) (lf 3162383))) (node (node (lf 10182981046450943836164) (lf 128649974693899) (lf 999917875672891430) (lf 10182981046450943836164)) (node (lf 12684992669) (lf 1053968763756265524) (lf 12684992669) (lf 12684992669)) (node (lf 107598678076773038304280644) (lf 134704671178778) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227973) (lf 6124985642184786214924) (lf 3227973) (lf 3227973))) (node (node (lf 51129505521685) (lf 1116992773615976476) (lf 1044953873959944260) (lf 51129505521685)) (node (lf 44535120453701) (lf 1053968769527660646) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076604459) (lf 1130531060959739942) (lf 61030076604459) (lf 61030076604459)) (node (lf 3252619) (lf 675621313334919188) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 900814488306286599) (lf 720660608143589402) (lf 1409392645)) (node (lf 127005875298467) (lf 981901273039798312) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107586627) (lf 138001058430984) (lf 6107586627) (lf 6107586627)) (node (lf 206716307161204) (lf 134706148081774) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1302667) (lf 12886007894) (lf 8560036937906308562980) (lf 1302667)) (node (lf 1369121227708629008) (lf 8486529189186280128556) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14832853205) (lf 134704671129620) (lf 14832853205) (lf 14832853205)) (node (lf 3375389) (lf 7231871349203642138632) (lf 3375389) (lf 3375389))) (node (node (lf 12282224791) (lf 1053968765702455398) (lf 882806693846089776) (lf 12282224791)) (node (lf 13624713411) (lf 1053952276182155336) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 1103490771094913056) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342673) (lf 6125012663782550487052) (lf 3342673) (lf 3342673))) (node (node (lf 8117414157133615939732) (lf 8043735265026314502172) (lf 1044957173837004894) (lf 8117414157133615939732)) (node (lf 128107668906183) (lf 8634058121173113978952) (lf 128107668906183) (lf 128107668906183)) (node (lf 1639370194860933164) (lf 1103509463463952426) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3539325) (lf 738671708118220820) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1105927) (lf 12214951988) (lf 999900282681540634) (lf 1105927)) (node (lf 10920940892388331929636) (lf 1117021358502264872) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 119311307530437) (lf 1130534357481406472) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007261) (lf 7231790284410349322248) (lf 2007261) (lf 2007261))) (node (node (lf 3288473609) (lf 136352327884920) (lf 972886382169604132) (lf 3288473609)) (node (lf 12282388627) (lf 116561118134324) (lf 12282388627) (lf 12282388627)) (node (lf 14967062686) (lf 1130496975025029142) (lf 14967062686) (lf 14967062686)) (node (lf 3309863) (lf 891813890416492552) (lf 3309863) (lf 3309863))) (node (node (lf 14563844233) (lf 1026906483658653724) (lf 107764488208452) (lf 14563844233)) (node (lf 125907571876035) (lf 1117012566570106970) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870068535266394310) (lf 1103478676735262756) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3318163) (lf 828752500785184780) (lf 3318163) (lf 3318163))) (node (node (lf 12953329823) (lf 8634112140179386712092) (lf 12953329823) (lf 12953329823)) (node (lf 12175328513094792527882) (lf 8486529211176512684116) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1949872) (lf 138002266783818) (lf 1949872) (lf 1949872)) (node (lf 774704900767711243) (lf 118759605043220) (lf 774704900767711243) (lf 774704900767711243))))) (node (node (node (node (lf 155659) (lf 9328558120) (lf 7305631311597431685142) (lf 155659)) (node (lf 15235113123) (lf 126450682724392) (lf 15235113123) (lf 15235113123)) (node (lf 5436465227) (lf 9150639022727563657306) (lf 5436465227) (lf 5436465227)) (node (lf 2056403) (lf 134704671539270) (lf 2056403) (lf 2056403))) (node (node (lf 106507) (lf 126453166161972) (lf 8191102054232423186464) (lf 106507)) (node (lf 59926672416805) (lf 900825490133680172) (lf 59926672416805) (lf 59926672416805)) (node (lf 16711885001) (lf 134699570298892) (lf 16711885001) (lf 16711885001)) (node (lf 3178761) (lf 7305604282303086018568) (lf 3178761) (lf 3178761))) (node (node (lf 14161191059) (lf 1035944471588290644) (lf 118759605190694) (lf 14161191059)) (node (lf 12953526455) (lf 119852807929908) (lf 12953526455) (lf 12953526455)) (node (lf 15369789603) (lf 1103472078994309146) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 999873890375827464) (lf 3473717) (lf 3473717))) (node (node (lf 711654513434574986) (lf 1026906483658752028) (lf 130856380727406) (lf 711654513434574986)) (node (lf 98530627489893313900199942) (lf 119859653066838) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712016103) (lf 101166210785318) (lf 16712016103) (lf 16712016103)) (node (lf 3309933) (lf 8781541968785162420236) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1204363) (lf 125353654517800) (lf 882787995705966614) (lf 1204363)) (node (lf 125905692565667) (lf 125357211287592) (lf 125905692565667) (lf 125905692565667)) (node (lf 1071978770998051014) (lf 1130488177992351752) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147495) (lf 16846094416) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537246853) (lf 126456051843083) (lf 8191246169420499304480) (lf 10537246853)) (node (lf 792728653582860428) (lf 8043735273822407524396) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120410684874907) (lf 1103475377126588436) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293455) (lf 6125057697579801018376) (lf 3293455) (lf 3293455))) (node (node (lf 10537312389) (lf 1035947767908483083) (lf 972874287944171562) (lf 10537312389)) (node (lf 106115288670369) (lf 116561118937172) (lf 106115288670369) (lf 106115288670369)) (node (lf 107598678076773038304034852) (lf 1130531060154433562) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3260743) (lf 7231790286609372577804) (lf 3260743) (lf 3260743))) (node (node (lf 88521223397517) (lf 981890282352754716) (lf 1044943972181082182) (lf 88521223397517)) (node (lf 44535120453641) (lf 8043735289215570313288) (lf 44535120453641) (lf 44535120453641)) (node (lf 13355929156955920744490) (lf 134702523826218) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3449251) (lf 828747003763834900) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 94567060389932) (lf 6272640667264605274138) (lf 4630683653)) (node (lf 1035927981531652230) (lf 1117009263874179112) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14295916691) (lf 1130512367248523272) (lf 14295916691) (lf 14295916691)) (node (lf 1121531563521933528) (lf 5460866824533992112136) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1433735) (lf 119859653468250) (lf 792723699739787300) (lf 1433735)) (node (lf 11879702701) (lf 9150620983040286703660) (lf 11879702701) (lf 11879702701)) (node (lf 14832803997) (lf 1103509461987557396) (lf 14832803997) (lf 14832803997)) (node (lf 3490077) (lf 8560036922513145774088) (lf 3490077) (lf 3490077))) (node (node (lf 12416376981) (lf 1117019159478976523) (lf 882802289357127728) (lf 12416376981)) (node (lf 14161600707) (lf 1026937275487649876) (lf 14161600707) (lf 14161600707)) (node (lf 108203214755541699262988326) (lf 137999447359520) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3473749) (lf 7453178237092054122508) (lf 3473749) (lf 3473749))) (node (node (lf 10805829787) (lf 9150539909450900865052) (lf 10805829787) (lf 10805829787)) (node (lf 119310502109321) (lf 8634112164368642523208) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927759) (lf 1130512369932877872) (lf 7449927759) (lf 7449927759)) (node (lf 3473791) (lf 747678907372978196) (lf 3473791) (lf 3473791)))) (node (node (node (lf 581639) (lf 109960223064116) (lf 7453376403172240179226) (lf 581639)) (node (lf 7181017131) (lf 954857684640104492) (lf 7181017131) (lf 7181017131)) (node (lf 121510599237781) (lf 1130485979237498892) (lf 121510599237781) (lf 121510599237781)) (node (lf 974959) (lf 8191020976244990836744) (lf 974959) (lf 974959))) (node (node (lf 5436219409) (lf 981894675969933323) (lf 999917875538673700) (lf 5436219409)) (node (lf 1387172460461703188) (lf 126456722931764) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6376005665) (lf 1103489670912180246) (lf 6376005665) (lf 6376005665)) (node (lf 3195179) (lf 999900281473581064) (lf 3195179) (lf 3195179))) (node (node (lf 14564139169) (lf 819749700650762268) (lf 909835988728627270) (lf 14564139169)) (node (lf 14295834821) (lf 1053968768856572006) (lf 14295834821) (lf 14295834821)) (node (lf 9076870068535266164902) (lf 1103489671851704356) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490145) (lf 7453232280287582666764) (lf 3490145) (lf 3490145))) (node (node (lf 12953329809) (lf 100067101212712) (lf 12953329809) (lf 12953329809)) (node (lf 15772278987) (lf 9150621005030519259220) (lf 15772278987) (lf 15772278987)) (node (lf 974931) (lf 134705074077790) (lf 974931) (lf 974931)) (node (lf 105563585478667) (lf 972885281584218132) (lf 105563585478667) (lf 105563585478667))))) (node (node (node (node (lf 548883) (lf 12885229579) (lf 7305649325995941199894) (lf 548883)) (node (lf 29139809902627) (lf 109963377180712) (lf 29139809902627) (lf 29139809902627)) (node (lf 5302214727) (lf 137997837049864) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 1130531063107223622) (lf 1728691) (lf 1728691))) (node (node (lf 1155211) (lf 12886392967) (lf 7305703374689027883040) (lf 1155211)) (node (lf 11068532857727317475340) (lf 1026926279700283436) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 51133398212635) (lf 1103503963892465676) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293449) (lf 8191047997842755108872) (lf 3293449) (lf 3293449))) (node (node (lf 12013756563) (lf 1117009265149542484) (lf 882796791798988838) (lf 12013756563)) (node (lf 136352328261814) (lf 136347495612468) (lf 136352328261814) (lf 136352328261814)) (node (lf 15772442819) (lf 1130500273828397082) (lf 15772442819) (lf 15772442819)) (node (lf 3391803) (lf 1044953869933412360) (lf 3391803) (lf 3391803))) (node (node (lf 981871590588432522) (lf 105565331357724) (lf 891820483728162884) (lf 981871590588432522)) (node (lf 98531217821735768159698950) (lf 136352327729238) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835899593) (lf 1103490771497566246) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309935) (lf 118756651696140) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1597587) (lf 128652189450280) (lf 909809593470238742) (lf 1597587)) (node (lf 1026915284114751620) (lf 954873077803057192) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1728595) (lf 1130493675550572552) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 138004279394384) (lf 7986798679) (lf 7986798679))) (node (node (lf 139275) (lf 128655075131403) (lf 1044923081460154400) (lf 139275)) (node (lf 11879702699) (lf 9150539918246993887276) (lf 11879702699) (lf 11879702699)) (node (lf 9224362949183415074970) (lf 134702523645972) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162391) (lf 7305649318299359805448) (lf 3162391) (lf 3162391))) (node (node (lf 954848892909928580) (lf 1117012563684425818) (lf 999900283755282474) (lf 954848892909928580)) (node (lf 106115221553312) (lf 126456723587174) (lf 106115221553312) (lf 106115221553312)) (node (lf 128108474179749) (lf 1103473178908606496) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162443) (lf 972858892767887372) (lf 3162443) (lf 3162443))) (node (node (lf 121506572230805) (lf 1116998271174115356) (lf 8560289158177139441734) (lf 121506572230805)) (node (lf 57729259970569) (lf 9150539933640156676168) (lf 57729259970569) (lf 57729259970569)) (node (lf 1126030764498763978) (lf 1130512369530224682) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3187075) (lf 6125039689778361270292) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 1035922479140667403) (lf 8191102050933888303130) (lf 11074084997)) (node (lf 57727112241189) (lf 128649974693928) (lf 57727112241189) (lf 57727112241189)) (node (lf 1744981) (lf 137997836746760) (lf 1744981) (lf 1744981)) (node (lf 1121530463204868280) (lf 828739306377019400) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1695919) (lf 126456723202150) (lf 891813892295540772) (lf 1695919)) (node (lf 11879686289) (lf 116560447045684) (lf 11879686289) (lf 11879686289)) (node (lf 778331) (lf 1130488178931875862) (lf 778331) (lf 778331)) (node (lf 3244321) (lf 8191120055436793167880) (lf 3244321) (lf 3244321))) (node (node (lf 14563942551) (lf 774704900767809564) (lf 909823887121399856) (lf 14563942551)) (node (lf 8338874188302428700867) (lf 119858981978198) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777063) (lf 1130525562998865952) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408215) (lf 8781343810401557757964) (lf 3408215) (lf 3408215))) (node (node (lf 14966579355) (lf 1116978477548617756) (lf 14966579355) (lf 14966579355)) (node (lf 972888033719779464) (lf 1026937269984608340) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040943791) (lf 134704671359024) (lf 16040943791) (lf 16040943791)) (node (lf 9060122635) (lf 8191120062033862934548) (lf 9060122635) (lf 9060122635)))) (node (node (node (lf 1630343) (lf 5771788295) (lf 8191264180520473935898) (lf 1630343)) (node (lf 129204227498147) (lf 1035922479140732972) (lf 129204227498147) (lf 129204227498147)) (node (lf 9002984002601856041108) (lf 1130491476795719692) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162371) (lf 6272568599774962565128) (lf 3162371) (lf 3162371))) (node (node (lf 10805715081) (lf 1026930672914726923) (lf 828755801064947750) (lf 10805715081)) (node (lf 101717107957911) (lf 109956934729780) (lf 101717107957911) (lf 101717107957911)) (node (lf 193520355377184) (lf 1130514567211335702) (lf 193520355377184) (lf 193520355377184)) (node (lf 3391789) (lf 7453367386077380771848) (lf 3391789) (lf 3391789))) (node (node (lf 972878685320429716) (lf 774704903586414620) (lf 1044943977549987910) (lf 972878685320429716)) (node (lf 125907571875973) (lf 109964048384072) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273498697) (lf 134701180911652) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391845) (lf 972870987395973132) (lf 3391845) (lf 3391845))) (node (node (lf 2885984291) (lf 94563771711528) (lf 2885984291) (lf 2885984291)) (node (lf 129207314768067) (lf 1053962166686400598) (lf 129207314768067) (lf 129207314768067)) (node (lf 679987) (lf 134706147819630) (lf 679987) (lf 679987)) (node (lf 1026906486007955484) (lf 972886381095862292) (lf 1026906486007955484) (lf 1026906486007955484))))) (node (node (node (node (lf 1138821) (lf 109955994943499) (lf 8191102048734865047574) (lf 1138821)) (node (lf 24741763391493) (lf 125356540198952) (lf 24741763391493) (lf 24741763391493)) (node (lf 7449731143) (lf 138003608412254) (lf 7449731143) (lf 7449731143)) (node (lf 958565) (lf 138002265931850) (lf 958565) (lf 958565))) (node (node (lf 1155085) (lf 116560447463508) (lf 118759605141536) (lf 1155085)) (node (lf 103915460059301) (lf 7822320301741961707564) (lf 103915460059301) (lf 103915460059301)) (node (lf 12765570287955625001034) (lf 1130534357749841932) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3244301) (lf 6493974564656153624584) (lf 3244301) (lf 3244301))) (node (node (lf 29139004465171) (lf 125353386082390) (lf 909818389563260966) (lf 29139004465171)) (node (lf 3422904347) (lf 1117012562409111604) (lf 3422904347) (lf 3422904347)) (node (lf 59930162520101) (lf 1103490770692259866) (lf 59930162520101) (lf 59930162520101)) (node (lf 3522875) (lf 5534689831825006821388) (lf 3522875) (lf 3522875))) (node (node (lf 15944730714125) (lf 981884784794615836) (lf 118760409792580) (lf 15944730714125)) (node (lf 1035937878814244998) (lf 1117012567241195610) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61030211084363) (lf 137999850012710) (lf 61030211084363) (lf 61030211084363)) (node (lf 3391859) (lf 1044953870201847820) (lf 3391859) (lf 3391859)))) (node (node (node (lf 872488965) (lf 94561490010123) (lf 6125039693076896153626) (lf 872488965)) (node (lf 1324080283297005574) (lf 1035937872303685672) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 5704933395) (lf 1130496974085505032) (lf 5704933395) (lf 5704933395)) (node (lf 136356019617974) (lf 134705074339934) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1187975) (lf 109964048785480) (lf 828753601907441700) (lf 1187975)) (node (lf 16040452267) (lf 1116987273641639980) (lf 16040452267) (lf 16040452267)) (node (lf 6241869853) (lf 1103492969312894996) (lf 6241869853) (lf 6241869853)) (node (lf 3293463) (lf 8560027915313891016712) (lf 3293463) (lf 3293463))) (node (node (lf 152837887811590) (lf 1053967666459263076) (lf 999917875941326890) (lf 152837887811590)) (node (lf 5033730115) (lf 109963377295432) (lf 5033730115) (lf 5033730115)) (node (lf 1099005867796758692) (lf 1130500274231050272) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3342667) (lf 7453160222693544607756) (lf 3342667) (lf 3342667))) (node (node (lf 103914386137229) (lf 8412616103305648078876) (lf 122060286967888) (lf 103914386137229)) (node (lf 12101532530700077023240) (lf 1053952271081717832) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 9224444022773874507946) (lf 134704671309866) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3416479) (lf 720657309608706068) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221601413) (lf 1116987273641295883) (lf 882806692369694746) (lf 13221601413)) (node (lf 26940786647049) (lf 1117012562409111592) (lf 26940786647049) (lf 26940786647049)) (node (lf 12544308438262509879316) (lf 1130525561388253192) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 893021) (lf 972854494452875272) (lf 893021) (lf 893021))) (node (node (lf 2214731789) (lf 128655746220043) (lf 1044936279626416164) (lf 2214731789)) (node (lf 434227) (lf 126456051843124) (lf 434227) (lf 434227)) (node (lf 6376087639) (lf 1130493676490096662) (lf 6376087639) (lf 6376087639)) (node (lf 3162407) (lf 972874285662470152) (lf 3162407) (lf 3162407))) (node (node (lf 10805747849) (lf 900805692213231644) (lf 1044953872617766960) (lf 10805747849)) (node (lf 11953868501719538221060) (lf 136351656640598) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407143526567) (lf 1130534359092019232) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391835) (lf 7305631306099873546252) (lf 3391835) (lf 3391835))) (node (node (lf 2214830097) (lf 9150566931048665137180) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 8412697198885266473044) (lf 1663051) (lf 1663051)) (node (lf 1076488969238724782) (lf 1130531061630828592) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 126452897726475) (lf 972874286467776532) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 9740061023700435124228) (lf 119852807651339) (lf 6125057710773940551712) (lf 9740061023700435124228)) (node (lf 1053936882281627786) (lf 900819992575541292) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 52232641372183) (lf 1130494775330652172) (lf 52232641372183) (lf 52232641372183)) (node (lf 3252619) (lf 675614716265152520) (lf 3252619) (lf 3252619))) (node (node (lf 1204243) (lf 1053952273028038728) (lf 828759099599880230) (lf 1204243)) (node (lf 100617327796375) (lf 1053952271081603124) (lf 100617327796375) (lf 100617327796375)) (node (lf 7181475939) (lf 138003206029334) (lf 7181475939) (lf 7181475939)) (node (lf 3178801) (lf 8560172030501967134728) (lf 3178801) (lf 3178801))) (node (node (lf 1269787) (lf 8633850931400998748188) (lf 999910180299456586) (lf 1269787)) (node (lf 125908377182341) (lf 1053952276853243976) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273269289) (lf 1130525563267301412) (lf 57731273269289) (lf 57731273269289)) (node (lf 3539301) (lf 118759604977676) (lf 3539301) (lf 3539301))) (node (node (lf 11208532131) (lf 1116987273641295912) (lf 11208532131) (lf 11208532131)) (node (lf 14832722061) (lf 1117018059967332438) (lf 14832722061) (lf 14832722061)) (node (lf 2007267) (lf 134704671522884) (lf 2007267) (lf 2007267)) (node (lf 1053928081825431563) (lf 118757188567060) (lf 1053928081825431563) (lf 1053928081825431563)))))) (node (node (node (node (node (lf 155653) (lf 94567328481320) (lf 6125012669280108625942) (lf 155653)) (node (lf 12013854883) (lf 5771788328) (lf 12013854883) (lf 12013854883)) (node (lf 120959836651660) (lf 9150612001129799385178) (lf 120959836651660) (lf 120959836651660)) (node (lf 2023635) (lf 134703462613062) (lf 2023635) (lf 2023635))) (node (node (lf 9731907717) (lf 125353654517812) (lf 828753601639006240) (lf 9731907717)) (node (lf 24741897609229) (lf 1035927981396901932) (lf 24741897609229) (lf 24741897609229)) (node (lf 136903762026697) (lf 1103489670241091596) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326211) (lf 6272586614173472079880) (lf 3326211) (lf 3326211))) (node (node (lf 10134659219) (lf 116554004594699) (lf 891813892429758502) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 1035944469373550644) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504023779) (lf 1103512760656707606) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 8560181037701221892104) (lf 3375413) (lf 3375413))) (node (node (lf 120407194837147) (lf 954848888547082268) (lf 130854232637520) (lf 120407194837147)) (node (lf 47834058006599) (lf 1035944475413495892) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257893) (lf 1130496976098770982) (lf 15638257893) (lf 15638257893)) (node (lf 3457387) (lf 891789697402585100) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1204359) (lf 119852807553035) (lf 101165136740374) (lf 1204359)) (node (lf 55528894275589) (lf 116561118134312) (lf 55528894275589) (lf 55528894275589)) (node (lf 14966972615) (lf 1103464381204840456) (lf 14966972615) (lf 14966972615)) (node (lf 2007253) (lf 1130531063375659082) (lf 2007253) (lf 2007253))) (node (node (lf 10537279629) (lf 125356540198923) (lf 972885282389524512) (lf 10537279629)) (node (lf 103915728511117) (lf 8633977040986658373676) (lf 103915728511117) (lf 103915728511117)) (node (lf 122610245066955) (lf 1103472078591655956) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 720650712538939400) (lf 3211535) (lf 3211535))) (node (node (lf 10537312403) (lf 136348502523990) (lf 1044953871946678310) (lf 10537312403)) (node (lf 105565801250972) (lf 1117019159478976564) (lf 105565801250972) (lf 105565801250972)) (node (lf 107598678076773038304280612) (lf 138003206062106) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162439) (lf 6272559594774731063308) (lf 3162439) (lf 3162439))) (node (node (lf 10478164982626875817996) (lf 900825489059938332) (lf 972888583474593862) (lf 10478164982626875817996)) (node (lf 57729259987013) (lf 1117019164310962278) (lf 57729259987013) (lf 57729259987013)) (node (lf 58830516477995) (lf 1103512761730449446) (lf 58830516477995) (lf 58830516477995)) (node (lf 3375481) (lf 972859992816402452) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2483134469) (lf 900814492534374444) (lf 972865490777276442) (lf 2483134469)) (node (lf 819750800901554310) (lf 1026937269984591912) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6107586579) (lf 1103489669972656136) (lf 6107586579) (lf 6107586579)) (node (lf 136905775456441) (lf 1103509466953613406) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1433739) (lf 12885606411) (lf 828755800930730020) (lf 1433739)) (node (lf 167129056116752) (lf 8634103141776224976940) (lf 167129056116752) (lf 167129056116752)) (node (lf 1810651) (lf 138003206012948) (lf 1810651) (lf 1810651)) (node (lf 3391773) (lf 747672310303211528) (lf 3391773) (lf 3391773))) (node (node (lf 100615985488019) (lf 1053968763756265483) (lf 101166881570864) (lf 100615985488019)) (node (lf 14161584323) (lf 1117002670965456968) (lf 14161584323) (lf 14161584323)) (node (lf 61029808365639) (lf 1130512368859136032) (lf 61029808365639) (lf 61029808365639)) (node (lf 3375445) (lf 6272586616372495335436) (lf 3375445) (lf 3375445))) (node (node (lf 8117414157133615939724) (lf 8412670146501176623132) (lf 1071978771601277022) (lf 8117414157133615939724)) (node (lf 119310502125705) (lf 9150566955237920948296) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 1130531061228175402) (lf 1957999) (lf 1957999)) (node (lf 3359103) (lf 972867689397911572) (lf 3359103) (lf 3359103)))) (node (node (node (lf 73735) (lf 12886007860) (lf 1044936278955327514) (lf 73735)) (node (lf 10920940892388331929608) (lf 100067101278252) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 119311307530389) (lf 1103463281961631756) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007229) (lf 7305577260705321746440) (lf 2007229) (lf 2007229))) (node (node (lf 5435957257) (lf 954873081225707592) (lf 8560181053094384680996) (lf 5435957257)) (node (lf 100067571941522) (lf 12885606452) (lf 100067571941522) (lf 100067571941522)) (node (lf 122610177917086) (lf 1130500273559961622) (lf 122610177917086) (lf 122610177917086)) (node (lf 3326247) (lf 909828288926007304) (lf 3326247) (lf 3326247))) (node (node (lf 14564139157) (lf 1053928081825529884) (lf 118760410644548) (lf 14564139157)) (node (lf 14295802051) (lf 1035953270835429476) (lf 14295802051) (lf 14295802051)) (node (lf 9076870068535266394278) (lf 1130500274499485732) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375457) (lf 738667310071709708) (lf 3375457) (lf 3375457))) (node (node (lf 10805813393) (lf 9150620974244193681436) (lf 10805813393) (lf 10805813393)) (node (lf 12175328519692063694858) (lf 8634103163766457532500) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 15973810352) (lf 16443179088) (lf 15973810352) (lf 15973810352)) (node (lf 85770967089180) (lf 1044936278552674324) (lf 85770967089180) (lf 85770967089180))))) (node (node (node (node (lf 286731) (lf 12214140939) (lf 720658409120333846) (lf 286731)) (node (lf 8338730055520019054755) (lf 128649974415400) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436465223) (lf 9150621013826612281444) (lf 5436465223) (lf 5436465223)) (node (lf 2056371) (lf 1103503967784779846) (lf 2056371) (lf 2056371))) (node (node (lf 221195) (lf 136348502523956) (lf 8560036935707285307424) (lf 221195)) (node (lf 59926672416781) (lf 954868685662224428) (lf 59926672416781) (lf 59926672416781)) (node (lf 136354006204616) (lf 137998105182220) (lf 136354006204616) (lf 136354006204616)) (node (lf 3211529) (lf 7453178234893030866952) (lf 3211529) (lf 3211529))) (node (node (lf 10403111059) (lf 1035944469373550603) (lf 999900283486847014) (lf 10403111059)) (node (lf 136902151184567) (lf 125351037157428) (lf 136902151184567) (lf 136902151184567)) (node (lf 15772475619) (lf 1130493676758532122) (lf 15772475619) (lf 15772475619)) (node (lf 3506485) (lf 1044909887320621064) (lf 3506485) (lf 3506485))) (node (node (lf 8043492070650799079562) (lf 1035913683047710748) (lf 1044957171689521246) (lf 8043492070650799079562)) (node (lf 98531217785703672605851654) (lf 125357211287638) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257865) (lf 134702523793446) (lf 15638257865) (lf 15638257865)) (node (lf 3342701) (lf 972888579582279692) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1335435) (lf 126452897726504) (lf 891795194960723990) (lf 1335435)) (node (lf 125905692565637) (lf 126456722931752) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465225) (lf 1103469878763061256) (lf 5436465225) (lf 5436465225)) (node (lf 8121147479) (lf 134705073340496) (lf 8121147479) (lf 8121147479))) (node (node (lf 11610988677) (lf 126456052146278) (lf 8560181050895361425440) (lf 11610988677)) (node (lf 846773498580123788) (lf 8412670155297269645356) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 9224371956933029675210) (lf 1130496974890811412) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326223) (lf 6272631650169745866760) (lf 3326223) (lf 3326223))) (node (node (lf 14295474325) (lf 1117012562409111559) (lf 891813892698193962) (lf 14295474325)) (node (lf 106115490054320) (lf 12886392918) (lf 106115490054320) (lf 106115490054320)) (node (lf 128108474425541) (lf 1130534358689366042) (lf 128108474425541) (lf 128108474425541)) (node (lf 3293511) (lf 7305577262904345001996) (lf 3293511) (lf 3293511))) (node (node (lf 103914654638235) (lf 1026926278626541596) (lf 999917877820375110) (lf 103914654638235)) (node (lf 57729259986953) (lf 8412670170690432434248) (lf 57729259986953) (lf 57729259986953)) (node (lf 13355938164155175485482) (lf 138001058709546) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3473785) (lf 7305604288900155785236) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4630814725) (lf 94563771711499) (lf 828753601236353050) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 119852807929896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698569923) (lf 1103492968507588616) (lf 14698569923) (lf 14698569923)) (node (lf 1121531563521933496) (lf 5682227753418909384712) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1695879) (lf 125357211287559) (lf 972874287541518372) (lf 1695879)) (node (lf 12953460911) (lf 9150638997438796218412) (lf 12953460911) (lf 12953460911)) (node (lf 1810589) (lf 1130531059751780372) (lf 1810589) (lf 1810589)) (node (lf 3522845) (lf 7305676339897124077576) (lf 3522845) (lf 3522845))) (node (node (lf 14563860629) (lf 1117019160754192486) (lf 972885283463266352) (lf 14563860629)) (node (lf 15235342531) (lf 1035944474742407252) (lf 15235342531) (lf 15235342531)) (node (lf 128108608643271) (lf 134704671227936) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490133) (lf 693631313797922828) (lf 3490133) (lf 3490133))) (node (node (lf 10805829783) (lf 981870486714236956) (lf 10805829783) (lf 10805829783)) (node (lf 128106595131529) (lf 9150620998433449492552) (lf 128106595131529) (lf 128106595131529)) (node (lf 1648378493627318350) (lf 1130514568956166192) (lf 1648378493627318350) (lf 1648378493627318350)) (node (lf 3506559) (lf 972868788909555732) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1122439) (lf 109955995041803) (lf 891797393983979546) (lf 1122439)) (node (lf 10994736873683535806474) (lf 94563771777068) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 119311307415701) (lf 1103466580496564236) (lf 119311307415701) (lf 119311307415701)) (node (lf 974943) (lf 8559955857719852957704) (lf 974943) (lf 974943))) (node (node (lf 9731940489) (lf 981894679258415176) (lf 1044953871812460580) (lf 9731940489)) (node (lf 11363716796102272647188) (lf 128655746220084) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6241787937) (lf 1103490770423824406) (lf 6241787937) (lf 6241787937)) (node (lf 3244331) (lf 1044936277747367944) (lf 3244331) (lf 3244331))) (node (node (lf 14564139145) (lf 864785696924467228) (lf 108863999836230) (lf 14564139145)) (node (lf 15369576645) (lf 1117019163639873638) (lf 15369576645) (lf 15369576645)) (node (lf 9076870067985174806694) (lf 1103490771363348516) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3514795) (lf 747674509326467084) (lf 3514795) (lf 3514795))) (node (node (lf 864779649745649808) (lf 105564659351592) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14698504387) (lf 9150639019429028773972) (lf 14698504387) (lf 14698504387)) (node (lf 974899) (lf 138003608961118) (lf 974899) (lf 974899)) (node (lf 900805696441352220) (lf 8191237155624174780436) (lf 900805696441352220) (lf 900805696441352220))))) (node (node (node (node (lf 548899) (lf 12886040616) (lf 738672807629848598) (lf 548899)) (node (lf 55528088969251) (lf 116560447045672) (lf 55528088969251) (lf 55528088969251)) (node (lf 6375989323) (lf 137999045009434) (lf 6375989323) (lf 6375989323)) (node (lf 9224480056518695862450) (lf 1103512763877933126) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1269899) (lf 12886392843) (lf 792721500716531744) (lf 1269899)) (node (lf 97318390292645) (lf 1035933478955040812) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232909905995) (lf 1130525561656688652) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326217) (lf 6051252706886319079432) (lf 3326217) (lf 3326217))) (node (node (lf 14161240211) (lf 119855827861590) (lf 8191237165519779430438) (lf 14161240211)) (node (lf 417835) (lf 1026940568519524404) (lf 417835) (lf 417835)) (node (lf 15772442787) (lf 134702523695130) (lf 15772442787) (lf 15772442787)) (node (lf 3440955) (lf 1071975467697684488) (lf 3440955) (lf 3440955))) (node (node (lf 1286173) (lf 900819991501799452) (lf 972886384317087812) (lf 1286173)) (node (lf 127007486173379) (lf 1026940574693621850) (lf 127007486173379) (lf 127007486173379)) (node (lf 16712016073) (lf 1130512369261789222) (lf 16712016073) (lf 16712016073)) (node (lf 3342703) (lf 999876089399083020) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1597603) (lf 136348502523944) (lf 118757322784790) (lf 1597603)) (node (lf 125355399856260) (lf 109956934729768) (lf 125355399856260) (lf 125355399856260)) (node (lf 5839167571) (lf 1103473177297993736) (lf 5839167571) (lf 5839167571)) (node (lf 16712130791) (lf 134706147213392) (lf 16712130791) (lf 16712130791))) (node (node (lf 647185) (lf 128655075401834) (lf 999917875270238240) (lf 647185)) (node (lf 11879702695) (lf 981879282807259180) (lf 11879702695) (lf 11879702695)) (node (lf 1810525) (lf 138001058529300) (lf 1810525) (lf 1810525)) (node (lf 3211543) (lf 738665111048454152) (lf 3211543) (lf 3211543))) (node (node (lf 1237015) (lf 1035953267681312868) (lf 1044936280029069354) (lf 1237015)) (node (lf 869298094524989600) (lf 128655746842730) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1099005867797004484) (lf 1130494776672829472) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3195211) (lf 8191020978444014092300) (lf 3195211) (lf 3195211))) (node (node (lf 103914386186381) (lf 7822320292945868685340) (lf 999910174259544138) (lf 103914386186381)) (node (lf 57729796874249) (lf 981894675970048072) (lf 57729796874249) (lf 57729796874249)) (node (lf 1126030764498763946) (lf 1130514568553513002) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3219847) (lf 6272613642368306118676) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 1035922481624170540) (lf 972870988335497242) (lf 13221568645)) (node (lf 26940786663433) (lf 136347495612456) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132995624981) (lf 134704671031304) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056427) (lf 7231754255613330292744) (lf 2056427) (lf 2056427))) (node (node (lf 7600842271574581133446) (lf 126456722931723) (lf 101166076264484) (lf 7600842271574581133446)) (node (lf 12953460881) (lf 12214517812) (lf 12953460881) (lf 12953460881)) (node (lf 6376054863) (lf 1103469879702585366) (lf 6376054863) (lf 6376054863)) (node (lf 3277089) (lf 828759097586614280) (lf 3277089) (lf 3277089))) (node (node (lf 12416376969) (lf 85765396955164) (lf 118759067615280) (lf 12416376969)) (node (lf 1613893) (lf 125356540198998) (lf 1613893) (lf 1613893)) (node (lf 135805324288199) (lf 1103509462792863776) (lf 135805324288199) (lf 135805324288199)) (node (lf 3424599) (lf 6125039685380314759180) (lf 3424599) (lf 3424599))) (node (node (lf 14966579351) (lf 8412697168098940895260) (lf 14966579351) (lf 14966579351)) (node (lf 1044945627757707400) (lf 1035944469373567060) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040911055) (lf 138003206242352) (lf 16040911055) (lf 16040911055)) (node (lf 12214919179) (lf 828759098391920660) (lf 12214919179) (lf 12214919179)))) (node (node (node (lf 1122313) (lf 9060401204) (lf 118757591220250) (lf 1122313)) (node (lf 783720904639398026) (lf 1053936877918650412) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 9003002017000365523092) (lf 1103472078054785036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3187075) (lf 828744803935240200) (lf 3187075) (lf 3187075))) (node (node (lf 11879456905) (lf 1035937874518523976) (lf 7453250308979743342630) (lf 11879456905)) (node (lf 101717107859607) (lf 981894675969933364) (lf 101717107859607) (lf 101717107859607)) (node (lf 193520221159456) (lf 134700241387542) (lf 193520221159456) (lf 193520221159456)) (node (lf 3440941) (lf 882780299124572168) (lf 3440941) (lf 3440941))) (node (node (lf 972878684649324680) (lf 8043555121041219354652) (lf 1071965575314260038) (lf 972878684649324680)) (node (lf 15369674949) (lf 981894682815184968) (lf 15369674949) (lf 15369674949)) (node (lf 57731273498665) (lf 137999715794980) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424613) (lf 8191120057635816423436) (lf 3424613) (lf 3424613))) (node (node (lf 2886000675) (lf 981879282806915112) (lf 2886000675) (lf 2886000675)) (node (lf 8634058124478159274122) (lf 1117012562409111638) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13651122103079349665842) (lf 1103490773510832196) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 1026906483658555403) (lf 8191246162823429537812) (lf 1026906483658555403) (lf 1026906483658555403))))) (node (node (node (node (lf 1204357) (lf 109960491499560) (lf 792716003158392854) (lf 1204357)) (node (lf 55528357437477) (lf 126456051843112) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449862223) (lf 1103458883646619656) (lf 7449862223) (lf 7449862223)) (node (lf 958549) (lf 134704671572042) (lf 958549) (lf 958549))) (node (node (lf 80999653353768227677749252) (lf 116560447496276) (lf 1044936279357980704) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 900814489246040108) (lf 95119232770189) (lf 95119232770189)) (node (lf 12765570287955625000986) (lf 1103466581033435156) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3260685) (lf 828750301493461000) (lf 3260685) (lf 3260685))) (node (node (lf 46732801122323) (lf 126452897726550) (lf 118758396526630) (lf 46732801122323)) (node (lf 172626681348122) (lf 1035953265466703924) (lf 172626681348122) (lf 172626681348122)) (node (lf 59930430971973) (lf 1130512368456482842) (lf 59930430971973) (lf 59930430971973)) (node (lf 3350935) (lf 5682263784414951669772) (lf 3350935) (lf 3350935))) (node (node (lf 51129237069845) (lf 1026920781068402716) (lf 999906875724660804) (lf 51129237069845)) (node (lf 1035941177416278150) (lf 1035953271506518116) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61030211084331) (lf 134704671277094) (lf 61030211084331) (lf 61030211084331)) (node (lf 3424627) (lf 1071975467966119948) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1409359877) (lf 94567328546860) (lf 6272613645666841002010) (lf 1409359877)) (node (lf 10847144904496058220550) (lf 1053952271081603112) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6107619411) (lf 1103478674856214536) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 138003609223262) (lf 2039929) (lf 2039929))) (node (node (lf 1302673) (lf 109964048818248) (lf 747687703466000420) (lf 1302673)) (node (lf 16040452263) (lf 8412697176895033917484) (lf 16040452263) (lf 16040452263)) (node (lf 761941) (lf 1130514567077117972) (lf 761941) (lf 761941)) (node (lf 3326231) (lf 6272640657369000624136) (lf 3326231) (lf 3326231))) (node (node (lf 1252047976952643590) (lf 1117018060974129252) (lf 1044953872215113770) (lf 1252047976952643590)) (node (lf 5033746499) (lf 981894682144096328) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 134702523744288) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 675616915288408076) (lf 3178833) (lf 3178833))) (node (node (lf 121506572181645) (lf 8486403079600620503068) (lf 127557845188688) (lf 121506572181645)) (node (lf 119310502125765) (lf 1117002666804428872) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315742821) (lf 138003206193194) (lf 7315742821) (lf 7315742821)) (node (lf 3441021) (lf 972865490374623252) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11074183301) (lf 1116987274916986924) (lf 891813891624452122) (lf 11074183301)) (node (lf 57727649128485) (lf 1035953265466703912) (lf 57727649128485) (lf 57727649128485)) (node (lf 12544308434414017740820) (lf 1103509461182251016) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 208914994790492) (lf 5682263782215928414216) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 3288473613) (lf 136352327729159) (lf 1071957877390688292) (lf 3288473613)) (node (lf 3557187619) (lf 128655075131444) (lf 3557187619) (lf 3557187619)) (node (lf 6376087631) (lf 1103473178237517846) (lf 6376087631) (lf 6376087631)) (node (lf 3211559) (lf 8191147077034557440008) (lf 3211559) (lf 3211559))) (node (node (lf 12416458901) (lf 954848888546983964) (lf 1071975470382039088) (lf 12416458901)) (node (lf 11953940559313576148996) (lf 1026940574022533210) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 135805726941383) (lf 1103473179177041956) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440987) (lf 720652911562194956) (lf 3440987) (lf 3440987))) (node (node (lf 158331889221648) (lf 8486529180390187106332) (lf 158331889221648) (lf 158331889221648)) (node (lf 58829979639883) (lf 8486484175180238897236) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040927409) (lf 134703329247300) (lf 16040927409) (lf 16040927409)) (node (lf 136348502523915) (lf 882806691967041556) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 9740205138888510980100) (lf 119856096297012) (lf 828752502127362080) (lf 9740205138888510980100)) (node (lf 1053937981793255562) (lf 954863188104085548) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 65427317907479) (lf 1103475376589717516) (lf 65427317907479) (lf 65427317907479)) (node (lf 3260675) (lf 972859992011096072) (lf 3260675) (lf 3260675))) (node (node (lf 1543675923) (lf 1117002667811340360) (lf 792724799251415078) (lf 1543675923)) (node (lf 135801968320663) (lf 1117002666804314164) (lf 135801968320663) (lf 135801968320663)) (node (lf 6778806307) (lf 1103503964563554326) (lf 6778806307) (lf 6778806307)) (node (lf 3211569) (lf 8781532959386884407304) (lf 3211569) (lf 3211569))) (node (node (lf 6107144219) (lf 9150359765465805717532) (lf 1044946176573243466) (lf 6107144219)) (node (lf 8412670170696942895236) (lf 1117002671636545608) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500738633) (lf 1103509463061299236) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457383) (lf 1044936278015803404) (lf 3457383) (lf 3457383))) (node (node (lf 11476967587) (lf 12214239272) (lf 11476967587) (lf 11476967587)) (node (lf 14832672909) (lf 1053968763756265558) (lf 14832672909) (lf 14832672909)) (node (lf 2007251) (lf 138003206406212) (lf 2007251) (lf 2007251)) (node (lf 1116978478555529244) (lf 1044916484390387732) (lf 1116978478555529244) (lf 1116978478555529244)))))) (node (node (node (node (node (lf 286725) (lf 9060122664) (lf 693636811356061718) (lf 286725)) (node (lf 15235080355) (lf 119852807651368) (lf 15235080355) (lf 15235080355)) (node (lf 14765555852) (lf 8634112174264247173210) (lf 14765555852) (lf 14765555852)) (node (lf 2023603) (lf 138001997496390) (lf 2023603) (lf 2023603))) (node (node (lf 900799099506311300) (lf 126452897726516) (lf 7305658338692754096160) (lf 900799099506311300)) (node (lf 59926403964965) (lf 1053942379906416684) (lf 59926403964965) (lf 59926403964965)) (node (lf 14564368585) (lf 1103490769752735756) (lf 14564368585) (lf 14564368585)) (node (lf 3350935) (lf 828747002958528520) (lf 3350935) (lf 3350935))) (node (node (lf 10403094675) (lf 981901273039798283) (lf 909828290939273254) (lf 10403094675)) (node (lf 1107986675685179542) (lf 1053958868151468084) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15772459235) (lf 1130534358420930582) (lf 15772459235) (lf 15772459235)) (node (lf 3391797) (lf 909801896888844296) (lf 3391797) (lf 3391797))) (node (node (lf 120407060603027) (lf 85767678754844) (lf 122060287705182) (lf 120407060603027)) (node (lf 56630151028807) (lf 1053958873923010644) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904835916005) (lf 1103478676869480486) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539307) (lf 972886380558991372) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1335431) (lf 119856096297000) (lf 118759605059606) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 12885606440) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16040714439) (lf 1130485978969063432) (lf 16040714439) (lf 16040714439)) (node (lf 2023543) (lf 1130534361910591562) (lf 2023543) (lf 2023543))) (node (node (lf 11611021453) (lf 125356540518500) (lf 891800692518862880) (lf 11611021453)) (node (lf 103915460010125) (lf 9150485875051465343020) (lf 103915460010125) (lf 103915460010125)) (node (lf 122610245066907) (lf 1103473178103300116) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 972865489569316872) (lf 3244303) (lf 3244303))) (node (node (lf 14295408787) (lf 136347495612427) (lf 1071975469710950438) (lf 14295408787)) (node (lf 106115557171377) (lf 1117021358502264884) (lf 106115557171377) (lf 106115557171377)) (node (lf 107598678058756990325784612) (lf 999883787524096026) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3211591) (lf 6493920523659648335884) (lf 3211591) (lf 3211591))) (node (node (lf 10478164980977407000588) (lf 954868684588482588) (lf 118760544010310) (lf 10478164980977407000588)) (node (lf 40136939708425) (lf 1117021363334217834) (lf 40136939708425) (lf 40136939708425)) (node (lf 13355938164705535475786) (lf 1130534359494672422) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3408249) (lf 6125012668180596998164) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630618117) (lf 954857684640038919) (lf 6272631660065350516762) (lf 4630618117)) (node (lf 1035923583015338118) (lf 1035944469373550632) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698586323) (lf 1130511267736879112) (lf 14698586323) (lf 14698586323)) (node (lf 136905775325369) (lf 1130531064717836382) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695883) (lf 12886040662) (lf 972870989006585892) (lf 1695883)) (node (lf 167129056083984) (lf 9150611975841031946284) (lf 167129056083984) (lf 167129056083984)) (node (lf 14832853149) (lf 1103503964429336596) (lf 14832853149) (lf 14832853149)) (node (lf 3440925) (lf 972868788104249352) (lf 3440925) (lf 3440925))) (node (node (lf 819742003734659206) (lf 1053968765970890854) (lf 118759605272624) (lf 819742003734659206)) (node (lf 15235326147) (lf 116560447062100) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 1130514567882424352) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391829) (lf 828747003226963980) (lf 3391829) (lf 3391829))) (node (node (lf 8117414155484147122316) (lf 8486457122796149047324) (lf 1071984269159415912) (lf 8117414155484147122316)) (node (lf 128106595147913) (lf 8486529204579442917448) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960551) (lf 1130534359763107882) (lf 7449960551) (lf 7449960551)) (node (lf 3383707) (lf 828753600833699860) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 12885327883) (lf 1071957876719599642) (lf 188423)) (node (lf 10920940892388331913224) (lf 105564659417132) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 117112149942421) (lf 1130484879725854732) (lf 117112149942421) (lf 117112149942421)) (node (lf 1810621) (lf 666607517010395144) (lf 1810621) (lf 1810621))) (node (node (lf 3288604689) (lf 109960223178824) (lf 118758262308900) (lf 3288604689)) (node (lf 29140480991253) (lf 119859653066804) (lf 29140480991253) (lf 29140480991253)) (node (lf 14966964382) (lf 134702523662358) (lf 14966964382) (lf 14966964382)) (node (lf 3457321) (lf 101164197216264) (lf 3457321) (lf 3457321))) (node (node (lf 12416458889) (lf 1116978477548240924) (lf 999906881764573252) (lf 12416458889)) (node (lf 15369543875) (lf 1053967669344944228) (lf 15369543875) (lf 15369543875)) (node (lf 8781695141208057757862) (lf 134702523777060) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408225) (lf 972867688861040652) (lf 3408225) (lf 3408225))) (node (node (lf 12953329821) (lf 9150638988642703196188) (lf 12953329821) (lf 12953329821)) (node (lf 99740291233317385788735498) (lf 9150611997831264501844) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1900720) (lf 16845832272) (lf 1900720) (lf 1900720)) (node (lf 85765396856843) (lf 7305793440084505690132) (lf 85765396856843) (lf 85765396856843))))) (node (node (node (node (lf 548875) (lf 12214951976) (lf 972865490508840982) (lf 548875)) (node (lf 1351717) (lf 136347495333928) (lf 1351717) (lf 1351717)) (node (lf 6376005711) (lf 9150639028225121796196) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 1130525565549002822) (lf 1859795) (lf 1859795))) (node (node (lf 352267) (lf 136347495333899) (lf 7305676353091263610912) (lf 352267)) (node (lf 11068532859376786292772) (lf 105564659695660) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1794139) (lf 134704671064076) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 693629114774667272) (lf 3227913) (lf 3227913))) (node (node (lf 12013723795) (lf 1117009264881107028) (lf 1044936279760633894) (lf 12013723795)) (node (lf 16711622839) (lf 126450683002932) (lf 16711622839) (lf 16711622839)) (node (lf 15504007363) (lf 1130494776270176282) (lf 15504007363) (lf 15504007363)) (node (lf 3522869) (lf 1071931485487497224) (lf 3522869) (lf 3522869))) (node (node (lf 981871590655615114) (lf 1053928081825628188) (lf 1071978769453793374) (lf 981871590655615114)) (node (lf 98531217821732469624815622) (lf 126456722931798) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712016101) (lf 138001058676774) (lf 16712016101) (lf 16712016101)) (node (lf 3244399) (lf 8191264172823892541452) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1597579) (lf 126450682626059) (lf 972886381230080022) (lf 1597579)) (node (lf 94569074278532) (lf 128655746220072) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436416017) (lf 1130491476527284232) (lf 5436416017) (lf 5436416017)) (node (lf 974951) (lf 138003608223824) (lf 974951) (lf 974951))) (node (node (lf 11611119757) (lf 128655075131399) (lf 909815091028377632) (lf 11611119757)) (node (lf 846771849111306380) (lf 8486457131592242069548) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9224371956933029675162) (lf 1103478675661520916) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195157) (lf 6493992579054663139336) (lf 3195157) (lf 3195157))) (node (node (lf 14295408773) (lf 1117012563415990362) (lf 101166478917674) (lf 14295408773)) (node (lf 106115490054304) (lf 119859653820506) (lf 106115490054304) (lf 106115490054304)) (node (lf 128108474425509) (lf 1103472079396962336) (lf 128108474425509) (lf 128108474425509)) (node (lf 3342663) (lf 7453151215494289850380) (lf 3342663) (lf 3342663))) (node (node (lf 86322065875085) (lf 1035933477881298972) (lf 1044953874094161990) (lf 86322065875085)) (node (lf 57729796874309) (lf 8486457146985404858440) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407411765419) (lf 1130511270018580522) (lf 131407411765419) (lf 131407411765419)) (node (lf 3506553) (lf 693635711844433940) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9463472261) (lf 1026915282369413164) (lf 7305658335394219212826) (lf 9463472261)) (node (lf 26940786663461) (lf 125351037157416) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698569875) (lf 1130514566271811592) (lf 14698569875) (lf 14698569875)) (node (lf 1121531563521802424) (lf 5903588682303826657288) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1433759) (lf 125357211287563) (lf 8560081973902582349860) (lf 1433759)) (node (lf 106114751766673) (lf 12886392884) (lf 106114751766673) (lf 106114751766673)) (node (lf 1826911) (lf 1103512760522489876) (lf 1826911) (lf 1826911)) (node (lf 3178785) (lf 765686708812726280) (lf 3178785) (lf 3178785))) (node (node (lf 10805764233) (lf 1117021358502264843) (lf 891809488611885104) (lf 10805764233)) (node (lf 14161633475) (lf 1053958873251922004) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643239) (lf 138003206111264) (lf 128108608643239) (lf 128108608643239)) (node (lf 3539285) (lf 972862191302819852) (lf 3539285) (lf 3539285))) (node (node (lf 14966595743) (lf 1026906483659030556) (lf 14966595743) (lf 14966595743)) (node (lf 128107668906121) (lf 9150639012831959007304) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943847) (lf 134701986218032) (lf 16040943847) (lf 16040943847)) (node (lf 85770966892555) (lf 8191102047635353419796) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 1237127) (lf 116557292929076) (lf 972886381498515482) (lf 1237127)) (node (lf 96218878664867) (lf 981879282806980652) (lf 96218878664867) (lf 96218878664867)) (node (lf 9003002018649834406084) (lf 1130488178260787212) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 909407) (lf 5682272789415183171592) (lf 909407) (lf 909407))) (node (node (lf 10805715085) (lf 1026930672914726919) (lf 1071975469576732708) (lf 10805715085)) (node (lf 1387172460461588500) (lf 136352327729204) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 193520355475536) (lf 1130512368188047382) (lf 193520355475536) (lf 193520355475536)) (node (lf 3260715) (lf 1071957875511640072) (lf 3260715) (lf 3260715))) (node (node (lf 828750302433935496) (lf 7379472334386467536924) (lf 118760544862278) (lf 828750302433935496)) (node (lf 13490495621) (lf 1117021362663129194) (lf 13490495621) (lf 13490495621)) (node (lf 1908841) (lf 1103492970386636836) (lf 1908841) (lf 1908841)) (node (lf 3539297) (lf 972868788372684812) (lf 3539297) (lf 3539297))) (node (node (lf 1335331) (lf 900814488306286632) (lf 1335331) (lf 1335331)) (node (lf 15772246211) (lf 1026940568519524438) (lf 15772246211) (lf 15772246211)) (node (lf 811091) (lf 134705745166440) (lf 811091) (lf 811091)) (node (lf 85770967367708) (lf 7453376399873705295892) (lf 85770967367708) (lf 85770967367708))))) (node (node (node (node (lf 77978150488493595035746308) (lf 109955994943495) (lf 828753600967917590) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 12214517800) (lf 55528894275619) (lf 55528894275619)) (node (lf 7449731147) (lf 137999447662624) (lf 7449731147) (lf 7449731147)) (node (lf 2007157) (lf 1130534361642156102) (lf 2007157) (lf 2007157))) (node (node (lf 1400971) (lf 109963377696840) (lf 891813892027105312) (lf 1400971)) (node (lf 103915728511147) (lf 1053947877464555564) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232909840411) (lf 1103509461450686476) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 6125039683181291503624) (lf 3178765) (lf 3178765))) (node (node (lf 7748434236364146507923) (lf 119852807929867) (lf 891803991053746214) (lf 7748434236364146507923)) (node (lf 417819) (lf 1035947767908483124) (lf 417819) (lf 417819)) (node (lf 1876069) (lf 138001058578458) (lf 1876069) (lf 1876069)) (node (lf 3473723) (lf 8560289124092278980616) (lf 3473723) (lf 3473723))) (node (node (lf 18143888236565) (lf 954863187030343708) (lf 8191246189211708604484) (lf 18143888236565)) (node (lf 927851487757353094) (lf 1035947773948379226) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1117020816129425608) (lf 1130514568285077542) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3482023) (lf 1044912086343876620) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7158066364012550996100) (lf 136348770959400) (lf 1044917583902015510) (lf 7158066364012550996100)) (node (lf 125355869642884) (lf 981894675969933352) (lf 125355869642884) (lf 125355869642884)) (node (lf 6107603027) (lf 1130494775062216712) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 138004682096720) (lf 16712130743) (lf 16712130743))) (node (node (lf 1216014781417340934) (lf 136351656763512) (lf 1071975469308297248) (lf 1216014781417340934)) (node (lf 16040468655) (lf 1026915279752052780) (lf 16040468655) (lf 16040468655)) (node (lf 761947) (lf 1103489670777962516) (lf 761947) (lf 761947)) (node (lf 3227927) (lf 972867688592605192) (lf 3227927) (lf 3227927))) (node (node (lf 152833659912198) (lf 1035953265466703883) (lf 1071957877793341482) (lf 152833659912198)) (node (lf 1597507) (lf 136352328237176) (lf 1597507) (lf 1597507)) (node (lf 1099005867797004452) (lf 1103475377931894816) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3244363) (lf 8559955859918876213260) (lf 3244363) (lf 3244363))) (node (node (lf 88521223348365) (lf 900805693153017884) (lf 999917878088810570) (lf 88521223348365)) (node (lf 12101532530700077023300) (lf 1026930672914841672) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1126030764498567338) (lf 134701583564842) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3375485) (lf 828750302298767380) (lf 3375485) (lf 3375485)))) (node (node (node (lf 10000375941) (lf 1053936880133685292) (lf 8191120065332397817882) (lf 10000375941)) (node (lf 57727649128487) (lf 1026940568519524392) (lf 57727649128487) (lf 57727649128487)) (node (lf 46734814781461) (lf 138003205914632) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056411) (lf 7305541231908302716936) (lf 2056411) (lf 2056411))) (node (node (lf 1187857) (lf 126456723234918) (lf 118759605174308) (lf 1187857)) (node (lf 864788446912544912) (lf 119858981978164) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 778327) (lf 1130491477466808342) (lf 778327) (lf 778327)) (node (lf 3195173) (lf 7231916385199915925512) (lf 3195173) (lf 3195173))) (node (node (lf 14563860617) (lf 100066027438108) (lf 1044931877553176624) (lf 14563860617)) (node (lf 55531042054213) (lf 126456051843158) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805324288167) (lf 1130531060557086752) (lf 135805324288167) (lf 135805324288167)) (node (lf 3490135) (lf 6272613637970259607564) (lf 3490135) (lf 3490135))) (node (node (lf 999887088878043286) (lf 8486484144393913319452) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1044953874296258696) (lf 1053958868151484500) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040911023) (lf 1103503966308384816) (lf 16040911023) (lf 16040911023)) (node (lf 12886007819) (lf 7305703368091958116372) (lf 12886007819) (lf 12886007819)))) (node (node (node (lf 40134925950981) (lf 5771788299) (lf 999917874867585050) (lf 40134925950981)) (node (lf 8633859947400709554314) (lf 1116987273641361452) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9003002018649834291348) (lf 1130493675819008012) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195139) (lf 7231799291609604079624) (lf 3195139) (lf 3195139))) (node (node (lf 11879587985) (lf 1035937872303685643) (lf 972870989140803622) (lf 11879587985)) (node (lf 135802102669479) (lf 1026930672914726964) (lf 135802102669479) (lf 135802102669479)) (node (lf 1859683) (lf 137998776270870) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 972885280778911752) (lf 3457325) (lf 3457325))) (node (node (lf 972878685320429704) (lf 8412490002516081475612) (lf 111063023091786) (lf 972878685320429704)) (node (lf 14295801989) (lf 1026930679088971848) (lf 14295801989) (lf 14295801989)) (node (lf 66527500755017) (lf 134704671260708) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457381) (lf 972874285930905612) (lf 3457381) (lf 3457381))) (node (node (lf 3422871587) (lf 1035922479140667432) (lf 3422871587) (lf 3422871587)) (node (lf 14832722117) (lf 1035953265466703958) (lf 14832722117) (lf 14832722117)) (node (lf 2023669) (lf 134703328395332) (lf 2023669) (lf 2023669)) (node (lf 1035913683047514123) (lf 8560181044298291658772) (lf 1035913683047514123) (lf 1035913683047514123))))) (node (node (node (node (lf 1335429) (lf 116557292929064) (lf 972874286601994262) (lf 1335429)) (node (lf 29139809902597) (lf 128655075131432) (lf 29139809902597) (lf 29139809902597)) (node (lf 13893198023) (lf 1130480481410842632) (lf 13893198023) (lf 13893198023)) (node (lf 958517) (lf 138003206455370) (lf 958517) (lf 958517))) (node (node (lf 9887580933094851559428) (lf 12214919254) (lf 1071957877122252832) (lf 9887580933094851559428)) (node (lf 103915460059277) (lf 8043681230626878980140) (lf 103915460059277) (lf 103915460059277)) (node (lf 12765570287955624935450) (lf 1130488178797658132) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3293453) (lf 7231844327605877866504) (lf 3293453) (lf 3293453))) (node (node (lf 46732801187861) (lf 126450683002891) (lf 999890383050244134) (lf 46732801187861)) (node (lf 12953559213) (lf 1053967664244621364) (lf 12953559213) (lf 12953559213)) (node (lf 57731139018789) (lf 1130514567479771162) (lf 57731139018789) (lf 57731139018789)) (node (lf 3547567) (lf 5903624713299868942348) (lf 3547567) (lf 3547567))) (node (node (lf 51129237069837) (lf 1035927980323160092) (lf 1044942872669454404) (lf 51129237069837)) (node (lf 1035941177349128326) (lf 1053967670016032868) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 59930564976683) (lf 1103503965637296166) (lf 59930564976683) (lf 59930564976683)) (node (lf 3473779) (lf 8781650055176219508748) (lf 3473779) (lf 3473779)))) (node (node (node (lf 2483101701) (lf 100067101990956) (lf 828750302701420570) (lf 2483101701)) (node (lf 1324114368224616454) (lf 1117002666804314152) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 5839151171) (lf 1130500272620437512) (lf 5839151171) (lf 5839151171)) (node (lf 1693419988264583272) (lf 134705745428584) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1433745) (lf 116561118134279) (lf 972868789983297572) (lf 1433745)) (node (lf 1450033) (lf 8634058105779951190060) (lf 1450033) (lf 1450033)) (node (lf 761885) (lf 134700107169812) (lf 761885) (lf 761885)) (node (lf 3195163) (lf 6494001586253917896712) (lf 3195163) (lf 3195163))) (node (node (lf 10671546515) (lf 1117018059967332363) (lf 1071975469979385898) (lf 10671546515)) (node (lf 6644392003) (lf 1026930678417883208) (lf 6644392003) (lf 6644392003)) (node (lf 61029942616135) (lf 138001058627616) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211601) (lf 972859992279531532) (lf 3211601) (lf 3211601))) (node (node (lf 6936696433977169445004) (lf 8633977032190565351452) (lf 130856380121168) (lf 6936696433977169445004)) (node (lf 128106595147973) (lf 8412697192288196706376) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742765) (lf 1103503965905731626) (lf 7315742765) (lf 7315742765)) (node (lf 3473789) (lf 828752501322055700) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13221666949) (lf 12214919220) (lf 101165405175834) (lf 13221666949)) (node (lf 57727112224777) (lf 1117018059967332392) (lf 57727112224777) (lf 57727112224777)) (node (lf 102762974726246480931749908) (lf 1130531058946473992) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056413) (lf 5903624711100845686792) (lf 2056413) (lf 2056413))) (node (node (lf 5435957261) (lf 136352327852152) (lf 7305793448880598712356) (lf 5435957261)) (node (lf 3557187603) (lf 136351656640564) (lf 3557187603) (lf 3557187603)) (node (lf 14967062734) (lf 1130494776001740822) (lf 14967062734) (lf 14967062734)) (node (lf 3227943) (lf 8560081958509419560968) (lf 3227943) (lf 3227943))) (node (node (lf 14563942549) (lf 85767678656540) (lf 891820490707484740) (lf 14563942549)) (node (lf 13490495683) (lf 1035947773277290586) (lf 13490495683) (lf 13490495683)) (node (lf 135805726941351) (lf 1103475378200330276) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490139) (lf 972865489837752332) (lf 3490139) (lf 3490139))) (node (node (lf 10805829789) (lf 8634103132980131954716) (lf 10805829789) (lf 10805829789)) (node (lf 58829979607107) (lf 8634058127770183745620) (lf 58829979607107) (lf 58829979607107)) (node (lf 1949928) (lf 134703463465030) (lf 1949928) (lf 1949928)) (node (lf 85770966990876) (lf 891813891221798932) (lf 85770966990876) (lf 85770966990876)))) (node (node (node (lf 79791760605864921497911300) (lf 125351036878855) (lf 7305649331493499338784) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 100067101556780) (lf 1417261) (lf 1417261)) (node (lf 12618104422856248672326) (lf 1130496974353940492) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3285391) (lf 5903651732698609958920) (lf 3285391) (lf 3285391))) (node (node (lf 1812111379) (lf 1117002666804314123) (lf 972874287675736102) (lf 1812111379)) (node (lf 828762948696850582) (lf 116554004594740) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 7181492323) (lf 1130525562327777302) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 891787498379329544) (lf 3244337) (lf 3244337))) (node (node (lf 6107127827) (lf 100066027536412) (lf 14497022032) (lf 6107127827)) (node (lf 1630279) (lf 116561118150740) (lf 1630279) (lf 1630279)) (node (lf 66527500738601) (lf 1130531060825522212) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359083) (lf 882782498147827724) (lf 3359083) (lf 3359083))) (node (node (lf 12013838499) (lf 12885327912) (lf 12013838499) (lf 12013838499)) (node (lf 14765605060) (lf 1117019159478976598) (lf 14765605060) (lf 14765605060)) (node (lf 2007219) (lf 1130525565414785092) (lf 2007219) (lf 2007219)) (node (lf 1116978477548142603) (lf 1071938082557263892) (lf 1116978477548142603) (lf 1116978477548142603)))))) (node (node (node (node (node (lf 548869) (lf 3489988619) (lf 8191048005539336503318) (lf 548869)) (node (lf 12013887651) (lf 125351036878888) (lf 12013887651) (lf 12013887651)) (node (lf 1695823) (lf 9150621008329054142554) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 118760544313414) (lf 2056419) (lf 2056419))) (node (node (lf 1138699) (lf 126450682724363) (lf 747685504442744864) (lf 1138699)) (node (lf 26941055082509) (lf 1116992774689718316) (lf 26941055082509) (lf 26941055082509)) (node (lf 16711885013) (lf 1130512367516958732) (lf 16711885013) (lf 16711885013)) (node (lf 3514795) (lf 7231817306008113594376) (lf 3514795) (lf 3514795))) (node (node (lf 12013707411) (lf 1026937272333533268) (lf 101166210482214) (lf 12013707411)) (node (lf 1107986125593821334) (lf 1117009263874179124) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15369789635) (lf 1130491477735243802) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 118756383260680) (lf 3424565) (lf 3424565))) (node (node (lf 120407194820755) (lf 981870486713958428) (lf 127557845844072) (lf 120407194820755)) (node (lf 56630687899719) (lf 1117009268706312276) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608659657) (lf 1130500274633703462) (lf 128108608659657) (lf 128108608659657)) (node (lf 3195245) (lf 8191246158425383026700) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1597575) (lf 125353386082344) (lf 1044936278686892054) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 119859653066792) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040845519) (lf 1103466580228128776) (lf 16040845519) (lf 16040845519)) (node (lf 991351) (lf 16443441232) (lf 991351) (lf 991351))) (node (node (lf 95118293049477) (lf 126456052113510) (lf 972886381901168672) (lf 95118293049477)) (node (lf 846773498580123812) (lf 954857684774584364) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 122610245001371) (lf 1130494775867523092) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 8560009900915381501960) (lf 3260687) (lf 3260687))) (node (node (lf 117108525670547) (lf 1026940571136852058) (lf 8560289140584953397286) (lf 117108525670547)) (node (lf 106115557171361) (lf 109964049170504) (lf 106115557171361) (lf 106115557171361)) (node (lf 107598678076771388835266596) (lf 1130525562596212762) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227975) (lf 828743704692031500) (lf 3227975) (lf 3227975))) (node (node (lf 88521223397525) (lf 105563585953820) (lf 999907975236288582) (lf 88521223397525)) (node (lf 57729796874311) (lf 954873077937373256) (lf 57729796874311) (lf 57729796874311)) (node (lf 13355938164705535475754) (lf 1130500274902138922) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3424633) (lf 6272586620770541846548) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483200005) (lf 954857688062918700) (lf 8560027925209495666714) (lf 2483200005)) (node (lf 1035927981061849222) (lf 1053958868151468072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14295916739) (lf 1103490769484300296) (lf 14295916739) (lf 14295916739)) (node (lf 136904835801273) (lf 1130534363252768862) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1302663) (lf 119859653435482) (lf 828759099465662500) (lf 1302663)) (node (lf 106114751783085) (lf 8634112148975479734316) (lf 106114751783085) (lf 106114751783085)) (node (lf 1810645) (lf 1130525562193559572) (lf 1810645) (lf 1810645)) (node (lf 3473693) (lf 8191102041038283653128) (lf 3473693) (lf 3473693))) (node (node (lf 10134659209) (lf 1117019160485757030) (lf 1044936280431722544) (lf 10134659209)) (node (lf 13624729795) (lf 981901279213862996) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 134700912476192) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424597) (lf 7305604284502109274124) (lf 3424597) (lf 3424597))) (node (node (lf 8117414157133615890572) (lf 8634031075386093895708) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 128107668906181) (lf 9150611991234194735176) (lf 128107668906181) (lf 128107668906181)) (node (lf 61030076833871) (lf 1103490772168654896) (lf 61030076833871) (lf 61030076833871)) (node (lf 3408255) (lf 7305658332095684329492) (lf 3408255) (lf 3408255)))) (node (node (node (lf 319495) (lf 12886040628) (lf 7305793443383040573466) (lf 319495)) (node (lf 1400875) (lf 900814488306352172) (lf 1400875) (lf 1400875)) (node (lf 121510599237829) (lf 1103464381473275916) (lf 121510599237829) (lf 121510599237829)) (node (lf 137455329837244) (lf 972858892499451912) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 5436088337) (lf 109960491614280) (lf 1044925280483409956) (lf 5436088337)) (node (lf 1387172460461703204) (lf 125357211287604) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610177917086) (lf 138001058545686) (lf 122610177917086) (lf 122610177917086)) (node (lf 3162411) (lf 118759604944904) (lf 3162411) (lf 3162411))) (node (node (lf 14563942537) (lf 774704901304713244) (lf 1044942878038360132) (lf 14563942537)) (node (lf 125908377182403) (lf 1117018064128245860) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076843046387410583718) (lf 138001058660388) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440993) (lf 828753600296828940) (lf 3440993) (lf 3440993))) (node (node (lf 106113677893777) (lf 94561490010152) (lf 106113677893777) (lf 106113677893777)) (node (lf 14698537163) (lf 8634112170965712289876) (lf 14698537163) (lf 14698537163)) (node (lf 974947) (lf 16443441336) (lf 974947) (lf 974947)) (node (lf 100066028249116) (lf 882786896194338836) (lf 100066028249116) (lf 100066028249116))))) (node (node (node (node (lf 286739) (lf 12885229575) (lf 828752501456273430) (lf 286739)) (node (lf 24741763391523) (lf 12886392872) (lf 24741763391523) (lf 24741763391523)) (node (lf 7449747535) (lf 9150639029324633423974) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 1103509465343000646) (lf 1859763) (lf 1859763))) (node (node (lf 614411) (lf 136348770959412) (lf 972870988738150432) (lf 614411)) (node (lf 11068532859376786292748) (lf 981890283426496556) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52233044189259) (lf 138003205947404) (lf 52233044189259) (lf 52233044189259)) (node (lf 3260681) (lf 972862191034384392) (lf 3260681) (lf 3260681))) (node (node (lf 14161207443) (lf 1117009263874179083) (lf 1071957877524906022) (lf 14161207443)) (node (lf 16711688377) (lf 128649974693940) (lf 16711688377) (lf 16711688377)) (node (lf 15504007331) (lf 1130496975293464602) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 999917873659625480) (lf 3359035) (lf 3359035))) (node (node (lf 981870491076804746) (lf 1116978477548339228) (lf 1071984267011932264) (lf 981870491076804746)) (node (lf 98531217821735768226848774) (lf 128655746220118) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638241481) (lf 1130511269750145062) (lf 15638241481) (lf 15638241481)) (node (lf 3285391) (lf 8781559983183671934988) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 126453166161960) (lf 8191246163922941165590) (lf 1335443)) (node (lf 125355869642914) (lf 136352327729192) (lf 125355869642914) (lf 125355869642914)) (node (lf 1513254010252492816) (lf 1103472077786349576) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 974935) (lf 134705744511056) (lf 974935) (lf 974935))) (node (node (lf 6346382602072256233604) (lf 128655075369066) (lf 118757993873440) (lf 6346382602072256233604)) (node (lf 846773498580074636) (lf 8634031084182186917932) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 9224371956933029609626) (lf 1130500273425743892) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227925) (lf 828752500516749320) (lf 3227925) (lf 3227925))) (node (node (lf 117108525670533) (lf 1117012562409111563) (lf 118759605223466) (lf 117108525670533)) (node (lf 106115489988768) (lf 125357211959396) (lf 106115489988768) (lf 106115489988768)) (node (lf 125909316706469) (lf 1130493677161185312) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457353) (lf 666609716033650700) (lf 3457353) (lf 3457353))) (node (node (lf 103914386186389) (lf 1053947876390813724) (lf 1071975471858434118) (lf 103914386186389)) (node (lf 44535120437257) (lf 8634031099575349706824) (lf 44535120437257) (lf 44535120437257)) (node (lf 129207851638955) (lf 1103490771766001706) (lf 129207851638955) (lf 129207851638955)) (node (lf 3539321) (lf 972862191839690772) (lf 3539321) (lf 3539321)))) (node (node (node (lf 10000343173) (lf 1035922481355735084) (lf 7453232287984164061210) (lf 10000343173)) (node (lf 22542605918217) (lf 126450683002920) (lf 22542605918217) (lf 22542605918217)) (node (lf 981901281160872082) (lf 134699301863432) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 9187586568371679461560) (lf 6272523563778688778248) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1695903) (lf 125357211607140) (lf 882806693040783396) (lf 1695903)) (node (lf 12953460909) (lf 109963377180724) (lf 12953460909) (lf 12953460909)) (node (lf 6376087639) (lf 1103466581167652886) (lf 6376087639) (lf 6376087639)) (node (lf 3211553) (lf 972870987127537672) (lf 3211553) (lf 3211553))) (node (node (lf 12416458903) (lf 1117021359777448042) (lf 972886382974910512) (lf 12416458903)) (node (lf 15235375299) (lf 1117009268035223636) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777095) (lf 1103503965234642976) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359063) (lf 8191048000041778364428) (lf 3359063) (lf 3359063))) (node (node (lf 10671579287) (lf 1035913683047989276) (lf 10671579287) (lf 10671579287)) (node (lf 1044953874296258756) (lf 981901273039814740) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040943823) (lf 138000521101360) (lf 16040943823) (lf 16040943823)) (node (lf 9060024331) (lf 972870987932844052) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 1368199) (lf 116553870114827) (lf 8191246166121964421146) (lf 1368199)) (node (lf 129204361732267) (lf 1026915279751774252) (lf 129204361732267) (lf 129204361732267)) (node (lf 9003002018649834406036) (lf 1103469879031496716) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 210014640652382) (lf 5903633718300100444168) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 11879456909) (lf 1026930675263766600) (lf 8560289139485441769508) (lf 11879456909)) (node (lf 101717107957927) (lf 954873077803057204) (lf 101717107957927) (lf 101717107957927)) (node (lf 193520355475488) (lf 1103492969447112726) (lf 193520355475488) (lf 193520355475488)) (node (lf 3326251) (lf 7305793433487435923464) (lf 3326251) (lf 3326251))) (node (node (lf 972865490509791368) (lf 7822194192156302082076) (lf 999907981276201030) (lf 972865490509791368)) (node (lf 125908377215173) (lf 954873085050912840) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755045) (lf 1130514568150859812) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375461) (lf 8191102043237306908684) (lf 3375461) (lf 3375461))) (node (node (lf 2617548835) (lf 954857684640038952) (lf 2617548835) (lf 2617548835)) (node (lf 15772377291) (lf 1035947767908483158) (lf 15772377291) (lf 15772377291)) (node (lf 811059) (lf 138004280049768) (lf 811059) (lf 811059)) (node (lf 1026906483658555399) (lf 891794095449096212) (lf 1026906483658555399) (lf 1026906483658555399))))) (node (node (node (node (lf 1106053) (lf 109960223064104) (lf 747680006884605974) (lf 1106053)) (node (lf 29140078370853) (lf 119858981978152) (lf 29140078370853) (lf 29140078370853)) (node (lf 6375989319) (lf 138000118751274) (lf 6375989319) (lf 6375989319)) (node (lf 991349) (lf 134703731048522) (lf 991349) (lf 991349))) (node (node (lf 1663115) (lf 109963377729608) (lf 101165807829024) (lf 1663115)) (node (lf 97318390292621) (lf 1116998272247857196) (lf 97318390292621) (lf 97318390292621)) (node (lf 50033349713947) (lf 1103512759985618956) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195149) (lf 6272613635771236352008) (lf 3195149) (lf 3195149))) (node (node (lf 1220629) (lf 119856096297046) (lf 972886382303821862) (lf 1220629)) (node (lf 352283) (lf 1053962166686400564) (lf 352283) (lf 352283)) (node (lf 57731139264549) (lf 1130511268944838682) (lf 57731139264549) (lf 57731139264549)) (node (lf 3506491) (lf 8781650052977196253192) (lf 3506491) (lf 3506491))) (node (node (lf 18143888236557) (lf 100066027814940) (lf 8560181070686570725444) (lf 18143888236557)) (node (lf 8486430125394151096454) (lf 1053962172457893978) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 134701315129382) (lf 1925227) (lf 1925227)) (node (lf 3359091) (lf 999917873928060940) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1089541) (lf 94567060111404) (lf 999917874599149590) (lf 1089541)) (node (lf 1368103) (lf 1026930672914726952) (lf 1368103) (lf 1368103)) (node (lf 5704933443) (lf 1103475376321282056) (lf 5704933443) (lf 5704933443)) (node (lf 16577781943) (lf 122060287156318) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187979) (lf 136351656796280) (lf 6494001601647080685604) (lf 1187979)) (node (lf 11745452199) (lf 1035922479141011500) (lf 11745452199) (lf 11745452199)) (node (lf 6241869909) (lf 1103490770289606676) (lf 6241869909) (lf 6241869909)) (node (lf 3277079) (lf 8191093033839028895752) (lf 3277079) (lf 3277079))) (node (node (lf 1252047976952643590) (lf 1035953267949748324) (lf 891806190077001770) (lf 1252047976952643590)) (node (lf 4765294659) (lf 954873084379824200) (lf 4765294659) (lf 4765294659)) (node (lf 1099004218327990436) (lf 1130496975696117792) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3293515) (lf 8781316788803793485836) (lf 3293515) (lf 3293515))) (node (node (lf 103914654638221) (lf 8043681221830785957916) (lf 1044953874362597450) (lf 103914654638221)) (node (lf 12101532526851584983048) (lf 1035937872303800392) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1126029114627145898) (lf 138000118448170) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3391869) (lf 7305631310497920057364) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11074117765) (lf 1116987274648551468) (lf 7305703371390492999706) (lf 11074117765)) (node (lf 57727112241161) (lf 1053962166686400552) (lf 57727112241161) (lf 57727112241161)) (node (lf 12544308438262509879364) (lf 1103503963624030216) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 958573) (lf 630578719991365640) (lf 958573) (lf 958573))) (node (node (lf 1140957193) (lf 128655746457706) (lf 999900283352629284) (lf 1140957193)) (node (lf 1466419) (lf 125356540198964) (lf 1466419) (lf 1466419)) (node (lf 778319) (lf 1103472078725873686) (lf 778319) (lf 778319)) (node (lf 3227941) (lf 792708306576998408) (lf 3227941) (lf 3227941))) (node (node (lf 14564139159) (lf 105563585576988) (lf 999917876343980080) (lf 14564139159)) (node (lf 55531042021381) (lf 128655075131478) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108608413863) (lf 1103512761327796256) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359067) (lf 828750301761896460) (lf 3359067) (lf 3359067))) (node (node (lf 1318945) (lf 8634058096983858167836) (lf 1318945) (lf 1318945)) (node (lf 1044953874296242312) (lf 1117009263874195540) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 131407411994831) (lf 1130525564072607792) (lf 131407411994831) (lf 131407411994831)) (node (lf 9060401163) (lf 792714903646765076) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 40134926016521) (lf 119855827861556) (lf 1071975468905644058) (lf 40134926016521)) (node (lf 1053937981860438154) (lf 105565331488812) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 47834326425623) (lf 1103473177566429196) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227907) (lf 7305586267904576503816) (lf 3227907) (lf 3227907))) (node (node (lf 792721505079361672) (lf 1053952271081603079) (lf 8191120071929467584550) (lf 792721505079361672)) (node (lf 135802102669463) (lf 1035937872303685684) (lf 135802102669463) (lf 135802102669463)) (node (lf 6913040483) (lf 134704671146006) (lf 6913040483) (lf 6913040483)) (node (lf 3522861) (lf 8191237149027105013768) (lf 3522861) (lf 3522861))) (node (node (lf 972878685320413320) (lf 8486276978811053899804) (lf 118760813297738) (lf 972878685320413320)) (node (lf 15369543813) (lf 1035937878343729224) (lf 15369543813) (lf 15369543813)) (node (lf 66527500754985) (lf 1103503965503078436) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506533) (lf 101164465651724) (lf 3506533) (lf 3506533))) (node (node (lf 6644097059) (lf 1053936877918584872) (lf 6644097059) (lf 6644097059)) (node (lf 13624713357) (lf 1053967664244621398) (lf 13624713357) (lf 13624713357)) (node (lf 2056437) (lf 138001863278660) (lf 2056437) (lf 2056437)) (node (lf 1053928083772227612) (lf 909808493958610964) (lf 1053928083772227612) (lf 1053928083772227612))))) (node (node (node (node (lf 1597573) (lf 9060401192) (lf 882806692101259286) (lf 1597573)) (node (lf 55528894308389) (lf 136351656640552) (lf 55528894308389) (lf 55528894308389)) (node (lf 14966972619) (lf 1103463281693196296) (lf 14966972619) (lf 14966972619)) (node (lf 2040053) (lf 1130525565817438282) (lf 2040053) (lf 2040053))) (node (node (lf 9887652990688889487364) (lf 12214952022) (lf 7305793446681575456800) (lf 9887652990688889487364)) (node (lf 103915728511141) (lf 8412616112101741101100) (lf 103915728511141) (lf 103915728511141)) (node (lf 12765561280206010400794) (lf 1103469879568367636) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3326221) (lf 7305631303900850290696) (lf 3326221) (lf 3326221))) (node (node (lf 10182836931262867980292) (lf 128649974693895) (lf 1044926379995037734) (lf 10182836931262867980292)) (node (lf 12953559197) (lf 1117018059967332404) (lf 12953559197) (lf 12953559197)) (node (lf 59930162274341) (lf 137999044706330) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195205) (lf 6051198665889813790732) (lf 3195205) (lf 3195205))) (node (node (lf 18143888187405) (lf 1053942378832674844) (lf 999917877686157380) (lf 18143888187405)) (node (lf 1646665) (lf 1117018064799334500) (lf 1646665) (lf 1646665)) (node (lf 61030076801099) (lf 1130525563401519142) (lf 61030076801099) (lf 61030076801099)) (node (lf 3506547) (lf 7305586274501646270484) (lf 3506547) (lf 3506547)))) (node (node (node (lf 4630585349) (lf 105564659351563) (lf 7305631313796454940698) (lf 4630585349)) (node (lf 1324114368157466630) (lf 116554004594728) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 5839151123) (lf 134702523547656) (lf 5839151123) (lf 5839151123)) (node (lf 1693419988264583272) (lf 138004280311912) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695889) (lf 116561118134283) (lf 8191102056431446442020) (lf 1695889)) (node (lf 1369121227708629008) (lf 9150566939844758159404) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 6241820701) (lf 137998642053140) (lf 6241820701) (lf 6241820701)) (node (lf 3277083) (lf 828753600028393480) (lf 3277083) (lf 3277083))) (node (node (lf 12282159251) (lf 1117018061242564708) (lf 8781650071668893925418) (lf 12282159251)) (node (lf 13356277955) (lf 1035937877672640584) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616103) (lf 1103489671583268896) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244369) (lf 8781325796003048243212) (lf 3244369) (lf 3244369))) (node (node (lf 8117288054694580748428) (lf 9150485866255372320796) (lf 1044957166320730192) (lf 8117288054694580748428)) (node (lf 110514274869385) (lf 8486484168583169130568) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693613) (lf 1130525563669954602) (lf 7315693613) (lf 7315693613)) (node (lf 3506557) (lf 7305649324896429572116) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221798021) (lf 12214239243) (lf 118759605092378) (lf 13221798021)) (node (lf 57727649128457) (lf 1117019159478976552) (lf 57727649128457) (lf 57727649128457)) (node (lf 12544308438262509764628) (lf 1103512759717183496) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2056381) (lf 828743704423596040) (lf 2056381) (lf 2056381))) (node (node (lf 2214731785) (lf 136352327729163) (lf 891802891542118436) (lf 2214731785)) (node (lf 12282388643) (lf 109964048269364) (lf 12282388643) (lf 12282388643)) (node (lf 122610177917086) (lf 1103475377260806166) (lf 122610177917086) (lf 122610177917086)) (node (lf 3260711) (lf 882806691161735176) (lf 3260711) (lf 3260711))) (node (node (lf 12416360585) (lf 981870486713860124) (lf 909834889216999492) (lf 12416360585)) (node (lf 117111478853827) (lf 1053962171786805338) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407143297191) (lf 1130496975964553252) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539291) (lf 6272631652368769122316) (lf 3539291) (lf 3539291))) (node (node (lf 106113677910173) (lf 9150611967044938924060) (lf 106113677910173) (lf 106113677910173)) (node (lf 12175256455500754599946) (lf 9150566961834990714964) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15973810352) (lf 134703731900490) (lf 15973810352) (lf 15973810352)) (node (lf 774704906874748956) (lf 101165002522644) (lf 774704906874748956) (lf 774704906874748956)))) (node (node (node (lf 9740205152082650513412) (lf 125353386082356) (lf 738678305187987488) (lf 9740205152082650513412)) (node (lf 26941055131685) (lf 981884785868357676) (lf 26941055131685) (lf 26941055131685)) (node (lf 12618104422856248672278) (lf 1130500272888872972) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293443) (lf 6051225685288554807304) (lf 3293443) (lf 3293443))) (node (node (lf 1812127763) (lf 1117002668079775816) (lf 8560081975002093977638) (lf 1812127763)) (node (lf 1107986675685277862) (lf 981901273039798324) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6913024067) (lf 1103509462121775126) (lf 6913024067) (lf 6913024067)) (node (lf 3309873) (lf 972886380290555912) (lf 3309873) (lf 3309873))) (node (node (lf 10404368996933625331722) (lf 105563585675292) (lf 122058139484240) (lf 10404368996933625331722)) (node (lf 47833655337027) (lf 981901279884951636) (lf 47833655337027) (lf 47833655337027)) (node (lf 57731139051561) (lf 1103512761596231716) (lf 57731139051561) (lf 57731139051561)) (node (lf 3391851) (lf 972885281047347212) (lf 3391851) (lf 3391851))) (node (node (lf 15235063971) (lf 109955995041832) (lf 15235063971) (lf 15235063971)) (node (lf 13557596300) (lf 1117021358502264918) (lf 13557596300) (lf 13557596300)) (node (lf 2056439) (lf 1103509465208782916) (lf 2056439) (lf 2056439)) (node (lf 1116978478823964700) (lf 999917874464931860) (lf 1116978478823964700) (lf 1116978478823964700)))))))
set_option maxRecDepth 524288 in
private def p39947 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb64174870d0e3a1ebc9af825d04ae342c93b8d0c82b3197c0ac815f06594d8e0e884d119f91a1e343874aa4ef0acc93b5361a43a13ba9afc6270c7d4d7604986550322063432f865d005e006c082822d0542071a9adc7c70eb31ee43ac46eb84d604d496586eaa6b30af42b693578b86177a9a7c653145a4d3c09986530c1617fc50e830906014d563d487a6a6a71aa405a534fa69e194c516830914394d46184832ca69f339c11a8d148e8b1ee43a2534d8c3a0b64174534b8ca62a529a4c0670ca64a1c11c92e51a1d4d1e30585ff060e4d163298b32a6870b6417353418126194c13c8277005e0334937533fa65a334263ac26706524ab463a8c7f0506358a99ec1c9255908d60e78234a677024c32a8105035a063a0dac0ed03694ce668785a11a3913862708c28a66f109c27153358676005298ac41708264c52978c0eb25e14cce0fc822ca4fb02ec060927ca66302bc00f805907e60ff2997d32f266231940ca8c6ca663067c0cb8c9ca65f3284683819918e14b4632992d10bb14cae15e85e08cfb19f4995532d826a03fc07d8c9ca657019c35386df016a172411f531d81ca3522373c7b10dcd31d698e8c7518f94ca632a86531b6648546d8532783e6151411f53258f421b72991c13519c14c8607080db18394c7e126825318614c7614382811abd4c6e368868d8f421a3298cc6550ca6313490a8c48a613019c1299308a62f16846ca53159b2a48546c9531380ca02d4964813aa623195423c84e71b3d4c3e07480b48e1f1f14387530d81ca0384616530b8c3a0b9c92e863e8df71ba437d82c098eb09fc63a5309807601e2983cd950a8a3802982c7b30d2d4c0e32a86531a1a34742a292151a3547762f9865b23ba1e5a980ce0525f238b2947c5230be64a3c3b752ff80ae02ba97ec7b30dd14bee03392e2a5f3108c96f52f7832e4bd605a809d25e71a843d88694a5e3024402680ae8ce700e4340807d04761a2400986730e460e2a977c41508323802961c72d0d0b02d434286aa8d031b6437086730d021a2439592c2a5db1a9405a4679816a1a8435286730cf21a2439392c3a58601f2975c0b507161a94974c7a10e4d4b9e03380691b254b960f6827aa5c707cc11d52e1867611e41c852df8caa139a96ec02f04f54b6e9568d38a5b3372c90a8dc8846b024c11a52d7a42a383296acd1b242a3472969c079000604d2968c40725891bee3d986faa59f4b2405a52cda58e02d2965c7a10d694b2635a87a10d494b1e33e86a6a58b02d435482c30dff1a0437f52c3800e0e2a960c08b011a343a95fc0e901c231420dac091036a49f295ec7b10d614aee032803d2573037c95bc079256b02d4940d2810d111afe3c786bea567194c100827aa5634a9c36652af8dbe19f633e86b702694a4694886d8a55b06a494f52ab8f621b6235ec7b30d794aa60fd827aa54f1ec439152a5881601a405a86a50cf21c9c2678388a5471ecc35152a183b602d494086cca53f195494ec09303194a6e05d82d4a53319cc3448078a52f1adc3c786dea52b04d403c92938d624a463d886888d5b1ecc356528f8f8a1e5a8fcc09723f14a3634086e0a5171f1c3bfc7b90efd49fe93f8e34a50b1b8405a86810d5108d632a9284845f08bc00e8234a513024c942528783e608e2942c10b03214a0e15f80b50df24a063d886a0a4ff195432980e9057e1be433986a1016a10242059278a4fb0154057527b8caa194c20b841324f3385490a8e24a4ef07e41215275a3a218f2939c071067e0e62938c01f006608b23dac7b50cb549be32a926d81260642935c42309cd49a62b685dca4cf188c1b484c708d94906920870e840b080c1028612a4cb187c187864c8d0f1a1c3d65263863e188c333526183ae0cca92fc353080949763d2925b8f721c1292cc67324af1cec21752558c620e1c23e52538c3e0c3432652518c6a187c185864ca46f187c91b524f83fe00d2926c4ef0c3610cc3b3874708b1492e2648666a49303442725247891248ca922c5930bb9490e26286668f871f0c920c7c50e0547f617487078cb647f4383523f8c2e190291ec4c30ccd1e6e3cd85f28e8f1ea43a3523b8e861d5e3e28756a4731d5c3e287a2a46f1624324523581ea0b52919c61f0b261922918c47d245f1d0c3a7c7c50e9d48b63d48706a4570b4c16580d2a453176c32451e38c0e17e48f15227863e199a912c2b704e9488e263837307f9488626183ef07f9487e276921d8f4e1ea43b3521b8c4214ca90cc61b0866115a90bc1fb053209ca90ac097083a0d1c1f952139e0e0e9c77f52118db21ec437c520f8846074c26f520d863a199a905c0710729482639492078f1e1ada902c3972407152c2a98612a40303140658034a3ff196c3b991fd8f521eea0ffc1fd03fe184a8fdc071083a0e528fcc41f07e547de03886490c660e728fac5dd0bca0ad421380d2a3e7073426f51f18172031c0f546518c3e19428f7c0cd03d547b603580f3010947ae03583cb01091386626849518b1137627080cf09b947a626591e78642199a8f2c6090bf6478e18f91e18996199a8efc4990cb61d5c8eec7c50f69476e15c8276a3b3080413951d78c2e18fc29191d58f4a1dc63dc8770a3a712d424d51d18f46473e3e287c2a39b111c2248034a397080415b824aa39312d426791c78876126231ec6170c79) (q (ReplayFast.packedGroup 6 0x171c98a8ca1019e030403186550ca648541f98d93066a0d0423c8389074a363a98ac6550ca64c529d3c41b081a105c93d85d90abe38129ccc3a507154da629d8244994308d40e88cfd039233542748cf498d3033c06686530aa217622e3c1c903a208d406780cd00c6194c2e38cd519fa037c9ca8ca118d202d435287a10dba4b941278cd926e233840f9823f0a7617649b452e5819a0304329928704724b946704ca1846a171c0e48cd501be182c2ff8237060e018c32f832f19c6094c44993988b8f07240398ca10b8e037c9868d388b8f32840bc84db0392074406780cd00c64a54129824f1a72358c2e3878f0d6e1b4c9c9538d819a0304329928704724b9469b529580c64b4c3b086e10472003c00292949943074406680c100c6194c9c68ca1274e4b4c3b086e1250e08e49d5d2e51b7d4b4e03186910d724b4a650d38d0392033403180df01ae31c499d9385194234dc07d92af250d4ea620d927aa74f13449c682350c1617fc11b83070caa285a9d2c4d502714e6e2ed8e449aab4e6c6aa539d9a8a48546a1538d8392093c12b93a103a24e749d28d79271a35f29d2c1d126e236fc6e185db274719b46e24d2f9a6e4dc469753a181be4e7e0718d48a73b05e426d81c903a2033c06680630b8e1e3c35b86d3272635446aa866d2737176c6ac53938182018c32a813503b603e49c95399846a074467e9395272f02d435087b10df20b12634c08d011233849c28c68a72b19543298413082e33c490a8ceca727064c0c752a9882602d22e3c1f3011a194c35386df016a08fc29d85c70bb249ec72352a3802a02d495186749ac7194c6b18da7012a4aa29c8c3170cda34a42ed8d2aa71f0ad42ec538ba71634aa9b8c1fb26e14e3633685db1b014e2e18b8dc48e431e843905389845e08cc9c3c1fb05551cb638d872ca70b0244329829704ed4e0e97980b4a703015c14d937f83f608b29bec6a301694dee15a85dca67b037c06b8d33267a31e29bcc0fd01f6343411a8cdca65b19549968135012603e40c75377862e369a9bac0950d9d4dce07782d4a6e3194c04a829304f14dbe15d85dea6db064c0ed536ba636076a9b2c2cf05554d8e02d9332a6bf018c06b809b00f64d3e3468698a68f03fc09a48af896a10ec267849a8dd303d4374470580de49da374c1c924de008c01782350126182c2ff83070566091445780d28c8302b415644db915a136c35886e926c60c2431386170e0a190263ac8d904c21b943d547058f4a1ee4382865326862baa46cc61726bd22be2e985dc831b024c32f865d0caa0acc16a80bb01de06343d3d26f020a071a388c0930cbe197432a801b00b6015c0c781910392071a26dc6e90d6222b4329871109b64d8c1848aea8e234d3c12c820d0d6208d404988ad0ca607249a3926f255a00bc38893410f4e085c5758c750652369a3d3c6b1012608340e492ad24de00bc38888ad046a4d1c329830915291c4632f8653055e0ab4375c2b104f51ba645686b126c60c3418486531749136e16c934f04ba187445686b100e64d8c9af87a70f521d9c3d287b90e221c1410f8217042208341848063046a0ba408b816f0dd6037c26d46cf8ca622ba26dc5f70caa181c32988d9172e2e7418d85350a6e09ac1e386e916f21ecc35186cf016a076c26d84b9085613b2375c6b1046a194c66a80fb11b21bac18d5363846a4d1e30585ff06014d163dc8710a5ff018c06f81db026a4b2c3684c9d8e821c6c34f46b19a461ac464e81631a294ace19f83948d3b1d8434e4cc781de0a8416a46b19a2a1ac4376c1691a451ac63588d110cbe197408b81c11a2a22b41848cc7265e2d5c68580ef01224bfc17982b319a24acc16a8065265a343c960827d0d6e07c43c786eca5ff22b468a8309269e34349a3824f02a630a2376c6ed04d5331e32989ae8d63197c32e8117038222b468a83090ca626bc32e8117115a345418485f70ca61824358846f198e2baa358c117265e341c0728d15269e055c0b58cd118520194996825904a61ac46858d0d0f62015c0fc86f9045a09f41614cc7823a2e125abc09101de0a8497f48af84020adc13d48ad8cbe22b40eb865d115e2d5c0e08c9d18264d1419685f70ca618244cf8adb023a2d34237815726ca33425abcb571833195426e4b57a69e22bc456936303ae2d5c6638c1926c92d5e32a865316be13645ab53638ca619545af823503ae4dac9b1865f268a075c9ae832ea6d7194c11a865f268a0cbc66c8adb042e0b3c54253698cda341260ac2b3048518fe31f88b18cb61e943dc87b68dcb1e5437248ad915e4d1432a8653115a22c45af88b3182a4da40f281e1031a3274268803b1a4e138c20384231a3e346c07183a9250302d4940807aa6d34da4329865516be134426e8c58a6d3194c45988af268a19742fb86550c1207940f08167133e06342378c9d15b604745a64c15915e341c60a8ca1046a4d9466a5367803601340e3818ea6cb03ec32f9345065a194c45888ad269e04d418786b715b62db43c782d90c4e190437687a50f721c1438882e70636084410b826a915f19544578093020a063c93781a703a24d925abc65316ad4d9632f9345065a058c32a865316be2d5c26c8e3a915f4d1432f88af0656056c19748afa68a05646148117115e34541879364915f194c457536598264d3c3298adb16da) (ReplayFast.packedGroup 6 0x176429d85c70d3a4dd406080630caa0eac33c8ce31ae60e3c1c58479066a0cec1f98cf1039635126b9d2c12585338e03180cf0d3a4dd42e392c1019a194c2ec853b0756338a33cc063019e1a749ba85c72582033432985d90a760eac33c8ce3a586018c32a838b0676137467146d9983238b233cc1d7019e1a749ba85c72582033432985d90a760eac36c80c7099a0754274867904ba35cc6f282f324ed1a1634287408d571aac05a539b87e636ca92cc4e91a3d1c8e92c8722a7331a3439f53958ca64eca9c8c25f075619e6031867899c7033c06080630caa194c70f921507e6383419a834119c54d260e692ef8cda36fa93dd2151c3d358e23c93128db31b642f04d33a5de38542088e248db31b6434e46df8d4202d236ccc690bc91a7634e81cb1a66033c06686530dbe176429d869d03961b642e380c100c6358c6938d510116037c9c89349272a375c9e481ed03e649ea9cac0cf0ca603342ec86550c0e17fc2ed85671c5a48542048e1ea723358c36f86d904a6095c9cd8dd6a69302d435287a10dba033406086530d524b8c9d5527b84f636fa6b1c0cf019a194c36f85d90a761a740e585c70182018c32a927b1ac6341c06f92d5267a09ec01981ed07e61aa40478d1ca67b4b0468781f30d514b5632a86530826105c96a4d63a4f6033c06686530dbe176429d869d0396018c32a808b1ac64cf49cf86a90826105c9ce533d819a030432981ed03e64f1a6b1c08b24f6033c06686530dbe176429d80c100c6195430385ff01be358c2b6856706fa485499e81ed000a07cc13d932908264ada99ec6a9081a4b962098e189b03176c7184d6381be022c93d86df00c6358c97293971b014b9606780cd0ca617640608413082e37649e481ed03e609ec9944dd99bb2153c6e4527b84a6095c6c0c6df0d3a072c2e18d8124f54b5e68885db1a5149ee6aa8d389b031b7c9db8d638bb613a47184d338db233669dd8d328dbf1b7c36c85c7019a0304031865319b236946958e4724f6022c05a86a10f621a246b18dc504f607ec9d28d809ac7171c18b8d2a99b31b7c36c85c70cda367c6938cd9271934be96b8e1e99c74e646fe4cd98b8e349c04580cf019a031c06080630caa194c13d803303da07ec1f98d791c3e093c01e84150d5202d429d85450d4238343d8868927891b7e34e81cb27411aa6942823a8d3b1a7436c8cfd272a337436f85c719a2022c06780cd00c6194c66c8d050bb214ec671823b0dc21d8435480b501c633d2671c25304ae338c2ed8d0099b31a7436c866d19f91b6634e85c703a6334466e86d904a6093c6718cd926e2335618b8ce08dbf0334060865303da07cc13d8ce08db3018c34e81d30b8e334466e81cd19aa037c04580cf019a030432a865325ca1b843b086a9016a0c5c670827b00660fcc678840919e91a7630585ff02664cf49de83071a5e1b646b186df0d3949fe18b8d368d3b04cc34e80ff019e033406080630ca60c5c09d823d047214ec0f685d904f64e8a09dc6e10ec21ae426a813a8d3b171c0ea8deb1bae0ca434e93be9ac74cf49de81330c1617fc1838d2f0db2018c0708d6324fe1b7c9a48e468dbf34bc36f86d8a693022c9c680cf019a030432a865304f609dc019827d07e64a0c20a8e1ea4ff018c69780e11ac61b6404585c7019a0304336865324fe4e2c13e82769ac7033c06686530bb214ec908823c8db3171c06680c127824d2437086d90ec21ec435486910df219b46958d631a2203841624d638b8e018c2ed8d1f1a52038c20683b3016a000403e4d2f8b8e094c12782571a5e4f046888d0b26e24e446874d2f849e094c697824f04a607349e180cd062e358c9e5832909a24efa9e5cdab26e2359a9e4c0cf019a194c2ec853b0476484690882c4a78f09ec69b53c5872e0e7c03e47998f721e642f9469d8116033406080630ca60c5c0bd8dbf04f609dc9c281ed04fa324c11c80d70072026c34e86e0a787094c1278dd71af24dc49c6c3171b7d1b7e03181cd268e1adc3c786df271a094c1278d2f9a720c5c69753c19a4e073468353bda67a34cc0e68d9f262a0334099860b0bfe0c1c2e38d0d0116033c06080630caa194c9de8d8304f609dc019827d07e6365424a93bf059e361c07092c4a77f195459653bd8b8e0c5c68653bb9b3e13a46cc53b99bae4ede2748dcea74f37ac2748de4a74b018c127803d00f14e4e167832ea6f3033c06686530b12176237ec68d0df94cf62e381d7026630640ea4d8f81be329e1299294994314ec2ec4c799b8a4dc46c045c7819e033406086550ca607440e485c719424e4c6cf8d331b1e360c9a0827b04fa00bc019818f07e6064c6ca808f275e4cf40ed92ff0da64de43c78ca70d364cec04d8c78a727072406780cd0ca64dd49c993b7274e4e929dbc08d1a6e13a46db53a5a726018c9db80b51942018c35287a10d6a4e929dbc1c927414e4e9ba8ca1039207440318d511b7e037c04693b7016a1a8435287b10f421b3435a9392a76f074432a8653276a387c90a8e0d081638b29dac0cf019a194c20884151c1a391c9d9c55f0bb14ec62d08e1e9b1f171c9d7931519424cf40bc84db019e03340318653011a02d435086a50f621e8434487271b1e36542d08da50bb214ec9708d930a9e368403d83b31b314ebe01c803b18f24cec65353ad80c600fc1d8807a9b1f))) (q (ReplayFast.packedGroup 6 0x366470c856b0a8a30142d08c79172a4f1e16782769b03022c1ca8d8127ae4f1c04580630d9e02d29ebc5c728020ad403894251b3236dc0f993d69b030e549e583950116018c21084251c323664702833b016a1a943d0872728460e2c1d58d80a84715046c0541f8e4a4ef63d987329afb025415880d2872b3064a0f8395190f1954329840d081234ba1cacc87283e35f470a86530caa48540458063016a4ef41ca83170d461ecc399817d0116508a1cac39f00e20cd41ca53bda8560c5c03886a30f661ccc0be808b0b8e50a49de542b8d421ec434493c2a8530ac4a124d7d8caa194ca0082b50bb248542ed853b1afa05f40458063016a1a8c3d9873327be0ecc1ef8e22a84f018c05a86a10f621a2403e80050d5135f60458063000e35f46d083b325015096329809504ee508616880d29afb004c04580630d52095c1278d7d062e4dc46e14c87880e507c0be808b00c619543298c87016a1a8c3d987331c2a4854367942128460f949db54238cba0f7ca0a9328a843507c031817d190e101c04580b51c2a508ca10839f0d4a1e8436e80cb066a004c1cc853b047d1b3e18b86cea847367c3368da4a8431a843d8873b080e10ba643c40701a2031404586530842109470080b50d421a8c3d887b30d2a1ccc1ef8007062e36c49c28277190e09f404f541f8816507604593e6a837391c2748d58a8331ecc39983dea827018ca09541780c61a943d087270d3a0e22a0ad3850801340668085411b3e11e466e4d019c8a11e4680469d81160cec18b869ca82701ec0038388a8230cd419d8e19281f1954329940d812e0fcaa05c4231c09502603782b301a5501e64593851b6d500630385ff0ca65002a01c2bb280537de04b86550ca6107c1f98341066a171c9ff808b00c636646e78df703e6094c01f83a500fa1a243d88671002a03f407f8cbf19ea05246f2539585764e529ffc6070bfe194c15a85d925f24ffaa02c0630a761aa412982571bb14fa604593e8a7af018c32985d90bb614ec9eb8e30a787018c9e154038bb215442f25401856a17649ffc5db0acd4ff62138e34a7f7102c6db417d983205f29fcc5c725bd31e60458063016a1a943d087270b8e19546d98d8318f249ac6d84c798a8a4f446db46cf8d421ec43448dc5012a1b3c6d293a518f14fd69fa8e0127ef102470253f58822102c70c53f38ca60ae42ec854f0bc94fc603186531b2636c46e48095057209ec12981ed04754fbe32a85c7266d4fb632a9336a7d303fc989417d82fa13449f493eba7d6022c3298655242a4fb47238e0d0832018c05a86a10f621cec2178e2ca7db194c32a92151c1a0ea471653e989a24fa49f5c0e31c594e161589384a7d3134470f84d127d24dd49c653e989a24e342688d9f02fa391c20a808b00c602d49f48dd704a6025405a86a50f421b74329928304fa09e40f68238a7d3025435087b10d2a1344045865305624e1413b8c9304fa4f729f3c06319c54f961d4842ea7c719b471a5335a66a0fca9f0d3751b6e0ea49d4808b27bf018c34253dd8072027a9edc307029e0bfa9ecc2b30bc14e460708411272148461299210a7af095c35453d18812018c19d93d0a7ab018c9e8c3a907154846908928698ff038406b8c7e8cf319e405a539b83e6094c35452a589d2351236cc65d080105f60be86d925494cd601380d28db3125432a8653062e1b640128021004e0324065827b27354a960458653062e36fc04a86cf05724f4c13d8d9f1c3e07b40fd8d79049e00f471680630ca6038c20486a9016a14ec35185d90f66109433a93351c191b6624a808b0ca60c5c95286d9012a1b3c15c827b03da07ec9e893d3812a194c15c827b0066195421083f2a7a3018c3298e011c3236546b7842501c6103412785d90a761aa2952c31727a2105c24a808b0b8e197432a86530d3a025c21083f3066a0d0420280ed254a034c15c8db68d3b018c3298db31c32025436782b901c61a729e8c417092a022c32a865327a2025c21083f300660cd49528db7057209ea952c08b01c60ea495253d180c6194c6a28db31c32037c04a86cf05721a7613d83a91b2a07ec6b780b5049e00f433cc6a50d1a01f22e3c5c70cf2038c34e8d1ea79f4e5470253cd9c8e11e468253cb9c6a4f1e3368e2ca7774edc712539da6ea350a34ec69d26ea19e40718d43862e36da33cc69d0b8e033c06686550ca619e46a18d1b242a4e549ce4d438cf21a749ba80cf019a350c0e693c5272a4eea9e2c3171b614f0e003807a9a8730646a1869d26ea4eea9dec3df26514eee18b93aaa76319b49d853b78cda387a70ace150cda38329d1c4091c694d269ca8e0d081a381293cc6550ca649e26a1c6790d3a033c066939518d338346a184e91c091b6699484951b7d19e636c86790b8e1a749ba92c100c602d463493a327160c5c9a453b3862e4bba998c0cf0176030432e86550ca64cc29d5d2ef1b8931a636c86790d3a171c06780cd018e030432a8653273a0fcc63483411a2d4e8e18b869d26ea36dc69b8c1909d236fa9d0c063026d4e7e2c18232a73b1a749ba85c726d3136c93bd3391a550f962d083e49ae730646df4c698d4a1e8439383350066018c1d2936907151b6633c8419081638d233cc679082e102c36c46798d3a31a42e393752582018c33c8e3119c70ea4342c685085d19e60678653019a) (q (ReplayFast.packedGroup 6 0x19f60688653018a19542e38191005e09ec07c82351ab2107c33e4da58b42338233ec0e3080e05f426d80630cfa321c04680b50d4a1e8435a8da500c6151499ec1351a0919f6071840701a203140318dad1c4a365496e867d19e135660688653018a19542e38191005e09ec1d480e3080e018c9d5808d0d0932666ac92ad19314b9626a8bee8cfb02340f9867c990f37142a28d828ce70ea4071840700c619cc9ba92c10d0919ce0be8d2b0752038c20384db1a1a15143399339083e321a339c17d00c64dc49c28d0b18da093c339525982fa33d66958c878cda349a1eec2b502fa171c32f865d0caa33d49ce8cf50b8e4b6492c92e528020f7497c8c86a5cb05f42e3806f272a50249158d1b01ea0b440c643dd8ca60ad467a85db0bb214ec1ee938b02fa171c031860b0bfe5004038942524564efc18382351a1a34a412b933ca4b30df4a0093f924b14b6632e927aa4b305f403785c7281248ac07a82d1031a360669392591a0d33d69c5817d0b8e1954062840708424b646c08d1f25ca386411a8191011e1a7467a52d982fa109420380c527160ad42e380630caa4b6468d808d046a064405a8ced01f24b1a6c0c17d084e108420380c527160ad42e386551b024c06203938b1c09360696e8d1d1c3e023498043dda7160ad40be85c70cbe197432a8d8107ba4e7668f939781264a7c0c88023020a4dde9bb80d287bb4e2c6c0817d0b8e197c32e8655272e0f749ca8d1b01264a7c0c89409020a4dda1eec6532716360432e8655280248541ee8c05812210021eed38b1b0250040389397056a0f7404685c700c64ffc0698c8701ea02d435087b10e76176c9c585c3085e0ecc6028e44a72f4e2c1ee808d00c6102c671538b82fa171c06f80d701c6352464592ad1a3d36060be8427084a108420380c507ba02342e380630caa02d435287a10d6a4e5c9c58d1f25ca08d40c88d8119e94e5e0be85c700c6195468d8235032233b407c8134a71705f42e380630caa381468e8e1f046a06446788d8181f23602980c235032233c434ec0f91ac50f7615a817d0b8e197c32e86550d3a4c049ba8db71a1e31e4049929f032204141ee940926ef03bc07a81c687bb05f4687823519c2195404985c703220414655803b09b6018c2108427084a4b746df92d907ba0ea423c807b07124c5e9538688a6031a7415a85c70ca64c04a0085d900e20df42a79425265236dc6e1808f08120ecc9ef53018d3a0ad40628421084a4c0496c92dd011e101c0be8063016a1a943d087271c0a347c9729423046a4b8467a52d982fa171c32a86531a364b646d8530182fa171c32a86531a1a4b646c152dd82fa171c32a86531a3a36cc96cd2dd0321381604793e69bef36cc9b88d6e9b5b018c04792c327a11a7606b80e3280d05f60be80e301ae03846e78317280d0e566e584131bad05f66d692d90d3a0e542e386550ca605f470292151c32104c980417d82fa1a7420383e5072a104420b8e191bee38b296cd2d91b5934be32a86531a5d4b6634e817d250e4fec994841327de36fa943c40727a64fcc9fa5279a42a15aa908c06324211a761ca939d0d39369698b8da48d3b1a746d6c17d0bc135ce03180b50d4a1e8436e873384a64a1a34ec3170e660e543298d991b6e025415c827704fa1a72399c39502fa373a1cac3950816103c2048c8727de49e2367c6550ca64b621cac17d072a178234ec08b00c6094c9414395a83a05f41ca937507ca10949e24395862e05f42f2808b00c6507434e80b50d4a1e8436e86cf0e6636c41ca80710a9e0e7c1d78397067e36b2399c65305724fcc2ec853b27e11b3e0458063084a364c12993968d3b05f46e4842527e64dda1f2c65328050e560458063016a1a943d086dd0d421ec43448d8304a601f4002823882fb171c1ca82b302fa101c63c869d279e4ea41f2469d98f2101c20b83e58caa138c716417d82fa1a741ca82b326ea0f949e793e327150f96a0593b31c6a1094702417d8d3a0e54159808b00c605f41f280b527d6022c1ca82b30d3a05f49f183e580c6194c2ec85db0a76504471883ab25d505f604580630d9e02d435187b30e661a74972839526ea05f40458d7327c2107c9fe83e51c314b962138e2c8d9f1a740be80630d9e1a749f146cf8116108470c833b016a5064351469d8d9e0e549c5869d25ca1b3c1ca9375272a4f1234ec6cf0d3a4f5a9f5c6a30f661ccc1ca93750b8e195427393e182fa022c7238dbf27d60f9470f53d7872a4e2e9ba93f927191a7634e92e5872a4dd40bc866d27154b7e266866d283549ee048809708011a761ca82b30d9e194c2ec853b26ea01bc04585c700c6385407a80d3012e1a7405a4e1589d249fa1f2c33b07c9360623c813699ab13a469b46cf872a4dd466a808b00c602d46c086cf0cda0c5c6df84231b6136061ca8d81062e35ce9ba8d729b03335418b93e1072933561ca9375084a4f140458063016a33542138deb08420ea426a941699ab10840458063016a0e54159937500de018c352869d0f4214ec35a824905e64d1c66a469d8d4a1e84393869d27a931e6203840b25be321a602c4e91aa90e561ca85c70caa301420384e70caa194c63c93a91c8e106420a927b1c2931e620386550ca6500490a92e51c5930166c0839527f205f432a86070bfe194c06280d10846109c20f93fd2816) (ReplayFast.packedGroup 6 0x182c30385ff0396074c63f9371270a09dc13d853503860b3c00e8c1702a6021417f8147077e4efc9978495135639146bc851d1bf9305e045817d186a307462c8c2d193230c40338413182d31fe33481d3039619f618b867c862b17fc33480cf2802181c2b580cd0182182c32983151c4a4c1c63f8307062e36cc9e38b3098ff074c9db43158cd2033ca0085ff0c1631fc18386d9270a0c5c18a4c9382fa0c5c61c4c8787960ff263fc669019e500469992e70116197c30585ff0396074c5ae831727564dc40a982ff065a4efc24a8d791c5a35449c28c9301ba305e02192f698271774602c0f3004a00745b4c3c501091cce0be8c61082a30d4033873296bb05f4630866d18b119a633493850db11cce0be8c511862307402180dd0cd74e0c04f46698cd633b43358caf0c1617fc39983070caa36cc6e2831524d64bba248c3fd077e021218acdc5182e195430385ff0ca636c42b58c8716ba2da418a8497092219a42cf859923b919ae30585ff0e660c1c0be82b5180a34746148d0f00d603cc3358425197d19ae66886b10b46167460986550b8e346c693847916a2123e3358313091d30163998317056a182c2ff830702fa197461c8db300d603cc63f8425180a034a63fcce10caa171c6d88dbf08f212545a8473398fe1ccc676c317195d335672392df1c6932be93b86b08e671ccc0be8caf029a30a2399c2b500da05f46578c2901e61ccc65fd2d901a532be18b8c7e99574a9470c4ca79c32039c6a24c9982fa30b40738c5098ff05f461c81551b751cce213867d062e3602367c4951bd519f66db8cd51b7d171e213940087e7109c2748d2687bb102468f439580c602d403192c682fb0f741ca817d0bc210841f2417d87ba194c32a8395242a0f640be83f30d9e346c6c980e1046a329a1f9c3dd072a1ccc3298655012e171c63f819100620fcc33e841f279531fe39983d902fa018c6958d111a1a4c0c20c80e104a631fca0783411a2e0e94a138681001608ea63fc41f24b11cce3298655242a05f42e3806308424f4ca078031068249bc68b8d111a363434960803f074a0384129807d0d121ec435080b50816347a370c415274519ce13e82c089b736946824395872a0f742f0439587ba136c1f284db0b8e195427383dd09b619cc3998093046a171c63f86550322008c65582b90062018c1ca8d871b06364c9d78d9f011a0e7498a854f016a3684350825f25310e561ee84db0ce61ccc04982350b8e31fc32a8191004632ac15c8031072a094c64c8caf073a1b8494a8cf0995f4a5467646e183e60234031853b280a4b8c20986e119fa1d84969439587ba372c6e4808f072a0e72655c6530bb217942b6854f1bb2364c653cca719d9326694a8ce0872b369c1ca81f328091cce0be85c70caa347468684e702fa346c9f98d0f011e34440708d2725aa35ca247c493091e4772339c4db07ba0f9426d8673046a0f7463f860b0bfe0c1c64c82b90e66372c6ca8ca719e131fe2e380df01c24b6c63f47338676104404786550126171c0c880f9046a018c05a86a10d461a943d887b30f421a2433a86b50dba32ac3998cdd262204da399c6550126171c0c8810501f2018c0f9801500761ccc6574cab8caa024c2e38191020a369c65593091b05326632a80930b8e0644011802f046a194c2ec80d304f614ec06a84e71932372c6ca8cf11c3e094c23c8a149933018c04784111b5a36dc6cc939b1b9d19ce0be8d1d07ba05f4688817d0822023c0708063016a1a843d8873b27ca347a26dc5c700c619540628407084a4e2c26d8235032203e43398e0119da023c966467387ba034432980c50caa171c26d8191005e09ec08280cb0ce6091429d8551273a38c46db8e191b9e02349c8467381a2194c06286550b8e0f7426d8191005e09ec08280f9046a4e2c20380632592023405a86a10f621a2433993011b9636549848cba8ce74e2c6cc8cbf2612373a26dc17d271610942038d1d1a3e381468d43dd8ce605f42e386550ca633d41ee8097242a0fcc68d803103210f7667a83dd0ce6171c32a8d5925e6139c1588c9909b619b469744db8caa024c2e3819101f208d40be84db00c6023c20a85a119c204d435b878f0d4e02d406f80d71a6e4ab463e4c998caa024c2e3819101f208d40318dc51c8e4b7404693a90d6e1e3c3538c99016935660be85c71a363564038942899eb19cc2e3865509ce0f74339817d0b8e19543299323012e0fcc018926f19e94c8e1ee837d0ce605f426d85c71a66496497982b1275602349d886550126171c0c880f9046a34149e693131933037c06b8c98a5e7197c32e8655272d35660be93688ce719cc6ac80d1018a05f426d85c70caa194c9fe841f1a3e38640c885a1005e09ec6db4d5987ba4f2c339c67307ba038c20380d1018a171c03186550ca6356411a8191005e03e413d92f307b248549948ced011a4b32979c40702fa136c03192c9011a02d435287a10d6a4b742d0813519e14b76031933ca593101c06880c500c64b7404780b525924c8a6acc0e3080e0344062817d09b6018c32a86531a3634ac90a93391a3a4dc49c28277011e342c636827d016a00f4979809e8ce7034406580c507ba171c32a8673032200bc082867d048a14ec6ac841f273b0ea4071840701a203140318dad25ba32ec046803b250135661ee8d590ce5)))) (q (q (ReplayFast.packedGroup 6 0x197c32e83f3077e0cb416a82ad267601340b885c7810a0f961e483fc877f0f742fb85ff02d60efc9148310877f0f7430380f3056a0f94035823502f222b432e85f70db2013404282cf0bb60ff429a83bf0b8e181c2ff856704d22a0c53e89e9150234042b98e108e4f087c8eb43f3827608d430585ff060e0f7407982b507ca02340bc88ad0cbe01448f6839f07e60cb416a8cc704fa378436ecc71277e14cc1ed8ce7016a4b3435080030f6219ac39d842f19150fce1ee805123da17fc0b583f324660c42299c06500ce33721f9c05123da17dc303935d019e176ca0083bf059e14cc11743e5846a36cc6c18d3719c236dc04780670812039c05a86a50f421ad436e813500ce194c07c800f24de08fc0678ca087bb05e4456809302fa30d46268c2d00ce023c1ee8c61082a168461c934126e24e1413e8c31183a0364021866a87bb023c033817d0ca60ad46288c99081202d435287a10dba0f7411f81ed03e609ec61c43dd856a05f4329853b0bb2176c2128c5d0a82312209dc13b26ea0f9468e8caf062a346c20883f307ba4dd49608d07062a346c0348d1101ca02d435287a10d6a197c19782bb02fa30a4037860b0bfe32ac0fc872704860c040aa8d229957344418a8d1b00d20aec9ba8d0f2582197c68582a704fe27ac968825b0aa234a2393c3151a3601a40be8c2902be054c99f43f387ca347409d9375195e0c5468d833b08220aec0be8c292582176c68f8d29074e0fcc68381651a290fce034865301ce02d435287a10e4e0e2c29d83f30bb10f9618b83e498db072c06943e582760f940be9375187205946d543e582764dd41f28cd4983307e411946ed827e04521f2c6ed0bc204ec376865f065e32ac9ba806f0cba0f9405f842718da013460c85e499574dd46494c19990e0212376cc190dd931c66558d4901ba31c2655c0e701b2322a60bc41127ed2d760be8c9918a2312462e840900d20cec1d392ea8ddb1bb46558e1e8ddb04ec3769375182e4e32376c13b26ea4b0418a8c690bb64dd43768b5d016a1a843d8873b1a8633647228e0d074e10ba66cd3751c2931a6159840708224d225aed3751a864dd4073927e8ddb01a46344315884a4e5209dc31502760f763768d14862b04ec68e83151a22341c2f08d0d07ba023c07280670ca64b1413e8b5d1a1e304e04a91da96bb09a435846cf8572176233ec06b00a20212334c5a11c8d08f6126928282770c542f0817d0cd204ec3678ced189904ee32f83150ca608f404a82b904ee09ec0fd82af0cd203b40f68025019e176429d867d1a0a07340e5817d186a316498f8c2500ce08ec07f813a8d9f197c18a8653047a025415c827704f607ec157866901da0094045928701a6109c21292e7182633640b286cf16b9336615c8653012a09ec0fd827704fa05f461a92bf263e4a0a334c23d0572194c04a827b03f609dc13e8315011619a46ca8dcb1ade3514033824d01ca4a1c9414669862a194c11e8095057209ec0fd81ed004a007433480bb019e176433e8cfd02fa30d4986931f00ce4f2233ec025003a05f467e8c3c8cd3197c3298095057209dc13d81fb055e07b4012827d011605f49438669084e034c0758d17187919a6045867d1a2e03ac069842525ce336404586690d4a1e8436e865f065e182c2ff8d27060e4efc24a8d79049a08e2693c08b0cd21a843d886f91a4e12540a98b5c9a4f35446bc80e5049a0b1268bc17d186a4c3498f8067250519f69dc8d38847b3354329867d019e03342ec83151a2e1b6418b81cd039614ec05d80c702fa30e46d38d831b7e3384693806701fe370c09d82550479345e329867d019e03342ec80bb018e306468b4d27809a33d268bc65f062a0cbc6498c6d1a0b013467ec5e519eb162c042467d8cfa3352676c1651bc1335618b8db2982705f461e8c131bad334635380b4997f054c1834c6d8cbe19740e183170caa31f469b8dbf032e12544d4467d862a324c33e93ed18d931fe204930e98db0c5c6df8c13892a05945aec65f0c1617fc17f832b277d19f632a93370cf919a62488dcf1a9238b407292a88923102405a80e901ce34e218ac6530cd2030406683151a3a34340478067092232bc6959371270a09dc20a8d0b18da09f4021866b01b219b49e044919a1a019c68e808f019e033406082bd0ca6176496b8d1f0a7610242489371270a09ec6858c6d03da09445ae44919a3a347c20480cd019e194c2ec853b2802023c686817d1852304c06e849118d9304e68781f300ce301605a86a50f421b7411f4b5d81ba1aa2270c20b0069124602680bb018e19742484315862a19a406680c102fa182c2ff865309c231346ca8b5d060e0c5c6d9827b180a31fc711473381b24bda270c669019a194c0608c1304f609dc13e938526e2138418a808b0e65304e33484e1062a324c05d80c70db201345b485dc8e67304c3994b5d8cd2074c0e584e1062a0334060865316ba19f4609827a982f19b466a44e18cd2033c06680c10c1617fc32985db0bb214ec2708d951c46019c60b830719e203fc63f81f3255e08fa63fc6531b6637dc13b8251059e283a60bce190396074c6a284e91c3d138660c860b0bfe305c18383150cd2033c063817d0cba075436c8c7f277e13841fe83bf256531fe0ef82cf2661305e3348653019a176c18a80bb018e030432f865d0bee) (q (ReplayFast.packedGroup 6 0x1c6c3c947418e361d023b0c7610f0d1e3e3b087908da71e3c36946838f661a0a33ac7b30ce91c7e3d9871e8dab1ecc36a465b8f82196a3dbc7bf0cb51e7e3db865a8f3b1ef432d47978f76196a2f9c79f0be51e2e3ce85f28f131e5c2f945c18f1617023c3c7890b811a0e3c385c0802b1a0c00a467f8cfe005233dc67b002919de33b80148ceb19d400a46718ce200521f2c0df00c60f92610c06301c2094c01d819507c9307607f813580ca04d260ac06f1829305e30e9342982302549124b5d812a485a29ac6210a69090e03782428b67194c2d9424b80de092a123c06f048d09160378244849301bc124427b812a09ea139c09504e509d604a827484ef025413b4ab3812a476213cc09504f1192630f864888df188c23744ad8caa12b22dbc6530b6d12be32a84ae8963195425844ab8caa12aa1cbc071072d05160368144815f024405745398c4214e229bc6210a6d11d6311847488e3188c238446d8c4611b2239c62308e516d632985b48b73194c2dc45b18ca616c2042c06b0109192e30f864a8c9f187c327464d8c3e19320c5c093031506260498188831f024c0c7439980e20e621cdc07107351ce61ec80b4879702541e546f582fa4c62375c633246d1ba61a391fa8dc301448f646dd80de472a36cc17d18c11ade0be8c588d6b05f462a46a782fa3142352c17d18991a8e0be8c488d4305f4622469782fa30f2334c17d187117de0be8c348b8f05f4618453382fa3092273c17d1841136e0be8c1c892305f4614448f82fa31721f2d36b00f10f7613e822c87b7144401a43bf85221c241cec7950de90c560709308837f0c7415341bd837e19940de42bf81ca0afa11ac067268d069e038839c83230734272415989aa2aca09dc71b0e7102d609d83bf016a0d4409d86dd00d602d411a865d02b202ec04286d926760f940b8415982761b7403580b5046a024c32f865d0caa4a7c0c88105038e05c407585c6816b056409d817d016a0594626808f03924a7c0d38193255a08d40be8c3d184a4c8460e8c2100ca010418a809b0d2e1ecc3518c7f18a10c560be827d05024d0461c40b582fa0f6c0ac831526ea197c197813b016a057c0b583dd091e074426d8d4d1ba6039424844db88264ed2248c065011e024c32a8491031e064c950449180ca03e42488134891f04ec0ac865f065e4dd405a80930cba4a7c0e380eb09b6123c6a644918d6e1e3c353849089b701bc20380d305761b82247c13b253e064c1ee8065011e123c07292a0891f05646e943dd87ba04ea05ac08f046a05f461e930d184a30b4032848f184203ec05a81d118b2104c96640b582fa08d46128065011e195494f819303b61b4c3c786a7016a101c20984e718b1123e0be8c39187a304432f86552676041460e82ab24de0a049a58a8f03a216742d1848f18b10c560be831507b731340b58e1c862b04ec0ac82350c1617fc183865f065e4efc0bc88ad07b60c540af816b046a14cc1ee8491258e03ec6614491811e124405a931d1b9d0f7611a8cf8862b4efc0bc88ad07b6023c11a8533012605f432a8c3d261a309461680b50d421a943d887a10d9a1ad40c68c21020a4db40c7418d81f604d20acc159056601bc09d8235012605f432a860b0bfe06340e492ad01ea4a7c0c892f3034e00bc00d8407182a091418083290dd20b542ab827d19ea31246268c51183a3084034808f01ba0104335418d82b201bc09d82350c1617fc0c68301182a00bc93781d1274e34f20c6c13b02b201bc0c68c15005e49bc0e88179115a0f7400e80bb02d638749ba84db011e08d40378085073e31a467c8065062a354471683f381ce1a1218ac3151a990f760ac9375027605f46268c3907ba1684630418d82b204ec11a83f302be06346788cbb00ca03ec09a86b70f1e1a9c11a8cf100ca4dd46d9808d194e386405a840d18f2074470f418d82b20fcc079813b0dba01bc042865d031a17da26dc5dd0ada136c18a8d370b42355226dc6691b7d0c562748e28831b0fcc09d815902d60c240af8655046a0c5426e8c17011e0acc0c684db0dd6033c67c80ad00ca0c5460b808f265a1adc3c786a70e5202d45ae80e71a992d7603286530bb214ec18a8c17279e4b8471646eb815a4a7a26dc2350cbe19740e38c7119f20194967932c87e7056409d817d189a0f74630817d26ea30e420a8235184a01940478c99016a1a8c3d9867502fa08d46128065011e024c32a866d18b2074497c819126ba312407c810518620cec61081f1008e00521eec08f056601bc04986550ca60c542ed8b5d0a76176412280cf005e06421e5c6530dd5056609d8159077f072495686d886a305f46204159827608d430585ff060e0f7436e80f300d605e445680930cbe197432a8653010a0e7c1a89341270a0ac413d827d005e063c0e3815902be0fcc6f04351827608d430585ff060e0f741df84db190e181c305820b0bba01ac07986dd010a08d404986070c122da41e683cb02e20d4408280348dbb013c36e4c8787ba03cc32e80510bba47ac1fe46dd8126197c32e865526cd136e1ee815f09b603cc035804d010a19742fbcc870bb9136e32f865d038e4a7c0e88179115a08d4049865f0cba195463881c7031e03e49dd8533011e136c37092cc877f1974a0a83be87e7023c36e43bf856a04ec11a860b0bfe0c1c1ee80f300d6) (ReplayFast.packedGroup 6 0x242c47a891d086a486431783a108f948162229266a3cf11142364e1d9c3a131432a8e109c3b4a644a4808b011e0224046832110a2221c16c831b0e2a0e743c18e1d0522083411089350b1a4b5c29a894309ea16a270ed299129216f42df8943126a0fbc96b8cd9240a2d7615c8b5c9c234a6463089489bfb0d1c1cb4dcf8d960692416c6550ccd1c4e41681171b9e1c4c91288869bf71dac3c048d3863a234a647c61f23cd20b664788f52592242c25d882d1c2237f494c89490c3e022496a88f52592242c25d882d1c2237f470e4c8f91ea4b244858dfd097620b47088dfb06aa24d496e92991292187c0448c8f015a4b6c3fa52dda532252430f83ad0b1a38fc33352db9b7e3fe26fdc8f52592242c25d882d1c2237f494c89490c3e37ec33352d98c0e199a416d2c9121620b442852d587ee323e64786669c3b4a644a4861f011e3874333482d8976186c94c89490112023496a879d073a0a44106882d126a163432486010a6920b604680890c3612ec3ce839d10594b5e2c68de0a5ab4a644a485bf126a1634454c6490c6a22a2708c08b0112373c1908e10a5a31d2c3db4dfd8116023c9688db11bf94b466fe875b0e8e12cc94c8949086a115c1a98355126a163490d86010c914b2626392c11252023c0448475123a136426e91b507ee3e5a963c4d1258b12d427752c18982111423752bf8b7636ca959c6170e614abe2228472a55b194c33352a98b1e486a952c0ad08094a860458089253f36fc0d252999c621e949a28dcea4d7130c313850507de12ac93585b0a50f111493fc37308e549de26a84eea4d7170c266866ea4bf1e743c185a8a4b31e94718523789ea48ce1b98536a45312f43fa5225a45a4d3290bce4708b148162df85bd126a250c8fdc5050b6147de26183ef095547b62848034a3d7189c91f87a3239e476e33791d98b8617728e5c4d10939391e3a587ad247d391621a875b1c6b1d1c22c4e318c4e48fa716c3530a4138a609784729c4b142428380349c47497c22b4e1f888a12aa6e7c08b011a373a70cc2c9284136c625b8db09c2b04ac2374e118e2e221c3fa86c91c1b04740d24e058dee0a42700c7830f3937f626189289bef058c0e04de18a0a14d26ecc7b505b21c3c18d4dd78f6e18744434dd3859e17826e7c8871b970b6418d4dc9890648ca6e2c1fb04e936ce047808d1b6520b6148821b105922c6458923e9b8722bc6dbcdb70eb536fe08e88869b77075c1964db7a6aa48fa6d9c4f90b5136c621a849e9b5b4bb4005823a9b57024407680d29b4f006c1164da5898612c26d0c33f0776482a6cfc77b0f15366602d82329b2b0cec1d58d9387164c5c03e4d8780ca11e43d48d83a41204da6c0c04100ca03646b9818d1af34af434a4d73833e026a6b7c6210465356601f80e104be0ec403e4d558a1616c26a8c03f074a0e2c6a6d31700f535260e7810b0311351629e85ca9a8703cc69ec05323d534e606e8045013d34de0c4929d022612aa699c68900f934be01e807c87b7144c1ed4d27891a137a1a5c34b0692184a691c3ab0a8201fc948823a9a3f08d494b82389a2f4a5c09a4d1583de4e94688d2910471342e1de83969a0f0c943334cf580720ebc67a4d058a0a486a680c4b50f2d33f615a82d499f3103c3424c6d80da31b267ac7bb00f533c6151866699db0cdc1c44ce78b9e034a670c10302893376211839a99b314142db4cd58d5e1a62661c6ad024132ee19f8423241532be34c809c995700e403c4ca7898e11ba650c0330465322e1de920a990f153c0d34c7fa52e08fa63cd2070cf531c6152866698d30cfc9054c618c3e199a62ec479026d316619f81a698ab00941164c518dfe0b12626c53b034d31262638666988b1a3403e4c41884a30f619f839698730cdc1c54c35884a034a618c33f077a0dea616c05701da0a940dbc1b7015d30a61b591e324353096298837a96d30484228848a868b0cfc1bd4343868a0d0c30947c580f21f069498c1c8f7f103c21746fb84fe07c437d826a8f7b1edc3b484ec8f771a2c982809c860b06dc33342fd85fa1814182466b811219aa354c0670d511ee603892048f6710446d6468180d21a023d8c069264d1ea620992e08f4302249af479f8c3e47da3cdc06b19e91e560388b688f27102c9ea479181124f723c4c05b045901f6031807c80f3018c03c407f80c601fa03dc06300f5020603180808a4b186429245278c32149a11cc0670471027e044809e84d70234135417f811605fa1c6c06907190e2e034838a8137022404d43e1811e0f821c4c06907110e460348390871f01a41c7423f80ce08fa11dc067047504de03281368273019409c43df811e0f7a1f1c08f07c50276044809c85d7187417542e98c3a0ba2176c61d05d9116e30d845a88bf186c22f445d8c36117222cc61b08b10b9e30e82e688af186c22b45298c3214a2290c6190a41148e30c85228ee71ea43cd47538f521d4a3b5c7a90ee51cc63dc879e8de31ee437846c38f721b0a33bc7a10ced1b5e3d086d68d5f1e8435746df8f621b7a338c7b10ce11c763d887308e331c7438c470d8e3a1c3237bc71d0ded1b2e38e86ca8ed31dac3b4475d8ed61d723aac76b0ea91d2e3b5874a8d931dac36447838f2a1e0a3bdc7950ef51cbe3ca872e8eeb1e543ba477d8f8a1e2238dc7c50ef9170638d85c08f0f))) (q (ReplayFast.packedGroup 6 0x4fdc44c5405849a093c76c5403a6da0b9aa00c6fd05814ffe18f88d2913322648dc53fd80d63c3a9fdc30d11394fde06593e5818e139294bc23f252e04da469c6552479226644c80c701961394323917e9133122424393f70c8a0c349f2807100de226444e88a7097618bc2b484ed0b86234c3b153f7890e12249fb886127ca229a3f5c7eb023a21a29fcc07122dd4fde31a864a9dbb093476e53f5864202b415748f5864223d29f9c29305a94fc69a3934ca7df42ec12b8eb2a18f094c12790c6a7cb225444e93e511314fb61278f0aa7d7140c2b353e7802e009411953e589764f8e219925509da1d3c3b153e18b1a08ca81dc66320754f7e34787290752504a340c68104754f76306861104154f5e0f7823a988b311439f53d5a4020e5a9e7c425072d4f362ab92f6a79702fc05e85d8894b129493653c9840a090a39bc3e10b961e3c39b53c781fe04da9e2c34f0c254f060878144a77f03ac04247878f0e172a9b4d3690b954eee3ce87830b494ee638d8702a76f4edc413821710fd4ede110821b10094ed603782450056034a9d9c7a50ee21482241c48324cd4ec62f782eaa75f0d549d6c4f90a414d2e2f485eb26952d762828cd916ba16c29d5c3ef0805229628188a4a75312d4268849886e30c8405682aa86c30d841b88034a6cb18749b253a7a65a1f9a9d1c797245a0b9a9cbc091012607940de53418c2e12f4458533fa2663dec14091469a4b025c04a9396922f025c04888b3898e1002452c5872435228610d8528913f130c257489b89a2245a430c6330c9520f601582428fcf4d0404b8093107a229469288a12686226c30d84bb0f6e1d2c44f88b310a2133425784c50fce047443048b3914a12ec30d87b70e9602440498433251e075c22c8117037a1f9c0ca88b29a4b02440498d250fce0c7c99f93a2a51f4a3c27753a39a4a1f9c18f84b5107a229404880931136186c44f84cb038a045c96888509a4b05ec25a848d107a229406280c10126137c44f88af099e1d7469287b68be717cc9cec74b08ad4e6e3a585f2a4c7132493153998996100299fc4c9267d4e5e30085b6a4b31cc492c53958b9a177a9c8c36b24354e363988fb58f4a23627d4cfb51f52065c793538b8f4a496c9a65341a6824cb441e53858e1a1ebc91f53718122006404a802b04660ab29b6c7750e114cb618e932ca6d7024404984c9025607129b4c78f26a54d9e9168c16926f24dc414856f105d24de2bb857d126d373e6e7865aa6830c3c45b93410fce185c40688a510c212f410b93658e0e305a9afc6210ccd4d763d28fb3a4b6305a441c883042e088441448839012086c4414f5589f2148a7a1c0951e863d540cb81991f653d567a18091012a3c8c0ca8f54a6b710d422c5343812e024c2609342a683132c9a0534b88b24d2617493478e1a1d329a1c44509614d0618f809101264cfe0f281c2a67b0064015822ca67703040148144a073024404990391f4a067c7a0503b9ade0ab27d3c79d0eea14827a1c091012a024c7a1903b033e3e9a99cc7830b4d36562088d94a6630ab4997c019005608ca700ce010b4d4cb6048809526c94ca619d8e1c91670244049903d1e8a067c7d448a5812e02542de85bf114a22ca993c2d923f94c8e268849aa64300e403d934f0f21229666c88a4a63f07941964f4b833e06547a54e359c6a1e5a98ed2d108ad4c6633283329ebb06647ae5315856e080412253118762097428e8a36a61f4eb4986d29302694c2615992f6a60f179c2f6847ca607081c1048612a6031d643b284eea5f302349a952f783f20912979c06703de19c2685c33f1a154bbe07a832905a94bae04784130dbd4b9e12f910ca5c7038407190c8a5c303d496fc1cd01a54b76212839aa5b70ac414992d783f609ca96ad1d50c794b3e27c85269a9b35341c452c9a6b6126a00ac13b00294a860768f2e8df7168437d529fa73210ba94cc281062a4d3c04d528f8ed21eda914c0fb01fe3c6a912c11124d9387633a868a9c23017c29882329bfb017c01a4dd78c6e184a6dfc2cd063a02941554949883214f41c5494381a202fc122801d010924d60e7810b028924a620e8dfc923b4b3c09c490b897613b43b287670e8a4d5422f8459074617a431e48f5899602b40e348d3a39e19ba2a1c54308f922a63ba888789ee148a428c43308b11fd627b928e8edb18d42c6864a8e2704140c446c58d8a1db44a187128edb1b240458089110e1fd44a181a5022e1d74047876d2396242c96089288e271b2404488870fea022c0d292991292121c6df890a8d8b214448586c50e26234c94c88a91291234e94c859312911db64a1888725421fd2362c943110e1fd40458089253e250c36286cb0e8e1d4c3b6891d09aa10cc90c88f509d9214694c8949090e375c26388d310a224d26ebcdd7128748a4443d2251c3a24a4045808f096a472c3ad8747110e242c21a8943126a4a644a487130b221924300921b06a6115a4a1c4cb110e242c30d808f0116387449484b523961d5c4a14887811e022c70e8929096a472c3ab92250992221c30e88d3126a250e42887b491a71c4c94c894906de1644236860d243521462df85bb10a2250c46986531c21489670e9225125123d694c89490c5e11f41d0848911e9489694c89490116023c25a84d123961d6c3ac87470ea61d9427684870912) (q (ReplayFast.packedGroup 6 0x1bc7e480e1049e01b494a8fa08d6f0e7c1d28fe700de3f243f587d71f82093c35b485780ea3f7c42b815d00ea45f242bc06d00d605d41cf87eb091611ac0388075106f45ac402c3a522c11f5e013801718491ade419890b103901d61cf87eb00e201ac11e80751dc2506c8b686b71fba11ac24546b780ea01c411e806b1dc2506c1d9806d204210b407d930d00d601c4770917100de440c9d290d10d3f14c49f34075847a01c403687d700ea3e7c35b902e80eb0e7c3f5842d047a3ac43eb8837091605a41d9842b0196031c0388805283a3fcc7fa8fb708c2119c26f848d10ae01d4008800301fe3eac2538fed07be1cd409d868d0d3e21fc04e8f2a80eb01c40378fc700c2005c01288631e564c349d2887f1f7e01d4298823111ea1f7243fc06f00e23f1c00b802500f24e941298fbf1faa14c4150823090c7022401c92f490af01c40c988571e56065c7d584a70801215e063802307ee06246d24805873e1fac216823d1d621f5c41b848b08a205a41d780c700e2008c01d80fb0d6e42a48ca846108ce1fc47c388050326065483783f70956062a402c03b02421abc36881da8fe3067c44c46b79d620e7c3f5842d047a1f5c41b848b0c4605a41d783b30d6e032c06384df0982199c22284c108e60dcc42b87f107ee20123f8c0710802129c1f787f10fef1fdc81f81991eb11fde0cf81951e8d1fc63fd87f10fee236427c85bb2765215e40284a707ee06f241bc3af07660e7c06580c700e201bc0368027002e4f848d69193205a445c7f884df01f64b041bd853121c24c349d247d782b63ac41d783b3047a10ac21687eb00e201b40308163205a429c2758857106e1f5c48e48578196031c0b193e109be08f403884c31c121adc333483780e201bc0b191171c0e01b48169193022e20dc3a887a511b2222c43182e90e161c343a5865b243224341b9893b0b7e237418e885690c717c42f5847c906f045c92d87450e62486441b82ed05d24e9416e930c906f21b41b9887f0b7e218c18e8836a4ff4ecc46c522f87f633c28f8c4c724fd43ee313866ea1bb0fbc2d84edb85460b52758c23d00d601c4a0548498fd6122a11ec23d10913946a0f83de847b0e841d487eb0196031c035823d1dea3b7c77b8e5109be1114260816308e5394603583a107523bd41cf848a8fbf0cec1ef423d873e1fac11e848b0fbd213e063802324d9201626180c70046369420088018366062211ec6b7047a1f7e9fb93e08d6f032c063806b0caa138c35b423d88ce11ac42783a10752188c2b6842b085a1fac33387df047a0c847288833100a20041b982d911b24edc74bc7a51cb7496c1734e518196032406380b9002e009416a822d09ca01bc0358ec71d6e093476d423d8fd615b423584670fbe188c333823d0ff623641b987a50fe2496c3ee87e31283087c60b423d818e02e40f584610fd601bc035806100460c8c13e81891ca22504151829d07ee0a946d28e5b1d2a3a5c7498e99011a08f272dc0cb018e01ac0ca84df1d21394646e88631b274e2c46c47df8c46199c06380b900d6008c00b8327063a0c7c05781890fbe33564a08e5d1c92065c72d4941928239340cc8e7c9283067c0ca8e4a8fbf1fec3f187df11b20dcc3d287f10ee208842df8528909f0e841d48623085610b406380b900d60184011801706a23b7c23584671cbe213c4a08667063a0c7c05781891ca23a14020819925e92506216806b00da39cc72f80fb06a2188c228816d23e2064c1828e510082226604e8cd50241213e0358089011e39441fb8ee28fd7226487d884f0c8e1fac243839f00e201ac0138017128250a47704941873e01ac013801707520e84a124933a8363b8248cc013000a364a483c07100d63a9c1d38e9e91530b542f248a1842e16f49d1484f91321fac424d3f728291fae3f590fb091222e23f5c30f21f6121c87d88990fd6192c31993f7282a21249fc806f2832442a424c48911e51fae2c685890fd5211e2df88a08fd743ec3f581170912211c4778933123248bc48348478fd643ec0ae8117091215b442388e311ca23cc25d924d0866116440b88430e9216fc10d88a8908f1fac87d815d022e22642448027002e0dec2b6807100d60094424890912020e1c926881d0462211c10d90dd075e3ac2424c4bb06aa117c3a487430eea1d3c926884f09ee14842df8849123710cc92a484f9236213c2df8940a49b0c741678332928310cc92a83551132032c063806b0a424ebc98389410752488426f8ef68fd743ec24487eb1132009c00b924d280e5072917c4bb086649549178850a49b1fac036806b11c605b425d88e503ae49323f5d0fb284601ac036816d03ca122444c807127ee45bc1d487eb11c550a61d483af0b1a0dec8ae5423a1f61224036806b2846238c0b681e50fd5508e0358027002e508ca12d4071dbd508e44c807100d60e84770541d80e25074a10c3a9075e3f92a0ec07100d6398673183a11cc1506e1d483af22b950662a0918aa82f18d4185864aa82b01c4035941323620ecc780541387520e9c78a53e180e201ac78783a9235543ee9fb889900e201bc0358017004a3c3c89091ab075243ec127825721d24f848e050fb80e201ac87d54118976115a87dd0fb102d502e9fb8f00a80f16341bd4d51866e354287dc59307a942ee037806b1d8642ec12c90fa9133) (ReplayFast.packedGroup 6 0x7dc03887cd1ffa031c01187dd032640ac82bc1890fed40ae0fb8ffd0f9a01c43ee819300de421418a86910dfe094c07080b9002e346633980ae8fbb01c4036900901f601bc84283150d161b54356803b02421144852806f00e24214129839f0192009c00b8025075e0ecc80090ab0fae0dec83e851503de089c13e827f04e642323e6cd190f9a3ff40fb839f00e201bc0369429222a40ac8a6831504a646943e784d28f9b07dc7fe8d190fba1f347c1807100d61a8c0368ceb23c13e0e07d92fe8f9b34647fe81f7022e0e7c038806d00d61f340b78f83285241ac03680712056134c038806f222a037c9d290df25b60c5c89b4f838046031c0c444d381f6037c01d80610d121a2c95e86df0d5a4e84090845109a6212268cc1f7018e01c40118193032a34640c4906a9a3307dc063819300463ff41d78d190316067c3ee807100d61a8c7c18c8524793fde26184009f071f747fe8f83018e008c0c584c300e201ac35183f7280e199a7c1c0c70046062c261807100d61a8c1cf83fd2716199a68cc19501be01c403586a300de018468c87f7209a416c83383fb07ee41a41c2808f0812415c95a83148fbb3ff40fb811725323e0c04c819f037a50a40378071222a1f74a19825318aa0a7c8a64f8380e23e0c94c86650cc63ff4038806b0d4607dc7fb94292867037c01d807100de01b488a902b20d6437c12787c4a53301c440092991f0750a47c1529983ee3ff40638023285206240378071222a032405c802506420c7c139913725320b548a65299833e037c01d92989003031c0118800a8634b2c0c64edb819202e476d542f80e2005c0128d6f1ad5315600b8c54a857032405c8d0705a93ff603580711dc23ff474f8efd285313a403a515d833e4572a11c0b9002e0a6c057541d811a07cc33a53e78082457606c809c9ffb01c403581691dfd3fde00b802518e208b23f8c04101b21fc27f2d21b1cbb1834239456986e615a2273c4d50fd507de27381f700e201ac72e8ffd1dc139760fb84e71cb93f5e038806b1d3b3a7475183a11d3d3f26038806b1f923bbc77e83ad1e053f266128ef907423c2a72ed4291cb93f061d08ec29ca7395c1d08e529dab3b541d08ed69ceb01b40358e75074239e2612c3a718493976035941d1cc9207e265847289cf39741d784e7103e01c48b581631fdd3e86143809e9cbb01c40fb84e722ba207c0b18fe48ad3140c90d44e7875207dc0388837103e07dc1d283a902c63f9a0fbd3e7103e058c72e942b0ad201b40fb84791f4107de72e806b09ce15a4a15841727ce0e7c9c5881f00de01b4a1783ab1ff63e847e481f71e5e0fec1fb8ff7070a3f5c047806128450e1606480b91a0e33c416a41f780d6139c1cf938b0072035c1c28fd703ee341c06480b900c20b5413e866a83ef031c03080230996130c0b4818b1f7207dc7d6438581ae00e40378fc900c2005c0128253070a19ac7e0827d0a6208c2a17c06b1cc950b60b481c69cbb207c9f3942b00d60ea42b484e902d23972a15d3e7103e15a4038942b1fde13a40b48fb6a8574f9ca14c163103d507e34388d883ef037c0fb53f98e1a0bb29f3c81f00e201ac9f3846b1cbe3f741d48fdea7cf01ac40f8569073e01bc03693f927ce3f7c7729023220e0eac23c91810fae05748699097007a093c06f80790d124af409c53e78ad24fe4035881f07524f9a9fcc81f0ad201c47ee916b02ba13a484a53e79cbe05742748e9a9d6318ac91f481f8ad201c49d1941f02b6207ca1491a4903f056c9f3806f00da00949fc83a50752466488d90331d6211e4872824f103d50a627490a6a84b18f492e82e8a847038412986df26261a240018078a83f01c4a0f8ff107523fe2a0fc06b1ccd4e8e03893a322da50661d4917ca7cf4f949f35415a3260ec48d6540b874a0eac8d054079c060ebc6f953f980d63a942748f06a7cf01c403592131e214f961d483ab23754f869b68528a76f4e2c6fc4d15849e34529d1c06b1dcd0e160f782870cd6027c1c28699264a08ea9c5c027002e188c310837aa70b032c0358027281e1a9639c86a4a14312dc9ad506fa70a4d3281fd09707524252800d09f075242827fecedf07423b927f6c24f21a53f561d491989f8f3bfc7dfd193075e46927a3c07100de445a76ed1a5076646b2431c7a50e8a117a0fbc19710c507d60fb81f50ef93b263be87a28e671a1c31e456980d615a439993f71cd1381e39492e9240e4bb40048136984b0e8c779490b89f216ec29147338ad21cca44cc5030a69215e76e8ec88e6701d40358f0700d601d40b18ee48d6f022c39945698ad21adc0b188568d6f1adc2b6856900ea009444c8e07121623643d287ad24b61da427884ed096612d4612820d1d620bb443b91e710d930960378c251e8d1f8e09587e29f3f13dc2904f4781be01bc0369033252a446a703c899074a1adc2b480750fd601bc01291991c0e3ac62988d989c0f20cc612d0e5049e446a49dc5452235226603a88988d6f15a442b80750d6e058c44cc07123491ade42b856902c60eac06593e5238115a635b856907564fdc800487fa4b60bb22b4c0cb018e01c42728ff28acb15a430085648d6f01d40388fef00ea0e947f386b706e621fc9f38fc090ff01bc7e4806d1f4215b43f5824f10fe3f5c3e7883311b2176c3d68ffd0ed2106495d84f090ff))))) (q (q (q (ReplayFast.packedGroup 6 0x122a1eecc1d1cf90c560729312853308b429b417d81361f3403583dd02fa02240458e5310023a341d08e8682fb0f743e6809b02fa01ac18a8ed5064e08f40b48fd701ca07dc07d8061064a134c7798299066e0124a0e429980d601847798ecd066e012433a81ef1d660a6462a43dd8f9a026c0be806b062a3b54193823d02d23f5c07281f701f601842698ef3066e012433d83dd064a076ca0e86750326067c76681ef1ca6508c759467b865e1f52192c6b3064a4df2269c09b064e08f40b494291fad0f7636886cd25961b7c192c383026d0c5604d8327047a05a43e681f71fae0c549c2806b0cc619941928edb285632bc729431580d6026c11e832702d23f5c1ee87cd00d6026c11e83271f92176c33d817d0c8e30940b48fd7270a0af41d08c4f0cce134c2c186ad062a209c1aa84c710391ab60358089011e395c1fc8f04862b07dc3e684190136018418a943125da076426587fa8cf73c341d08efa89a71f3404d81f7047a0c9c0be8fc90c8e05a47eb806b184a0af403085450fb220ac4a3831507bb50a4779431581f60cdc02488d90f561b9413281ef031b19ec903813482fb01bc0358fc11d81026e3e683ab07520e940fb803b02fa0c9c11e8169073e01bc3e988331092037c04d818d223e444418a8079070a1a7c85d431587520e94037911101f6032c0638689257a1c7462e93a1223a0dfc1c183f709be446424683de831b037c1cf83a507521f4c0be8061062a063426983dd070a4522269c17d274a0e1486443dd80c20c541cf83a507521f4c01d817d01f61a2495e93a106fe0fdc1c291512192023c979418d80c20c541cf83a507521f4c1d5817d031a4554150942a862b037c07d831504a61a2434692bd25564e841c383831b59063606f839f074a0ea43e9817d01f6018434f838522920c5412986890d1a1f3c97692bd07064e8204dc3a507520eac269809b1efa1a7c7ca409b833e037c01d8061002e00940c686b3260a0f7404d44d381be0eac1d4803b01f601bc03086ad09a6447c41b90e68d5b037c1d480cb018e01bc7b58f63274a1a2495e8c5d09ca3e4a269c64701be0e7c1d283a90fa600ec0be80fb033e134c66180790d161ab45b44cc3998642ea269c0df073e0e941d487d3007605f407d8061106e134c18a90c9198750ac657c27d1b01134e0cf808909a520de044883690930e7c1d283a90fa60eac01d80fb00e201bc0309001210e42c44248f5b0112035c34f907f106f07bc41b93a506fe3872424c8490d3e41fa424c06f210e00ec0be806103de0fdc1c290ad2126023c19d8e1d062920de06b93a50d124af409b483383ee1f3411e832707560ea41d2803b02d203ec1cf807100de01844199001210e42c423383fb0fae3d6c83f83f50112035c9d281ef265242b2419c7cd07560ea419381f701f60e7c419846707f620dc62e8848906f037c01d806f0d66481c982868f22ba01e47b58f95049e1f5c7b148338f9a0eac1d483a5064e08f41cf919d0c8e131c24547d3a71637d2279c44f0c2513c60cf81951e990c9e3e6823d09e20c9c23c93fb12450c9e3e684f1073e1f4c1d293b703ee0ea40be823d022e01b403587eb02de0c9c2798caf0ccd13ce037911b0652454c1298832864f0c9c46e44f183ee1f4c3e683ab075200ec07d811700da01ac46c816f0f5a075c3b484f109e6317425d84bd19861aca3e9c1f7022e01b4035816f047a1f340fb80fb00d63c1c205806b018e02e43e981eb106e314c35a8061259a03740748e591db232bc1c248378112022c72c81a91d1d1f4e035806106523b6407492cd06121f4a3eec6b50ccd08f603587dd00da39cc3e6823d08f201b403782fd113908f63ee806b0f9a08f477247dd8fba03843e683a922861f7406f80d70f9a0ea40358351017201c400b88371bc63ddc81f83fb0cce0a8c0db47dd8f9a0eac1d4807100de1f7441b910723024e9434f90d28fbb1f341d583a923021a2c3ee8f4703ee1f341d493050076031c01183f71eee02740c98199031241727a3c1f70f9a0ea4036902301f601bc88393a30d161ab4344803b073e01848ba808f06764bcca0e90d3225a1f5c22884670242064ca1184009a3346348bc85a122611f763e683a5075245823e6c7cd1ffa07dc0368071204203ec8b580e30fba45bc206806d00e24084037806105fa1f4c96647dd8f9a01c48b584cd00e91f363e68ffd00e21f7482b914f20ae0e7c7ac938b0f9a07dc7fe803b00e201ac35180b9004e005c070906701f63e848088f4704a60c5434586910d5a1b5437f869f21c207bc1fd8d1906f61454113827d060a02ba68cc0b9002e114409081931a3140460388edc9f4301c476e80e1007601c47a383150d121a2c95e93050d3e3e147d09010a0cf01c4036902ca0af05a43e6502b850e026a808c07100da40447dfc0fb02693d663e68ffd00e205a47df47dd873e01c43ee8f58a01340241d783b1235140268c883b3232d3d66194807100d61a8c06480c7017232bc33392ef064207aa657c0c70172132c0f547dda716501a3e6cffd03ee01c43e690950fba424465780711a8201ac351838507f6415a657c07100763d6406b902b195e40ac0388f5901ae01b480480fb00de421401d839f0d1a1abc03c93a50242095c83e845121561f5c82bd09f075e4292815c071018e008c0c990568fbb) (q (ReplayFast.packedGroup 6 0x7de27e862903ed463630e9326a2f3497446c515d88420ae48a45155841207ec29a515186120bfa8a6c31d059e0c24195514984f600cca064db78c4e36dc856513786d62292899c1d90d0944b60e7810b0315446691f8f4d8f4a496c3a28f4c9d2f3a5c46c4e058c4e38143c051158b0a140c86f4e459c8a42b2888c6471d35437e3198560a193134426a8bcea17721fc3d250ad886a4ea284fcae515c22bb4843c4352752189c8434c1188ae11f41d084ec920f241c6085093886a36c491d8456a12303a434247278afa1c9a814c4332051423600f8232a10f48e431e50858bea199a83fc4210bc141f66e59241182d41ae1c38546a0d3163429a45ab89fa17142d55067823a343282bc355243140d62c985e4a06304cc23f5029823a40a2815c36b0a6d40a63159216a043017c202501b86ee405e1158536a027163c1b583d2a023185c30d8b06a0170724069500586ee10127fec06512393f5e2a088269f930c2417e4fc1804e21a27d0c62723ad3e560b883c902d93e4e08e845f268e0bb2471c02711c53df6042816c9ed7122c0b84f6384020adc13d4f5d839207aa7accd531c8613a47174f3b8c3216ec79d4f4d88b23d1e2f882e89e7713e492f4dcf8c3604746e74f0d9de6389a782c27b1df70ae42f04ef39a9613a471c4edd8622379a39bc4150e6d348e12b8d22864f15bc1934edb81c64f7a76bc0e905893b5603392ec9a8b10646a247b381c61eca766c0e12421387607a8e1c984b0eac6124ec9a8165052760c5bb275d3ace26193aa9d43037404e4d73808235ca74cc4b5239533d606e8cf49cf3039416247a980d21ea23d0c0390f4139361018e4c909f017c427481d88122072695c1d10f991f3e0e887ce88cf03bc2334d1d8082457268dc4cb2549343e2dd92ce9a1b12ec428479581e61e523c8c0d70f212ace04586530caa023c68e92151a36023468793751a1a4f4c69586070bfe39e23fcc655031e00c4329929d019e503405a44a583a2129233dc54d0cf51fce02693be8fc30adc5594785811202343fc87e10f0a1fca743c5450d0139f6045808d1b9539ee21382b901a539e62a2856b0d8939d62118da09ce708841484e05a6aa18f26d9c1f904851e166d982211c0a1e12403c21b100d39be2b9821b0b7e221a72bc2b30491394e017801b0465393e12482bb27b106de07681b69c9b0bbc1234e1d865207aa6d6c1f9048d2466949807a857f09fc15f468192321a020f9c1f3047d358e02d8130998745ec8c785a1226513c62788f5d208532be1d4900898ab18dc2818560920f241c9094c11920e3c425b4caf5175604744dc4907a7ca3b72252c1130949213e149853103f608c2424c44509591c4e0e88712906f0374207866a9067184c1a1882b8a1e00d2413c62724ea19ba40ec33907bd20062a793ce8fb3080460847d7822612a493647d380960eb428e835a8f9b107c36bc4a709c51b3628883ed0b611a7e34f86cd12ce087c4ba46cd842e086c4c4469f92a2258411089528cf718042fc86070c1a0814299c2b30489119e14b838580b202ba193c62909ee4ecc31e423d89ee15bc0fbcec90c7901d62a2823a804f01b43e6802700ea07dc1d4903283ef01b40358e7a80eb01b40358027047a1f3403a81f702d239ba0fbc3a900da05a48054075870a01b403580270a661f340fb839f0d3e00ec1d283a90756119c33d86670986213c263839f00de01b41939017206a3cec80283f50fae02248ae80fd206201d4809467b8cf60fec193467b873e0e94233867a8d3f009c036806b0d3d1ab626581c6870b08f40b4806d00d6009c3e681f7070a39bc34fd4291cf10e160b486650cc601b4035853300de00ec1d483ab064e40d480b869f2026093c80580df274a1a2434593050d5a406c1c2942b1e7609f46b946ada55601b4037901703de08ec1c086ad1e762004802808b01fa4bca356c19f205519ee036806b0a66199a233c06d271633a21eec6990dae089a193c06d1cea0e941d49028864b131c239431587423c220bec4b7086a115a04dc66f23a248fa03ac69506764bca013c7cd03ee08f4193809b02fa0f74013840b02d203ec03583151d42023c03a842d1ac50c560fb87cd047a0c9c04d817d07ba50a4013c0b5073e4e2c0b4806b004e005c356837b08ce19ec7828ea31cae0c5407286cc862b03ec03586cd0676104404780cb018e01ac0308315064a11e49de8f091a4e0f7a33dc06b00c219ea356c16900d60184356867b9d46010404480fb01b219ec8ae46ad816a0e7c9c5816900d63a8c72b83fb0d5a1b361c28ed68d5b0e7c0358f050822023c07d831508f21fac1b9848a87bb0e7c193817d004e032ca07938b013608f40b481f701f61f34035806107ea0fdc36687d90fa60f743568ea287bb07dc1cf817d2716026c193823d02d203740208d070192031c05c806b0046199c16a827d0642027c0c48699259636041ee47d381360c9c11e816900d61f4a3eccd07019202e4035808d0112393c33387d5852a0b52366c17d07ee0c9c04d823d02d201ac36680890fa7395ca148e4c8d9b05f41fb8327013608f40b487cd03ee01ac3668ea31d323934205890701d2010403580610cd60a1c34f8e928d9b05f41fb809b00d61b34a148e568f9f129c0c546cd83ee03ec3e680610d5b067c06c93e70cf74c1419244d38c46) (ReplayFast.packedGroup 6 0x5040b741d583ba0752aa7c0ad2731553630e8dd8aa972ca4aa4c8d90f4a1d140be8b2c9da743e48638ed2aa8f0b8c1a1410989a22e62083c1070212184aa96c4890c9150b6313952ca3231324a16846e83c7078c8c8553daa7a43e412b8ed2aa8b132c2015543898a12aaaa0c6210642478632991e0a26313942565061a0c20c5c8985179a2f2305aa9fc44d095954f612a825f1d7d028605082aaaa7710d425b94eea7c34f8417355398442475a421c027108554d61339534aa6f0ea4340553587b216a2a99cac904422c8a2d2c4f90b49292e2198a4aaa6318dc2b1552f886a10cc5c4544b8442512aa77d4ef0f6954b63178b58a59318bc26c843b259219baa3bc43528ed52c60eb9360905752c4291450d8a1a20aaa95c36907f954a61b18472aa4316fca9045eb8c3217aaa93d50b115d51a627c85bb28d1549625d8a40aa47500c68755218c3208843cb876b245a0bb417381170bde149c23955178b76545aa34c57d28d1547e2df85bb15955476074842e8bd708842f5551b8e3a1a527aacf5511b154662df85bb155d545e31e8f55a3aa3d52a8ac74f0f45544e31985890c9554469a3845caa1f02a43565335812e4cd2a4bc21f292d54362c994caaa1705e40e0543d861e4c7a8e9c633287917a62f491d2aa13132c630452786a6149aa3ec4bb28f951ee25d947a82b313440ac54c789a2531aa83c5c51525541627c85a6aa0712ec25a8bd8aa0312ec25a8afea9ff0d540be54fd844253eea018f54a6731e7427c9338a9f30da4a64434d88420d34a064c3580e230d2a7bc217146d53d61a581a6a74718649d154f3a436017c1164dc38c56370aa78c73123b71f1c8ed54ef8eae126a8edc62f09aa476aa65c48929950d861b0921a8c9f0c3432754d7a9ae12c2a76c62d176d53ae0178033089d37de0b48df6a9d302fc272521f8e621f1c33747338c561ccc90c4dd7a43e48fa458c6210a06375a2f5c65b0e1a0b9c2f588b0a64710d499154e7a9ce15d42bb8a30a9cf2eb42c08a44a9cb18a45a554e38a1208b2802c4cb01524012a70d41f08b5537e3f9816ca9bb0f9c1fe54db8976117a849c4b72125536625a8bde853300cc00f85070531535e20f84e4a9ab13542688b08a9a7185c9c654d1812602440e254cf8c562caa8fec61d23f9533624394cb861e1942a64c4c90256121423a5471825651c28e8c4310be24742a63c4d517114eee31593baa98b085c17354c389b243eaa60c5670ac652fe212920aa97b135441351d1a3a211caa5dc1ff045952e610f89f6a96f12ec25a8bdca96b496c3a854b38ea61d6a8ebc8d923ae1e942f78e5aa96317aca0154af80aa02ba8cdd19b234e0e9478450bba1762362a56c12b08e952ae4ee85bf12f152a62b6938fa71e1772929c635090e494a9d8d22d2761529e31b850f0c25529625a8c02a947088410f89f8a943015407780ae93b312d425e89d8a93f131c0549238930f12d425e8986a93b087c4fa549b8c2e22c2a4cc5f12751525e11089f2a92b12d44d45493898e524609584728c7f185c31f548fa5e21012a46d361247d38162ba8e052851496630b9258a917140c2c1921aa9131ba42b25487897a277aa42c5bb0b7a25d2a31c5bb28c5520e25e898ea90310842f1547f8c6e20caa3ec4b5168d51ee25a8aa8938312d425e89c0a51716f49455479a43e236296ac5bb25aa4eb2a3bc43b17ad4a2ea14928b28d54e762df87308eef1ddc9d64ec186aa3b043bbd39d0eed51d6110821f13d551ce3328404a6534ca431e547183ca071aa37c35508ad51b602f837aa8d71714316866ea8d3086c8eb546783ca0702a32c5930ca1518e2de8a90a8c317d42fc8560a8bf4dec9d7545da81a516e21085dca8b3085c52154578b2612243285349a692117aa2ac4d50cdd114e30d85a50f021e0c91687730f3a114c17454538b7616f453754518c522b62835c4fd0b8a41aa8f6c5390a6a0ddc8f6544f897a1cc2a26c56d0bc9512e10f89eea893189c9dd537ba6f617929c7d38f0bc930463b487550e9618bc21984d518211db6186876ca88f2b7c2c089fca63b186c98e54458c6a50eaa21c4bb2231510611085bf023a0bb425f861b0e0d50fe90c8b0ea87b1624a1dc30d0c9550e608e84bf22314efe31493bea86f170c2f053c58b1617721a6c34d278950d69fc865aa86716342ee54318b064f7c2b285e318aa1c12a15c20d27bd0d3e019801f069d50a627e85c50b49508e16a907ea83b42142b5434f869e0d0414c5415823a4462a05c621241944669a59118a80f171457453fba3aa23629f3c58b0ac94f962459108a7bf140c2c18534a7a7087c44353bf8ade18f27a3cf4708b9437e2c490dea777187445852d1a5a2117a9dbc4d5251d4ece1e7805307a94ebe21085d8a75716ec39853a389f216ec9c5d1ff0a454dd60b483029ea313e42dd93ba9e9f3d443368f4e9e773cec44053298f4a1d648e45327817e503297fc5810aea296a967d0bb247d4ad60938034a43b13bc90e863ca54b0a6c202529980625032714c4c706ea38a293ac31d18c1499e30b8619163d497e01388fa9173009c45c5241890a499a91cc3750809485e017803104f60344a065149819a033c8a4521382f2372a711ce2311b148460f2832ea3a3045c17451cb86d6346a8cbc3531a3546460ee80d29c47132c3d287451c45))) (q (ReplayFast.packedGroup 6 0x1e260f28788a0c307ec13c4789863e070c0e383050f11414e30781fd29e5369e0178da6a0870c7c06486210996199c303853703ca40969c281c3038e024c182810500ba02d4808c34100690f9612783e49f9f03ec09b41bb859e0aba064c0c90376132c7e74d199a3229d27e7c31f0c42199c3038ecf8a6e30b61fb80b48377032418f87f30c4230b40dd866706a2058c35a4c2d8192132c02b831f0c42199c61680ad045930b618f9467060b00cc017865524da033c14cd40f0169032614c80c9185a3b3c182861129253b3e264862125b214da182c0ad00ae0a64064822d005e07e477d8ecf09921fcc0d481ad24da11cc23a81cf0c060c140b64ecf8c42032414c8057045a30b4284921b00ae08b477d84c900663b3c9c084c909ba3f3c6fb90650cda41827e7c4c929593bee264844529213b3e2ed8efb0cce41fca074c2d8532132406481b303720c8423984750c06183430884450a6e015c116938103f2137418294c720c12fce26884d517e50c1618283109843187480844a985fe0c160ab8306853330b484384c50caa02b4064948b0c420a641068057045a4e04284921b0ada028c81283e7060a176c16a8667019a06cc89889290946122c89c84a9237246ac8cf90c707422dea254c48b0cda0c5c83b43058ada015c11681f92702131432a913d22ee12a424587f31d9a0c143f986670372410c8948ecf20a63f3c87a8c21211d410e18b907309d2410a8bbc4c50caa45da89ec3d9041a1334863928b152d409626283fc8533032445c90870532024431085370c1a1424054902507ce00d430684c5030a12b430784e503a6048c08a5025898a195481284b0a27344f43369138aae346fc5445553830207040e58114a10f30b414c80ad0192421aa11d57122f2427a843c0a309960ff4a0680d1284530b605680c90c42141429b921b2aee132c05183e91859417e5459087151d30b602b86530fe602441169381004a16cc2e885db0cce034c0d981b9185a417a3e1c7c3182d417e0fc848b2aa6417aabbc50523f616dc0fd9548853302b40648298aaeb0fac1fe4ecd9e1e44e48ab8ecd224138162de8e04aae32a5c084928b974a4a2c5d1503fa07e3a6aab6c3a31dfd559e9e785e2a31346143369188a863060c25650c791b2026c3d28fb3238542d685a956b09d246f282fcfe120be3b9c8a2910918424262671d1bf13d922a62bb8aa0819302b4064858327be016411680a3115200cc06885d5241650c2270c60329810bee04d8e3126ba5352178c6371f06184a064c2fb04fa03242f2937b26e506de01d807a81930bec13e80590fe61884295853119c603bc2ed82d509960fdc1b983650192034415882b30d4a199c0dc81b7072e01643f980910916559c188816f05e204fc2704ce387ee0dcc67183110a621fcc245914521aa3b9c12c8a0e9da73b4c75790c72171338e1b980b500b20bec13e8ce306ca02440378f830fc23364298852b06a61884245956d05ea184c2189575170e12ecab855758ada23643d2925b0e8a5044ab9cae1236a288a130c21704c155c698e84570b7a1d345928a612adf1c348dac217182d449646c87a50e8a026c268941116fd338e02c82fb0916132c1b280a30a6214ac13e87f30122338c89288b91f06082c01a8123027e471418381a90c060452892c27d04ee03441cb80cd05721fcc27291252369338e3f980910c4247ec2e785d11df655249e781b9036e009467180d2aadb451486a827f225d34661348b2485f702b417d80ef05aa0ad468c85dca37f55b42c0956ea36346c4a0991beaacb460c8bf515b874e0ecc7704d198fe602b402c82fb01de0fdc16a82b30d4a0ac466c82b501a20334064836506e6132c310856d0a5614c433381b3037206dc1fb84cb09ca12bc02c83530fe60244ab2803504160b7c188915b15962afc2688d1885f70bec2f2556f8aea27d2ab6cac90af227e2aa4c5b70ba209caa83c5050b6e4dfc29a42fb87ee0bea8bbc4ad204b06cc33348439086026a7c1c2df2ad93bee05a866685f70bec2f04843aa0e2a5217dc0ad1df645dc298852b0c4248cc1b2805909961fcc0c9954901a2109c05a8667036606e40db84af108600bc245844f2ade092410282fb05ea40947f08ee71f064262ab7c48b04160b7c18881769087210c02c87f3012200d4ab2c48b02ee4714188554980b2132c42187f30122176415d80b50cce06e40db848b02de05dc18882f109c2471609f816ea2b755245454efba2ee02b477d8276a24b19b4876915b1e2644948de80e91a2907de30b81f6a2ef14c429580ad00b20244310865323f616dc2e785d11a1609cc01284cb2466028c33380d3037206dc3f98ce38916554c7739177228a45b48be806301c2023c2088ce29da7559476951c1a38a19b48e0556d85c200d289ac2bb048941968328317226955ae337862d1745026e313809aaad3442486a824f1dcd559e8be9177221245b477391890a8a1ecaa9bd55302ed501e4138b330b8a2cc28e1d40715d5460e3369182a36b470c8749157236a46ac8908f0f237210542a2824d01c254daab2c259049a3afaab1c18303ba0702ab0ceeb228e094c886555f837a05bc0e7813f24d9557621d84d924a9556e26491cd006a049c23755598aea27faaabc1c7038a07749364863a47e218ca735555899a209aaa9c3112aa3) (q (ReplayFast.packedGroup 6 0xb3c2ef51838f4a45763a292189cbb397429b51598d1a01ea89dc35307a522961b788a4a25f4c0c13d51298abe44d2892c0ad2a8916962dd85a4a24716eca8250ed898e54aa4e0c4bb1381431e2d6915ca18b16ec9d64d7381b235ca85ac4c123cd42b630e9266847b186411e491d80ce2472849c0652599381e0328e069db70ebc01f807a9a9b3b6c1d49207274200440018d4ca0ef0144927505f8c324e72166c61b25a10b1e16682c701a5414e08e934ca07f0ad497050258b661f842b550118122025c2014fe18126025c2584ec99d923bd4ab68f108bab17542f143678a0e0d9c90d4f998c1e18041804f798d7a1a2a084c55d0c250326064810909920a0a7bace4505551126222844924d93dc628482290a69348e7b18e450ac51f768aa827a8213042419080c91a464f7c2c182290fba0aac2f18e458b9a175413d4e05891605d26ecc1c924d9348e06484cb080a042406483210fba0aac69185312a9e178ca4085ad0d9d1f7608480c91a46188437084cb0642122c3ee4d2389960c8431082af19c60b440d58377010a22a401786670caa40941a8815b2aad338e15682af0a6e0b24284850504f522e68758f11049e448a454c2ad055e0b2413d47bd89aa1ef2421c2691bb11f0e17b86128f13174490885e0851b09a41464707a772169a10ec21d182d16ae1b3844708e5156e1b9948a89c317342d941098212132c064828386e610120d5c65326bd04260d581090f12308414193df041a2e1c2708a96850706ac08487890996032454b903f050513865d28aed0b7a305c25d870688a712ec5c34283970e2e945768ba30b7a0b6431684fd0b8a114a084c1ab0f121414141913d0a6a486c1f7820d00be4dfc2d985cd0b862bb408487c32ad50a0e26580c90802427c28285370356160c3c480c907b2025c1f783e909c2156c2f085d10b5a16ac0de81171086122c141484395622afc25d8e448b57497c0f1455b86a6421c90885db09c648d40de8117152e122c5c384bb08be1d0c8e78757216a42b43368b1914b2085c87444e187de0f64282853706a605e45c390931731116e9e585e2869f025c80841ab9172348c0d58789099603242d593df20c210049ef948b06ee08b40fc802b004a414c6d383650a0618841a794890caa138422d88b10c260c442ad848b225e44248b691451ef245f4046806708160e9c06d86848b5722e40d585ab099a4d5c04d45ab9152539c4218e310f4a1d1426580c90b56550c201843106a650422d5cd2311521e2471887a50efe496c1ec85aa91531e2471887ad1172348c0d580c90916338c87648439172348c0d584cb01920d3c2018353108638c43d2874529ce05f4454925b0916381410684bb08ae17c421982e7161138167028534908706ac69188b901921e24421848b19c745647cc8287050243ac830913a9087210c2688a8e915346fc4548ce2869f0d3ca40940c9c0b142413c82839c0a44a47ba828321953816702827f050e3dc2702cf650502431245cc4cb0192100406487890996348c7f0856d11b21e942c188b907b2025c1a783e720ee13348c18e050d9e17642029005057614ac298803504160b7c82f5077a18e026c42191c3042e41da702c0c90996381484fc531080938163c48d230b060f642b688d90f5a122c84f8e0521db2a2c5448a8d1d42304284fd0c70cda43b282fd05f05f5381683b821715d62b7c7028ae8a0ef28b45158e051441417e53b8a0f042e2b327f0c56d0b063f8481fc3d908013f86a11909f20be085c5118db7144d3a8625d8a8a9a4706ac2f284cb019210041f787890ada06ac26580c90bc2170c04d840506a64494a9790c89067132c9af42fba4b6305c56641afa0ee17720d5c78905f6132c06488b9035610049ef948b06ee08b40fc81ed0056160c82986e11b4e0d9428190430c425034a0794890b86026c33384cd09c212b4a3f883308b606bc188855b091644247bc916d1fc23b9c0208d2288b751fc188848b230d06ae75080c91fee1e2471887a50efe496c75082fb20ee22e484e9043210e132c06483d9012e0d3c22d85ab207e03d4a0486550c42101480286670a6206ac2729183095a4f7401a45abaae2511c60b8217145a28ac13485aaa07f13948e08169231619b48c7445b8f123a8432a82fb20ee177475082fb0f12132c06486210ada160c2ed8401080a40141a783530a5614c46a188d90f4a1d1492d8929012e22e484e9043210e40fc7c1848b09ca460c01a820b23120bd4179861302de10c408b845b2ae62a2a8c1c1852a7d42761588276a07f501c1888e57230613a481f9095213a420c2a28b769d431e2482182fb0996032475084008f4f199c3d381c2a5171394257504381a2410a17dc7890a0a484491a82faa4230ac415a85b285f7218c17d83ef23f6176c89e48638a0a4f7c2e692db0b650bee17d947d10c50bee28292110a6a083496d85b30b860bea908c4cb0f1203242b685db23f610141ec8d43213e122c6c981172abd218e3c486270a0a421c06492110a6a486c6d3835324da06f408b88632a9548462b685db23f60f6484f905f22f2085c5075177856209ca89ec5050a6a541c898c05f2435423e2c19394a10f033494d5077a79633f2839c5db23f5410e05f82d49d430d3ca064045808a3a823c4c31f0192188482184cb0cce1e24832c2cf2421) (ReplayFast.packedGroup 6 0x34ce1ec84aa98ff07440c44c79806600c4aa3492d832e010c04e492380a2486c119491384020adc121490d883a0d1c0d3467b8cf64c2429b49098836103c276490187de369247dc2bb049120ae8eb85e7105523e6070940100f923ce26792c48d0f1a1c75848ef881210ba472c24104592376219941f08b1235e31485c50cdd234632a93a09183194c63048b5898e1012453cd9f0a8d22762858562912b41fc2e785b09123078419847c98ef61f22445c5c31ba5221618481e5066121de27c87750f0646fc2914873863a4e4a436c05f069d21a630c93389093460c71848178392062233cc0630cf11fee10282468fdb155c68547e381d20b0421787410e011f6e01d80fd032a037c0bf8f7900f51f4672681a729ea00cc17a82468ec7142c0d3472788220cec1c444e781fa05fa104c27704e608242d844779a3a35e47df443f8a0a16ca0fac4c1109106369a693471a190186070807c804f093c6994017802e018443b80271d621e8c26a8fc10fa21eb43b4874f0f4a1d14315848510da12ec2198d0d259a13b423f847d087e039c065c40b2125009e273801700c221dc0658eb1004e135404d85c303e9032e00b806110ee063406580c709ca058c0b484d51cd2009c037806d00d6135404d84772032422476382351f9911de038806d0a8a2214854902f1fe608d606f8fbf007624620fac4d50c5601c40378feb03ea205c479856b0a16140c27a88f911de16ec39341f580e201bc24293e71211063606580c709ca009c038806f00da135404d916f2216170c47d82fd114e4f9c44a406180c206344914061802e01bc03681f502c601843f582fd1169018600b806125b107d600b81f5004e08d43f58489270908d689d88dc83eb005c036806b02da075c0c692d9111607d4468890c83eb12ec27787650e8a34343fd88dc831b005c3f5806189124e7200bc0170196031c272807100de01b403086170c4e38c43d1818d09aa46ac89090371ffe11dc47d80fb026a07d463f418d80c2005c06580c709ca21cc0c689132582240425d802711ca01b4035816f223221a43f681e511810636013807100de01b48d59121206e3ffc04d88fb08320e3c07d8d8280c3005c06580c709ca139c030889d12450186038806f00da01ac03084d50c5e1fac9fe91ab224240dc7ff8e370fb600ec23b80fb02de075c0c6890d258224b425a84ef0eca1d8c3ac81f5239222bc19d8c790469063623b862f09aa12ec27787650ec61d140fa9219066e063200bc0cb018e1394037806d0046005c01287e30262064c44884d527fa448481b918502b6009c85980df1b1e34548ab90e9045a09f415087a11f2d231e06b80390f8922463f1811709ce21cc480889128864b6444ed2651181224625d87eb2232248a3f1c7e310ef227443b8309118121de037806d05f91f8e44889130196031c27287e30196031c27291850fd622d43f5830911b91f8e31787e3022e41ba3f1c7e310ee031c0118193031605ec83a48918196031c2728445098212b406380231c2a0622273c4e71122231a468c48524bd231e46e88c70fd522462738891118f1354460489189ce1894300923f0f4a1e8c3ac91cf1f92224431b88d128d6026c46b85c30b620f648e483ef118d444e9a681951b9510fe07d843f08fd224627388909f93139c46048e38b66099c6e5456587b216c2273d2d10aca139c47186032482009c7e488949c2b132470a48e39f9218ec038806f0c72444c471911d0135444e31d863900e201bc88980270136239488ec5c327cd444e31d86390a76189491f8feb886612ec3d287a30f5a1d148e7874f0ed23044686921921f611f427684ef023a0cdc20c80e703b64ac41c54fc980de01b47e44fd7898612b278bc17b115d2216038806b1e02151478b4869823a045c480848525812176219847c8acb21cc06580c709ca13542b2807122de0c2442e456590e6135406580c709ca139c31d806f00da01ac44291211d8e40642b29127104e1064037806d203201ac76388731f82499c1e38309223a444c31c80e30a7635422b2c87308ee18ec2b683ab10d221cc26a84850aca21b2442c8fb110a18dc42e4e698b86026a47dc5451fad139e47d888b09ce21ca3fdc06d00d6045c08e816d03ca1fea4a3c0df03b64c6c03d48fb91f64eb496c80cb018e1394486892300e201bc734912123564f74312866f0a8a22d431b89469cd323ec9d692d90196031c2728923121a10cc3ed862500da01ac0308023002e122c2b283c727ba19bc73487650e8a343408b811d0ff607949dc4e69897613b4277840f01ce334436f86d30d12076c0c9811d026239a476d8feaa7bb12ec036806b0f8e1f2c3a287691a1a13bc08b81d7277305b489dc3091169159625d807100d615943e387452276115a2b2c62500e201bc036866f0b8615947e48638a75b1fac968d3f725a14e862628c60a5a3244c2fa860309864b428cec3a52339244e26a84d112254e76013938491f723ec3f593f709aa17d430184d112261304968d2d109594e1626a88e491f7009c47d860324814d5e1b792a8a5b3135449152d1a70a031c0118667063e0622966c4bb29194a6e25f845ea4cf01c4037910308f2442a8f3c2d90ef9470692d82d90efa1cc425991d09dc33afc2a28ee09a6700f49798d32a37f448c1068267054d463e16785e4a313)))) (q (q (ReplayFast.packedGroup 6 0x1d8c80b8019012a00ac11693df107a20bc4a28889042e39423b1c0210aee17ac2ba859d103517ae010880d0afa2024010880d0afa1d8c4018825096a15bc2f5884d812a16ec2df885509c2214a406c019012a00ac119880d09c224e4467932d109a220c3f382690612430a41ac8d5226e22ea412c835104922de26a847c904b008445b89270b3a23ac2c08824916f00842be88248ec700849968762915713c47d5489f898e0dcc808483d8042200c2be8577109a4f7c429480d926e00823b1c8cf0afa204a010c9170041167604b809106d60ffa010c0210b3a031401687631c951676406859d106b130c3ffc0c50182025c049928a8b3b253c06280c11262138c48884d10c36025c04988350ffe20f40bd90710b3a54ea41ec7ff012200a400c8095012641547b9819902623f4241ac09701224e62406c021018a00b40d38021018a025c04886eb1b420ffa327c6191ea11586302860f0ac1137e2b683ab201100863278835004218d4a79402180422032061c0c501824d0c26f40218182031427280970126227c45580210182031405b80c3107a095c45b8097012a024c47f904921e6125446448ff8042030406280b7018620f412b88b72676024c03180970122021c18b904f209a3d0480184130756035c23c92c30e4d22de04a809321ee0c5c82848ab8ada505c9d3485b84ae097c12e90b6906b20d4455894f0c9e097412f88e1265a216c2de828d0de648b460b888e9157025480b893f0ae613844a547f781ae4c82327c7f70ada511447f864f202e22dc06188ab129600ac12280931a4a0c5c82d4d25818a030c29e85410bb2443a47fc835116e193c061894b0af223fc015824520260244049816502be06f43ff87a90a8240e47ab819503323d4a455c8b7129600ac06182450122025404988ab1a4a05940af8f43037a1ffa692d0f10a8244aa45bc64f0fee18dc2b693df267a4cb4a1d88e08fef193c2b687f7018a030c0608021016e20f49f58633116d22ae76585411d751fde3279017018a52a23d4c7f71f49193e3d4864f116e02dc00c856d010a491c2448d2529761772327c7a90ada22ac31a80b700320214244864e915724fc04a856d106a15cc4a584e11155394613490c29157253c4708093012a006449f809100564cb4118885b0b7e220c44782d90bca0af4134828d208a3d7c379922d05d6045c0cc93970ffd1ea645587a90ada39444a5941711a93946455856d1ca215cc41a94171cfd394649f9417119d22ae3d48e891156030c015824b012a024c75d83171d01392e04b80950b6d22ae2a088aa913711ac1bd47a99d1202540498eab29ea4ceca8287a91cda0c5c73847a9812a024c3d48e91062e3b423d4c53b012e00b400c841708f21ea47258391071e0cdc1cf8ef106f64d0c44d4e4b8126025c74580ff0e52481c62e47a98a76024404987a91ca20c5c72547a98f521ca49038479012a024c9e38e829ca314ec3d492e9082e01a404380931ca24bb406e8e8caa0b031406084e49ca30cec20884951ca21ea2a7ac63329e715b4a1d4e7f803200ac11980950126233c4338e7f10253aae447893f003202540158093106a08cc73fc21f1cfe0c5c7554e89812a3b2c04983171d1152ee06280c30dd61762a56c66506d6163c202853916ae1792171c03300620b8a72ec4c706e63972a4ac031089652466d28c7f0955523625e89a4a90312ec4e4547f8cb243062be90c0a8fb12f425d89c2a8cf12f4a4a544786c60fac2015017812a025c66c437986f2405aa11c509045248caa08c2dd02320ba29c2c62127094f9e62d93e71c5d4d3e9a78790a5a30ec41d983ab1bea4b447015407a3aa1492a00c3a91ad54ff61f485b0a7ef04744aa53e78752383a9eec3a91c11396e3b885ef9cb617bc29251f3894e47ca9dcc6610809373607180e11b994eb6a048562a743102c2175393883e109c2d84ca180be32841bd5385854208ba9bbc525267317bc173531b865e0c4298bc62100a208cc0fd822f0cc61fcc37082aaa5b3198c1e287950fe60aaa968c05f24c94b369828d1ca58b4c5c03f52b181c63b6a933c61f0c462ec457d811d137d499631086230689497e06791f4a4bb3ae42ee524b93fe04744ac52418cc2198c9bb5231823a269a8ebc637060d46fe10f9178a30723ec72b85dea277188c190924aa1ff041c01a50cd9b4a1c4c25550c1843e20aa81fc4c706e611b275cc427207d215e86088571d7143068608253049e4332860d0c104b243fa73bc06300ca01a473b511d8c4e16fca9c51198c4619542608666a167134487d50a98cca0aaa844c299068202d2837c05d08d940be90c8fff886648c2270c50b09c13d168178fff1e8940f62e68d548383198c33081c0a05f067c7a24e8788323a1a80cc0d700f91aae07386aa9f6f0ae413d45e989a2473c3ab85e90cdd3ec626384749f5f186c25f87309f4b3e947954f579eae3c827d5cf311f5e065c7dd4fa59f6e065c7d54f579f4a065c7d84f459eae06547a24fff833240f27f9ca5d141a08844fc4feb842e086c58f4fcd9f922b5c10b8a809f93087c10d8a629f830144a5d483d907a034a6c7c03d1b1d3de612f80809cd300f403d4e4d8492091417a82049b3307fc6cc4e378c56160431e925d298938567fd83a91fe9367e246818a9b1f096403c4d838ff212426bcc03900f5) (q (ReplayFast.packedGroup 6 0x42c09e861f0e4a37e407c86231ce2122c1cf84d300f64c3467944d3859200bc08585fd0bf604f408a85f5059e187c3928073039205b41888307048a074433186612aa60e7c2c591d91a9d042e6fc87250c42394c01782c909a604fc0a881570216090c69d81c11a2635946588d8b032a093c4aa44d38c42394c3928df9004600a470c8e71080e385c6b88ca3007639fc30f84d29c2f1c946fc802300523864738861f0c46385c2458725007a101c73fc39f1cdb4a7c03d4e178e4a00f407c8df90592008c0148e191ce200c400d802f05a233cc73f8689257a3a047418e0318ba38ac736841f0b16385c122808f06764bcc6cb4e83884a0f042ee4e81880e018c310861f0c460dec6fa93111c5e165429d8d511c0610742118e1725d638aa73fc7250062006c310861f0c4639a49d2839f1272365c1bd85950aae37d41d28e029ce3038c06f8d4702d2378a6fcc7250c42394c07c82cf1aea00f4394813f19ee04d4903868f0f2a01ec0718e268f2b1c94018801b0c42188c1cf837b1bf20ebc71347298c3e3b72392c01b004600a401782d105920b3c39280850e52176c3ca858b079a09147388e19080e379c07c816502a6389c7048cf71c82366c6a5854501ce1b148494e718bea17f430f813d1bce384e18383108e530b4400d8725010a0b3c01180290bf217d430f82c90bba1ca42e980d3027a39c42b38e1307863b72738c13d005e17d42fe8c151ce20c040af81651cda3c32738c13d0bea17f40b583009c2717f48eb4729859e0b2401785f50bfa09143948d25027e0c1a394c729059200bc12282cf0e4a17d42fe8e131ca239c409f816b060539c616782c9005e091439487251c2639442fa85fd1b460c1a728c61f062237742a08d8a9c2717740188dbc8e53177401887291b7b10940d347298e4a188472987291b7a05ac6b24dbd8c42394c6ba872985a21c94394801b010a18841e4816b02aa05847368ddb1bd233946ee851d08f22fd2394c2c9005e091416887251b461ca47044da382a6379a394c7290c3e312c67b8023005211e471c8d9b23ea07440f782511a3e3482625cbfd0afa293a49bc9370a7e150470949379b4614f46c847298c42296c1288d9a8e4b313c00d80310c42188c392837b0e520f1c6294729926e312c16782d11bfe04fc61180f9004600a42ee8eb918ae103409a86bb0e8210bc06e8c1b18a602b40ae8e508e4b24dc62582cf05a237fc09f8c2300ca18847298c2f01f200bc164827d1886012c3928c5b0bba147409a86b3260a1b5469c8c1b052e30dc04681f10cea089c19b8251188e44a46194725988637fc09f802f0bea17f42ed8c5f081e1c942c58245060d1c966ff813f1846188430f85950a7636f4623833707161c943949305240e34e460e8c1b184e06a47ae4dbd827e17d42fe8dbc9c8705a4629493798960b3c00d8dff027e00c431085f50bfa187c311839f126e0dec2ca8c430742311c6decc530aae4dd2625c2cf003637fc09f8c230c42394c61780f90062187c3118c4b073e24dc1bd8595026a310c29d86b907424a346238557186607bc11f4c4b9b7a312a6ffc61f062230fa6decc5302c630fa625cc2b01ce18847298c2f05a20b246de8e6d0bb6317c2078c4b0e7a10ba625cc5f183e00c401180290bf217f42fd827d25fa4c146b98c1b052e16cc61b81f104d61684625841f23f2034c253813d022936f661584e918ad353e3108e531a9e00f46ff4d4f81c6188472986230c2a09f4738807b0d121a2c34986e7260a1b543a08e7f1c86353c6bb8d7304ba324414b8dbd03e210bc113840911063d441354e7f881a10ba738cc9f09d23312736c023005217f42fd91f503a6074408a4e518bfa17ec0f581cb0392045264ecc9d085d37fe01d8ca2927f492c518493985a20e7c49b8dff127238bc6fa8e030756204c62749399ca224fc6ff8937073e198433185dd189e37d49688945055a24e42004e51926e38ba6ffc9371bfe0ec47174dff926e24fc6274d258c3e0c446f64d238066007c81d494fa60a1e4249fc9371c4e05ac6f14937926e0eb41d78e3d18b605ac6f64937873e24dc3f9893f128a37fc1d98c42928b0164932493fa7ce0e9c1d98c46926f17741cf86610c42198c31182c9126e249c20082ad0b5a0d041bd801d04f524e62d685f90bea0cfc93293cf003a348a49bcdff0766310c6fc816b1bb5249e33086210c46017c200834106f522762e6889c871300441c44917922e4364886824f1dd5245e48b825704a23aba48bd0b904ba3afa488ce571226138247fd53d2ac123ae0e884a12539235683c82571d25233e12e82511d29220e25d84bd12b5216e27187ff01a5215e08881888fab215c441885b0faa215c441885b1d5923264fe94751451220e42b825b04ba094475e47d584aa3aa22f5d2110ba2177a00cc01924421372061c62f29d900662ee85cf26f617942f580190faa074406980ef1a56030a3eac4dd0986177426e83ef0b9e4dec2f286530faa318242ac30d05f9214e34c92cb183920f61d483a11df1030e7fb84e280330064016901701860dea41ac0f31027014c042480d875a46923eac4b109ca180c30680bb0c9616dc18787d48fd70074019837a8ec73c241d591a68bd74e743f54021901a204c0108581101a1d8c41a85ea904b18ec2ce80c8901b4cb42f587e70612) (ReplayFast.packedGroup 6 0x1a3c08189391aa6097403f41038dce06a402a81570202334c0b18c9f01f61b6c2ed8d471ce2355c20787be82031b6c04681a900aa055c0858025007a018c06f81010206176c6798d03081e4bb4346807b1db60e7c1d48ce9128a33aa081c6db0352187c167805502ae040406f802503e202342fe85f506220c1c037810b007a09f449c8cff1cd2097434586790daa101c18b822709a6333c28e81d119d233ec1fb841319dd040606f80250db607c404685fd0bea0b3c30f81a9062201540ab830700de058c085803d0c2a09f4081831719360cd449c8cc91cd20974344868b25764af436a8407026a04e4112822709a60c4c080934d0a2e07443818cc508f61df219ac08d00c6176c65e8ccd081e4df497692fd0d1a09ac76d85a1196a0fdc65c410381be009436d81f1011a17f42fa82cf0c3e06a4188805502ae0c1c037810b012200f403181030c4203ec7df86b3240e19d4347833500f60e7c49c85950bb609042ab803500b2249c7198e0308321efa493cedb075237ca36dc5fd0bea0b3c30f81a9062201540ab830702c61b9c0858297004a00f43108cdf195234d47df80df240e1a3c03d839f127216542ab8db5075236ba02ac10b052e36e430f82cf03521b9c0128311127e249c08580730dce05bc311810300aa06b436d492782920bcc64f8927194924fe37382cf0c3e06a4188802500e6045c0b782f31a96366c493c0df1a291efe04690928dcf06a4167816902160a5c1688db9015a3d7436dc3171a4106de9ee8e268353042c0db82971b521b9c0d486da8dcf042c0db82971b520b441678f5d0db70c5c68941b79a76037c012810b052e36a403181b704ba37b42ed8de31be2103c37386891cd23b6c1cf83a90db6376a373c08d0dbd06de69d80df004a042c14b8da903e200f413e80790d161a4c36a8741044e06dc6ed83f71bbe378c204842f073e0ea436dc9451bb906de28e8ded0bb6378c6f883af0f7d042e012803d021606dc071807b0d124af436d8c810dce318c64681571f7e319a373c16319191b6e0db80e3021631ea0dbc9270217198c012820d055a040c33086210c3e09f41cf89390b2a14ec0858c89036e365c03785570402244c70183a51bea389c200834f00ba32f46f182f302d233cc23b8d46836f093c9eb894f0db5042e30f8621073e24e42ca8663004a0834156827d01c60ea408581b70c3e18842ca93a50dce155c4898e091bba0bcc0b1816919d632dc23b8d408dcf362c6cd816302ae05a46528cdb1b0234c20dbc27d269d042e29d8c850aae31dc12793a525224f5a012c10b036e1b9c49f80e3021606dc310932f004a0b246358c9519063b6c3498741085e101c206840b192250bc9704c95821606dc49f8c6b01c61884311805f046607e463b8c95192e17742078c31085e321439f854525d21a349e18792992b042c0db862100be08cc0fc8c77127e198420080e3265e009416882c90bb6108464a8c6d04ae4a546334c6b927e09f40719320927f31ac49f4c7b84fa4c82635c1b702161b9a49fc10b124f322413e87f6836f042c13e8c7301ae4c840858c7301ae0224031827d1272176c6b88d7f081e4e0c3c8410b8542249c49f810b073e0ebc4a28d68821702ac493810b05420a5c6ae808d00c606dc6bd85db19f235fa0dbc93f00e2249c08582a101220094081856d036e17742068eb91aed24fe493810b054201cc08186231ad60ea463585db1af631ec1e98d09127e328c02ac055026124fe310862324ce2da42be893e9a130a8401282971aba06a46844c7b8752102c1508059036f188c056842f02621cfc651868d036d31ae49382a11ad60ea4205810b052e35746bf8c6b07ee35b42d0833b18df31bc2174c6b85420a5c6ae89271ad60ea4205810b011a35a401f8c6a98df1cf49de83e098d7018c9404927854235c2085c2a101c635c2012c2c9059e009406f80d71a5a331c6374025821600941cf8927054235a46b889452801249e1cf86610dce35c41d484010dd235aa373c39f0cc2249c202402585920b3c13e80251ae2331c9908c88804b042c081862304fa347c6a780251a7e320c3d08193033e358c65a40258cc209f42008025264231ba012c62100be08cc0fc81ed004a188c1498d23020609f473f8d63264231ec631803b00f61a2434986e70e8209ac2748e170b2e324463591f9091a1f6a73fc6210c461984331827d0326070c3d08c7b18ee385c39f868d264a020412b8c950bb630c464b87b11909385e274842f192237e620381d109a5353e3118d2d1ad231cc3d08193033e328c69cc05d0261347e08582a11ad20fdc08582a11ad2016408186231ada1c9403d803b194602b4098472588124a7a085c2c9059e09f41a9803f02161c941508d71075e01ec346873f1a3e23bc6b64d1f854235c414b8d5d020613a46bb8d1b0f9e342618b8d088f2b15046ad472586a64ee2085c03f1a5a351c66383af18de042c69c44d38c42198c1688e191afa0244998410ba2b21a62081c6211ca6042c26981631aea1c94269810b02b6040c07180df1a8d040e269810b02c6041408187251a421e5467b87c11cd1134e0858103020a344c3108e531aca1c9401782c909a51afe90386bf026e133c0bf44d399ca17d42fe83010486362c12781ef1a3d042e39286211ca6134c651803b0215134e392803d0217))) (q (ReplayFast.packedGroup 6 0x3c740738cc51e5e306c78e840b01ce35344a44c1b9e5e102c60d81c9039a392478d8f3301c611e49f449399b423ca2493c00d1e42074c36d47d1921a3cb21c6c3b307191f1607280e10273249c78e40c781c2363a006c949018e04e40e58f1d01be018c0e98f33001a01e434687c512263c8c64d840d1e5d1f166278138818f04e406680c701823194631803d007e3c7c79481f9048a090c31b82f90286325209cc93f02710afe2ab824482733c6409c82be871b103433c42bf9e3a0734799800d057e0e341c8c66d1e6d0afe78e81c91e36080449c41399c92003406f81391e6e0e340fc82011e3e3c8c01e80790d221bfc3e282bf195104e672480df0e5204e40008003212504e600680df027201e4004930c8273018c95c800d927e0334724800d25ee4c541248f1f1e46325c0468f190fa23cbc78e8cb701c607249149092801b309c79a85511e6e003478c81d3186d00366138f350aa23cdc2ab8f2b083239240068f33039a1f4478e400d9e5611e429d81390d761cb43e9839100ee00340089092984f3924066825d04be3c7c7938f251b660bcc78c87c51e3a07249778f1b052624e618b8f22871b0334122855122523cac7988f35019a090c0a08f19071a11e479981cd1e3a24e43e2438d819a090c0a08f191e6a091429d81390d76481c396868f127239241d5807f000e0e323e9c479071d1f463e28f351c92037c0678c6518c61f4c78f82591e4a3c9c2ed8f37184e3cac2ab87d0984f10646138cc588f23ccc0e88c519e3648a40459092984f381c7fe808d001a3c8c1c8853b26291f4e3e28f351c92037c06681f9279a4bdc795853b0aa23cdc20c8d511c223ca23e2ce4901be331479b8c510f8a097478f9309199e14ec79583ab199a3ccc0e88f1b183a1aec903872d0d1e01ec00387931e5d1f1672480df019e309c78f803d0f8a01e478d86890d16074495e871f1e6604e409a847900223cac7988da11e521f4c7974c27998a3cdc72480df199e3cac1d58ccd01023ccc34481d1257a309a628ce4901be3c9412f8c5125a5331672480df198a3c6c0e88c3699a74aec489808d1e45333e066855f25ed333606f8479082e35347974cc59c921ca407f808b07291c0612b841d1e5e3cb41d980e30e0131b607a8c6c997b0e7c1d88397067e3ca2654cca91e4932e60328cb925da4c4c992800f047d32e6004800b252d32de204840b1e5a24347954cb588f231ea654c5db1e69327e03580f301a5326e04692ec992f093c79382f31e4132561a18dfc99233c9c1798f18991b349c40e4c899e66321660d8c8389d23c7262fc0f12542392462f8259007a319a63dc1451e3131de2748f3298d710942ee4c6781c601f262fc3a9124f306c724478d924e3c84074878d25d21e3c20c80690daa14ec98a92f91e45313e1798f268dab0ea436a879298570e7c1d38c2a988b107c61bc66d1e6530ae3748f2a984f307478d4c1b82ca3c9a4a7cf2f124f249c4a4ce49127f3cc449cc16b1e4d249e07482530f630ea47434729881e3cba380c08f0812509a373c0811c911b6e94a8f188dab00340748675881601a43424517a62a3c8a161c0e9081601a41d382c31292003434242c38a2e3b5c12a8f2101d20b0c13e840b00d21cac974878f25da351404685970fb23c8a28bc3a708161c043a0951c89a73c9c0ab8f3088f7102c7974413877a200219ac3351faa3bd219ac3a1074a3c1a113cf451f5106a65c389b1023a2bb20a6c4c52861013626583fc808f038c62288ee804b0094023804d1856390c012804d187d04062ca85dc809b011c30f82cf009a0c4469d81670e510136023804d02ca05ac6a5404d808e34ec0a68334808f009413e804d00de089c0238c4f1846039c0808c1f1b0203ec60d8297186e1efc18b8407081a309c26981d118ad04061678025008e089c6ff81010bea17f40b18300808f04040b0804d035204040b582270cc6104c4898c1519ca359465882ad1b5207b403280fb1f7e011c3f9808d0d660f0c1e486751bba0cdc6ed4413820205ac11383358bea17f4180430380a610120d4c0510351089e080802502aa0892080cde7004a314c0af8cc102be187c167804d06220bcc037827d19ee040407d82971b720c5c6908e2701ce13a43df8df91c71040e21281028353188460c4103a252157c01981a6809b00942fa85fd0c3e0b3c0268c331b1632fc188404d804a013408181a9044b055c61f41a9804a314a081c04d02aa368a026c27d009a040c0d4822502d633946c0816102d632c2112c16b190106a6081804d059e09f42fa85fd0e5204040af83028207013401285f50bfa0b3c13e8dff1846306c1818d810206307a080cc8d19ee3604660404d804a17d42fe82cf009a04041818dff0fe60f0c6f341018bfa17d430f82cf1c25013602685fd054217d430f82cf1c2617d42fc85670bfa0c0c6928e511aca094450d404d809a00942fa85fd059e0c0c6ff87f300ab0f346f3404d80aa0a5c2ed80250352350c0268100835306a4081c16318a5013602692d8820318842fc85f50c3e15ac2ca810103520f3408141a9984630dc6278c1f011a039c207810b81f6424a081c0671b723824713808d0f62102c07392848203057c0b183d080ab176c0128c5f0fe60f3472040258dce06a4012803d00aa055c0b18101193e334c07d8135240e) (q (ReplayFast.packedGroup 6 0x1b479a85db1e6e08ec79085451e5614ec1c689291e5a24fc7248f2305f249cc79442f9882a0be21c6c06d085e3cd217cc3390b420f8439a868d1db500b611d8f210a7601b479a85db05963cdc2a28f2b085e00340168423186d00b603880d3005a0e5a11dc53b05f101b649f8e4900da14ec11d855c85f324fc15b8e48847701b4010800d0a7e150479b8f2b056a30d2036c23b127e39240378f2104ae01b42ac86da8477008449f8e49004600346328c630476095c12e8f211e3e3c9ca04870503f20bd420382ef0ab2325479482f91aa23caa17cc41d07fd08ee17c8f37001a08ec79084131afa3c8c2ac808d25f64c943948ed484770e3417c8f37004215b4006940904763cac2b08f2f127e39241d58021004631946318139071e3c7c38281f90c6e325479482bf007e1cb43498c668477101c01183931e5e1a0401b9201048208ea340c93f1c923cbc1d98139253e319a1c6c93f1c920e342aec2b71e41145e1028244871f24fc72483ab007a101c011800d1b2a01f47968689083e4a9c799838f0fa6324465a438d85f23cdc49f8e49001a104c6be8f230ab24bec95586890a2e3cac20c838c8a2f24fc7248cbd127e1b9a209c93f1c92101c2ac838d0a2e3caa1c6c3ab0d010be6010893f1c92003415a8f2f01a604e41d9842508423cac79693d10e5a1a4c17c838d1b2a00f478f930908263c821c6c93f1c92095c12e8f2126123c7a17cc0211e5e24fc72484211e5a109479593d10e5a1a4c2138f33076604e42098f210aba01ec49f8e49004631946318003007e00f47948f1f0e0a07e464a82f90719104e49f8e4904ae02021cac3c50aae250c1cd42bf88160e8461c427f80d204e420381f904023c7c13f8f2284b73c943e28425083a3cdc796824503f2080478f8f2304b61bea0d3c1a7057d0e467988e7507223374794890d078200fc7968f35056e3c9412f804687230e7c1d98f350aae337215bce571e5e004679382f305ea0bbc0088f188197141429b4061867e104a011c0231e5611ec4a484d31e32156407c8061072902c620f91f280c302c479980611e36003404787cd1e5902c62ac80231e5603e42698f1918ba4b2c0588f2108f201949898c9b1e460adc34e83908163008c79586b91e6e15142698f1908f2032c0588cb88197156406546b98d723c942698f1900463cac23c80f9056a1564989869d805e02340478f230d3a3cb235cc4d31e32008c795847901f21f143808f37262600bc35c47018046253c79546b9811a023c7918f2d05721a762d6827a8197134c78c80230d3a3caa030c4d31e32022c0118f2b01f215640658f2e8047008c2698f19080e3cbc09c80f9083a3cb40479092804700c4905839f0e02481c3478ca91c92018479080231e4a3cbc3e28edb1ef23ca4059c7ed1e69008e017802305661cea030cca91c921c04903868f0d724a341cf80610f1e3c9405980228f1f0e7c3c782571e6a0ef46288f2e8f1f1e3c03e406184a601843c7c00504711c062698f1901f204d2089c55f0bc5008e2698f1900ca00c401182b305623c84791808d0e021564976402389a63c6407c8031004600a40068c6518c6034c64f80d51e5e392409a9093240e022c000868f1e3601ec0888113073e0ecc3dc8f348e771ca479b855f04891c069928c4d03e50956006825504ae3c9464f8e488d773f5ca06455982723cba09bc13724121c9a1c6cd871e3104262ac8108834f00cc0d3890d1b7a0e642118f2d1e6e023c35d8f21085e07e478f8f3302723cd46448e4904ba00f41c646bb88463ccc2178f350a2e321472445178a7e1c02217c3c11e6108ee017800d18f6103c09c853b00ca08ec79082010aae3c8c79a808d26a61b7c3c7873b0b9616847968c2b085d08ee09c81ed0056003428b808d011e3c8c79682b103f6107478f8c9f1c92093c11d92ab0d124e9228bc065081e04e40f68c048023019409c86bb0fa21a2434692a7257a04d400480110dc63cdc0818f2b08161e4c64d853b0a2d1f4609c8c6518c63b6c794834300f60e7c1d483b31e563cd42ab83988d77019409c8001000e000c01e81351e3e1aec96593090e5a14ec3c98f2b0abe1f0e79b86e3881e4bb2030c25300c1043e170810f0f8501fe37192ab0e5a1a241c5800700fd0e261c48c5c84ff023413f9282801b25240068f2f18363cac06783af12723cc2006cf2f0272306c795800d1e421f44207840d08123cdc7998f2d03a607441a38f191e36309c7248927183a095c9038f350d1e104c628cedb1e51309e79787d108123cb460d8f2b1e620f0c37447d19e5e04e43e88c771c92314478e8c8b184e3c62645c00d1e42019c797813919164bb4992823f001e424a645cc1b1e56033c0478f2d068e32a49054c779e5e04e463b808b0002002478d81cf1e32246648c813498ef314478e8f2f027200347908c8b1e6a095c4938c7699173cbc09c8c1b1e5600347908067019e4bb43468edb1e520cfc6454c519e5e04e40e581c918a23c6209cc0e301ce04e23e8c53b18363cac3e88e49192e32a61e18f30992f306c79580cf07351f4629d8c1b1e563cbc0068f2100ce1f444948f2d011e1a123e8c53b1e62306c795800d1e420f041dd8f351e52095c01f8679011e1f42641cc831e65313e1d08cec98373cbc60d8f1903963c74613c1d318ed306e797840b1836) (ReplayFast.packedGroup 6 0x1b3620790908d7312f44b646a98c3a299a34ec61b1c691a3e25e896e8a4718743ce865b0eea1c3499c85228d0303dc30689008cf315fc5124673a6ba38c2224c4490379172e915800e8b430f6c2db4561881635321b0c60f05c20b7c1b0455d85b24f822acc44507de433423945558856135ca3c40b98a0a03dc0658eb303f6015c14d80b88a9b154447d44d386d614e2251c56f0c524c2a250c189031e0744255434b8696482a23dc02f006647b41bd4471897e3e4a217c405098650341ff441386124c7a1c9c58f1bc1030605b80c103d50e4618e9118871f0d2c1cc438d896a1344980849a85f300cc139827905721b3212dc21f04b60bb217ac51301ed0b0e10f82b785b24c2a12ec4c718c1095e2dd886884a30adc12888d504ae13a49f74257a17e095c75b4251919e09741288ec709d23b0a15bc2b7210243bc27490e6856f0adc161824f211613a489342c39d4e13a478a42b7a7da447a158cb13140a29b47378b1484ff1744673427586ea0c9212fc5cd2789096e9b6852484ab016c028817284970aa41578665218e100211dc097083e4b7a11cc665065908c630186110601080630e884283e70b3c19541a7897e04749f8845e82730da47d8413786de11c430692a8826b170c21f4113a26e032207bc3ef0b6d02e605780bd244209d2059c4bd290101be01a91cd06c6207a036c4bb29b100b6307860105fd008e5ab84cb244e331a007c31f065d00361ff921509861012001c3e91aa90006000847b1e56134c78c800d01aa02fc05e80b7127e39243948f2f1e6e10240018f2d1e420d1c94a8255190e3cd2001c47b1e5624fc724840d081e3ccc79b855f072100062698f19001a035405f893f1c92018c0008f251e5e003c790929504ae345479a80031e3d003e2698f19127e392400680011e4a03d478e800f0e0a3c7c669893f1c921c1478f803d001a0adc79780d500c6097460a89131e6a080c791855519361a343e84001801e24fc724800104b2094c0168f1f03f23c82000c00d01aa24fc72484d31e32000494a8f208003003c49f8e49000200f478f81f9001a004605e8242800324fc7248063001a035495b800f001a02f4046800100163c8c0088f1f03f600b40118689255608e46d98f20805b003405e893f1c92094c1218f208047003406a893f00f23922008c00f127e392412c880a801f003c790802d00da3ca47978023011a3c8c100808f1e5a003405c886d1e3e00242698f1901aa24fc72480111e4a04d49498d8e80db00b4004800109a63c6400680d5127e392479783af123100b600680d5017a24fc72480630dbe4bb434492e91e5e00440368f251e5200b46ac82591e6a3c7c9e692f71e5614ec15f406d927e3924031800d01aa1b7c34480bf017202dc0118c6518c6004479280f71e4e0bbc17a806d1e3e00f412c8c5f0cf23cac1d980b280db07e464a4011927e0044724400f89a63c6400680d5017e24fc7248063252a345412b82531e3e3cd47928f2f000701b436f92ed21261a249928003001e3b6c03d823f1e520ea429d8d0b1e5501b60068f2f09a63c6406a893f1c9202340048f23026a213c9038f290d1e3b6a016c03f075e319a006c02d001a3c843e2893f1c92094c26986da808f12840c5400d805a003415d932a801b3cbc037802d057a24fc724800d008e3cd4010825f0766034c036825b1e560b0c79b827f084e10841258f331e5a324423c81370e4e000c3968693047501b679a802d057a01b40898f2a80db14ec49f8e49076600b43e282c31e6e108479693d10e5a1a4c7bc4047805a24fc724800d18ca318c0238f2b081601b429d85510aaa153479b8139034e096478f8f270f1a36cc2e582ef0b2e19b43098f330f663cb420f84a32669069e3e2893f1c9208ec01b8007007e00f43c98f291e3e1cac29881f90dfe19cc1184139927e392434492a70da901b60238f2b005a24fc724800d25ee3c7c12c824504fe4ed2023c557034d00b649f8e491e4a01b479a82f9005a3c842ab82b6805b3cbc79282f900e20034158802d081e102479b8f2d056a025c069402d9e4a00b40238f231e5e04e449f8e4900c60234976932503e50ac60238f23127e392479781391e4a0be40168063080e10742128f2d1e6e16840469368808f24fc72480471e4e093c78f8f2f1e4a0be4038800d1afa0ac421183291905011e79781391e4a0be4038802d001a0e346be8047080e107478f8f2d03de023c354438d9e5e04e479282f900e200b40368f35127e3924031800d1e46023497d9325251a0e3c1c680d3080e4d4a1c6cf23012e20bc1c68f2c871f3c8c0468139127e392403182b50f850e362a5854f0b723cdc2d08830808f3cbc79282f900e201b479a893f1c9200346be884f083a3ca4796803f008d0be6795802d127e392479781390752102c17c838f1e590be617c800d012e50247908f2b127e39240368f350bb63cdc797838d049e3c7c6328c630726199c14f909f045d0e4e49f8e49081604e401683f51aa23ca2158c2b127e50be617c8f2a871f1c8c9e8438d927e392409c87b085f301b40168f350bb63cdc797893f1c921ecc6228f2c84770ea46334047875e011a016cf2f00da3cd401685db1e6e08ec79085451e5614ec1c689291e5a1054047893f1c92018c09c82f905620b541498f1f049e00f495b42f98272)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26ec2bb8958923f15dcaac47f181220aa23dfc245262a0acc15441318062007c09847998c4e50923c3c05f0a6230c20f8c1f103de43d2302c0d7195516e69f890a08b5f036404f451da04e403c28e901e8b47288c10f8b808b3f0b64273c21f15b50cf625d948c83fb44d4183419b970617145c2412181f61fc2086c5af0c2503e69a382ea80e3183c24286e9297e03e40fe8203040e0b7c2dc80710c1e18141cc94c127be15b4374920b08462be41be810d02422d6c56a8c11142d0436374920b08462be4313833d0336043219ec63d0f461e9430b8bed17e22c242dd84f925aa0d4c8e0419b896a185c31e87a527562d4a090c62b0876133c31e951508f901c624286e9297e0e6490580bf084603e410382df0c1e07f42dc848727be04848568c3500e20cf45d24071a97e482c21182d706fa01c40cd80c509cd04862438af916c103e624286e9073240f407c8485090e01c490580c5186e048490580bf297e1ba419ecdd30c16184431184c704ea1004333831f015d04361cc853b0dd20cf45dc891f124212d4268810d0f0d0cf61cc853b05ae0df421d862b0c2e133c23e87510eaa1d643cc87cb23920cf439b8c2689cf184413a8f8316b10486374920b0846034406294bf05ae18441be807124460c9413a83531f0609ec8568121174a2e440cdd42d033504860908627247e1e8c3a78b8f076b10ec26c847c82430ed425a8b8b285a16ec96a857b02410ed6856862b08763ac43d287a30f321d3c26c9306833710ec267847d0ea21d643cc91c90b3e168c89f4121a8922bc2086c57b24462fda07cc48524161ba42118af9073252fc24380f917662f0c315903d1782488c5de85dd0ada545c51a821f15e503e624286e92416108c57c8071090e031461b8b51073240f461c8627080e033c068861108a20df4911832504ea0d4c7c1803504f6489407c810d188a18f43d5872f076a0edc216812120aa1efc803412180c6022c976937d0d5e1af409083171fa1048601d812109ce066c90e4c458af62d6a61ccaf9018a184413a8f8316c12d46038848524160314374842316a130de092812d00692d4657c8611186a09d47c184d516a130d6263846b07f930ae25d946e984f18bca2a483d874e20f260dc4c1288d0fae1f59494851b16f41464c118afa46fa496c0d91259301625f8e0c964b094c97347df88221f7a1c7c5f9071d2c863299274963b102c6274b17898e54a2587c0d71af106fe16781be960b00e480c44e7832a139a448c30911212be62608e1e839f073c9444aeb80d641da2f9c61b0be52b6e2dd94fa8eef16ec3bb4a95897e373a11ec629047929ce0959190941716f4a7e498d8b7e39ca4a7c4c32ae906ee18e81ba92931314ab1493f8986537249cc4b7264524ce16f94a6924f15ec97f491989aa2eca47dc6e9080107ee117823303f642a246ac6170c3a2c62467c05b249d06c60329352808f074408281b1008d226e15c85ad1b890cd619a8fc6910f24cc8b5438f8c02183c303838e909f04bc093850c905f12641ec804c801b003457544838906180c6e447c38b220dac90d86012a591cd61b9836724361834284881f1c524ad2006c00d15b51ac626a91ea8cf73524183400d8f862c743d88b250d622c5c33d8af90b1e463c006467b89a219ea358c7c3163a1ec4592882f0d62130c9af94ad15f22c3c26a867b8cf6170c39a88268f631634a0b467b8f862c743d88adb109e2c8431685dd0ada1634592863d0f4a1d142f08887113619ea443c5dd0ada1f0c58e8adb109e2c84316858d164a18f43d287450f62221c44dc35306e650fc58248878bba15b43d887c3163a16345928adb109e2c84316863d0f4a1d6441786b1131a221c26184c7162e2c140bd9322910f0b2c3108d07080a008c0168536909f522c9ef85830a0618dc02f91892666158a418c2d30b1e17923e1c6190f62213c5928b0f09aa20c453985bf20be1f0c9c6484f909e21b62c4830f10c1213e590884f0c622c3a427cb2115b6505c2c98af90f62213c5828355161e21a61c384d5205d213e5058619105e1ac43d8825d063a29cc421c5bf23fe39ba417c82f161d20c63d88627231e15b443994b10c7920be18f81e5065a0c3c0f2887314e61ec4592862b293616fc58e800d01911fb69b08eb08fa70b3c9c481ba8fa318cc88a93eb11320aec6d947cd890a48123e2c431206208c23e1c56d23b51ee618f91188f6712ec6084413863e104a3d8c4bd0f620c7c4c647b1897612d45829119162d1e1e46c87ad0ed2209ca3c855509de1e1c355479d8482082a3c7d3c119c211ba3c6c35f08d91cee25c817b29dd126e21a935b0936045ca8547358b02282a358c98d0caa1fe4358817b162d0036310858f0df6134c1b5860d0c0e18042848fc107a608b402b800c83e70c740f9472d8b0a505a395c11d25350c9e1938353277e1e948e087a28e53130c1f5836508051c8e2dd85bf15291c167db82a88e03141406486fb86d64aa2373d25d0bc91b6e263846c8dab017444d46a99b4e358a234ca7914ce045ca22856d08d216342c489ed153e2a8410f888727f21de2234d44515120c2c9288a670b1a16244f68a9f1542087c2dd8aa30ca61aa4234846b04ba2a6c18f84d50ab2137486b46a989ee18b492881170d522a6436a8a9b05ae10cc9cd8d0c8dab0c3431a814b0601) (q (ReplayFast.packedGroup 6 0x170c4838919013528e6a4593df00be140c31b856d06ca5304120918f0459249e749838486bf4c5497b82a680d749a42e1806b04130d7c70f820886bf387c1af4675863e51c22eac2310a2d0d7e526857717e9082631d856f1895080e0ef832c836b249c51c8927178a28da084c2090b6901ae31b8e73061215b408485e505a60b2c209863b004206d474180d303c205041968f9906020bf432f866304060d7c098806b1c090d7e0a0863b1ed506d673981091d060c24010856d0bca35140f0926902820bf42af863706020b7c170832d0cc6197c7cc8413036a04c469c806b07a506d62b68e731d060c2401085e51a8a07840a0832d0cca463c2098f95291e05b2084c56d1ce639fc18481b5017607840a0832d24d20bf41188f990cbe19942af85d5025a0d7c042810886bf12141af45d582da05c42398485102506d60108e730ada17742f285d31a8904262b685dd0ba6179416985d5231e00842638109080a0ff493e81ad036a1ee493192150d4e1a843518ab319320eb433a4109898e188c31b805d08ca0d8c8448d591a0e042417f4e9b888a130486645d5804215b46a285d501a53a56a4b8a049d2702eca7447d3863a1f4a748c6230caa1114309435f8c4600842b683cf27660d7c1784e8d8c4634fc1784e8ba2ba1f1a744c50b0b9a4372743c35324313a0e2e992689ce749a42e18e1f1ce53a0625586610c2539fe2e685dc997f32fc17f4e7ba19243ea739ca250afa2e2a738c4c71cd211bc2368363186d39a626384471a7e30dc1ba84749ca313940e884b0990b0a9c64282aa9c9300948434e45a8a60032721d06f08dd390631384b509a2375a037c12b00dd38d6082818e9c6712fc8144c83830a320a712c13f006903e6219811d01f2116270fc4d50135386657784b715e5385e25d84bd1365384e2df93649c2312dc21a9511269938366aa8b429c0f194c89d4dffa58e37f60eb88729bf70c749564df98c12253a6facc1115e121de2dd88769aab355459e491989a224626f9c913291135565678c11142134de69b8d5484f34c0c13c4ddf8c323e9a6ecc2d30bc1373e18e894e9b9312f431f4db58646199a193c4f70c52185c1934bc58aee2f126d7c5bb179936ae88c8bbc9b5334fc2374da3817a47ba6cbc21704362bd26cac2d9141532464ff822113d901be714806e953b12d454e46419eaa00321a5c3210c810b8e171834a98c718343088c62802f005c6484c5f802e317a60cc0171831327e00b8c9e992f005c64b48cf802e233a61bc017186d213e00b884e8dcf005c3734735802e1cd22d0c0170b410d8600b83608477005c11d447b802e11ea286c0170a19172e00b85ca84ff005c13f406f802e01ba178c01705e1363e00b8e2490b7005c42d4d87802e49026bec01724bd0b1e00b82c69af3005c75c41e3802e078a1a7c017069d35b600b955a9ab3005c7c14d57802e47b26a7c0171af9353600b8e189a8f005c6d54d45802e48aa6a0c01723e9034e00b80d2806b005c01a4d3f802e473269bc6e90ad512be69b84ae9a6b0c7ca844d31a07a1652693c5bf0b762a8a692c50b2049348e18f88c18996230251cc57d0ade28e268fc3db0c253456260928687b7005c1ed413584ce04d20c4c4c307de47dc25791e5089a062236dc3630db5342e00b80ad27ea0b2416884cb11ea071460c954f07d20f9c454802f1bb1342612095309a070cdc1ac4cfb88661a72251c2d9094533be8748f0f049e4482676d07b21ae13a48694c33849a30ca673ce9b1dd213a4772449b8976134424d4ce1874a429266fc4c1255d336e27b825a99a711e480e46878d0e12fc90c4ccd999a4342667c6330c9933362a290da998f09647624bcb998e3334605857f179533362bc8573178d331e51e8a5d0ae2297a662c83d1e1646748d44caf8ada463a41eccaf107a3c0a65ece450b2932e61b984c71fc90ede27b857f076d04de2428136996f14240fc85348b4b37ec2d24cb58996101264ac7f307fd31a66348199032e3ee2634c001032a3d6a60cc0932015248e7bd819f2135106e207841b082a46ca1cac89906f5004602881f91832021405e80bf25ee00441ca8c69124520361d1880c98ef46848d683a123751cae395811d01f1004602881f91832021405e92f700221b84119822d0fe631dc7ba401180a2306404280bd25ee07e40088c9500a2306404280bd25ee07e49cf4cab8112023c7a44c91a39a11ca60ccc19192207e449181f90a6530662c78c18995310ec5bf4c9f8caa184c64bc44d089600d2491c0510466140c49145338a6644d42f14c9583f231541194c9183f201441b58232991701441194c1980a23062644cd631a7214da1dbc7750e5e1dec29283b7049e1522642c0570465144e28982710b65320e226811498bf025473d4c4989ee087c62f494f8c463122008c011010901ae035804f21fd23ae21385e086bb0d744a744a5894a1c4c475846e870b10041c283fc98f7547c56285bd181931c633286630cbe31c414f84050a62179263bd3df0b06319e14f85e498cb0fbc6aa4c63869615aa62fc5730a491bb617086ec98a3170c6134c4f890a04e2626d3472141311614e82a50a6e0fdc2db4c3982de021407991528497092c2f04a0981e219f248fc91f15ee16045044c358c5215dc31e4bf1a1aa45141269108978315eca0f8c2a96a3) (ReplayFast.packedGroup 6 0x447427c90c514fa0d4c31591c09d930d2ca9a91249d8f459c8b883a123013a1e3a28e869d87180c6314ebd965e16fc53b49c7897a271a75dc4b5097a274a75cc4bb16913aae25d8aaa9cf751ec13494b69ce712fc4d34ca999522df239dc43b09b21cea4eec11719bd271625d84bd13891e365f1943913b908260f0887283ab121423784850f1a30da0c0c56f166104f60c0813d03a905c60b882090ada463c0358b310aee283a0b8c171226e39cc657820896a3134c1b586fb0bca2d5c283842e923f12ec5c0425589a24b92104c255041205c42b684d3089f4014a7186fa84ab113c5a881710ada0952227ce7304122d442b684cb23ca4e3c2ee84270842170c2558e7b089d095612a90ec84132d440b8856d0bca4e3c2ee84210b86247c104445b80ae116a48fc4d306d62d5c1ff444f82e215b4227891e96a32d4475594f902e13aae0b891371d553ade31092269d5739cc0108b511d5605c42b693c50bca170c2e98d4503be0c7c2598e7b0caa060c333832d1bee389c2758d4a9cf7189c91f87a3239e12ec73d41e7817602fc0f385ca9d5705c489b891e96cb12ec25e8994950b2d9454085bb15092d962de85bf16c91c8e39194631739385ea4294aa996f121485a4c99aa322aac2de8be2916f10cc45b4b5182e244dc48f8b510afa01ac25e899a96a301ac25e8954923f49645a885bd123d2d460358a810afa27a250ec36921da481465b491f80d62d942be8a1c82e305c464c8e1682e33aac5a88171123d3ab625f811d26913aae31d80c91c2f05c40da4b5182e201ac2c085751435247e48f94e71c2e50545a84c259d364b0226fc4df184a3bbc1d68efc859b456c77283ab22d505c62b68eab0ad205c40358a130b022cda0b8c2cd1d564f7c106948b06a618ec0648ead0b02385c3138e3102e21e942f8925b05ce2b7a756c4bb0c4e38c40b887a50be2496c17389fc859b01ac1668caf166e15b475593df291617742e182cd041a0d4c31d80c900d6385c75642cd859a16040358a12840316f410042cd995e0b32756c6171d5a3ada166c58100d63aac31d80c929160d4c1664eb7801a11c44cf4ead9d6e16f47568eb794c611c44b44ead84d24c742f68e00859b28744f489550b7a12fc166811d13f53aae0358d550b0201ac508857b14313aa60ae816306593a0e1b985389c9b18ac3148b0c9c8f0d9490d4a39a62a28e2719c0a50801071e02b805b038d078e0f181c69c3b140c9f5833f2981381625d84bd130536f61b9921a9aaf473c6134d33a85213346994cb7a42a0f3a51cc24505660a9a504c5050df5231e5e485bd15411b9e1d583a71cc91ad67cb8f0f206e231c83a43618612050417e41719c8e115a035c17106c201aa22dc0af16ae116a227c6fb0c02181c306836b1a0a134c89b8621231e17749c78fc1084a404a1b0c6fb0c0215b41b584d300420d8422783d7002232fa227c6fb0a0e15b426991370042113c7cc816b202636f42ee444f8df61424283913706d604fc0aa803505ff404c02b890d07fd0956a2f85dc83ff10bc0e4d45b07fd05d629c83651aad05c62b68a090dce18ec03580c91472326412a837702e228242978e310f4a1d14184836506a6122c31080210ada1ad40e4813f05ee00d40ff9155045210c422780f705fe385c22b8175175d0bfe2c085751455072631d806b019228e464c825506ee05c450482ff061200841b28d59091605bc6d192f703921aa63018306839305c4184863b00d6032451c8c9904aa0ddc17f848b02de368c71887a3239e00841b28d590ada32dc7b88035022a1aa40e4926b253932de97785e4941305c4184802100d609541b283771ab218ec64c848b147203242b685351aae3784306813f05fe0454354816f010a03cc22d46a98ada07247ae8e1d08b50bfe31d8e310f4a1d149398353091615b408b815f120e385c22f8a310aee2eb20bad2590b7a2a620b8c02100d609541b283771ab228e4939863b1932122c064856d141214bc17f8171027e00d46448229196e1b9c31d848b0ada05dc6d1923511fe241c5198a3112b238cc4ff4171804235645048171193215b43548f711c0a1b9c0ba4e059b46091417e4a09804215b429a8d570c0204fc18042ff8ada0bfc373c6e10bc90bfe31d806b019209541bb802106ca32bc64c848b0d5205c42b6822d196e28e46ac927302ee0bfc30189070dce4614741891882e305cc504817084ab28e4035856d24360e3c28386010c1e181c3068539041a341431d8c990916189c0648621004209546c7813f06020c247028e4d010a03ac05f842e9c9b0c041848e4c9c0b045c0af8ec9259e2b7a12aca3900d615b490d838f0c02183c303860d1a0a14e431d8c990916189c064862100b6015c028822b1d92381412a8e4d029e050475484dd127e1392754ce170c76122c7418919225a3c3c8cf8f971bae22ac67a4e83898635242564e4d82de368c726830684ab014402d856d04aa05dc0a08da303d648d422d4e058ada14e490d8509061200b489a93090bbd3266010856d18970d9c1b98cb924362ace2848c36947318dc31d806b29160dcc24593df0ada140c1b294c100221ad4310805f0042090401a8107147203248e28ab3178b02fc06781ea956701aca4593df00be0d9401086370ada140ca6082411ab218ec1b9848b0022188464f920b18aa))) (q (ReplayFast.packedGroup 6 0xc74a1c8b4d0722253c7998b5ea09b087c4b150499e36267a823cf1b208e23643d28619289e145454250479e3623643d287710a2a1a7c485800d223a25e281cc0ab06da3aca2b2d0b30aca4ea24ccc4bd133140ae25a84bd12e5266625a89989e373c6c18e902b0ca6253c81c82cf11b21e8c8e7901f207541163d191cf203d40ee5a39439133140e618e902b059e23643d191cf203e2b52815c8d30bf617e48184f1b91b21e9430c851520561cc481c8f1b105540e646c87a50ee2261c7028445206238b42ac502b8b7e40aa81bc445206343748fb85c32aa940ae31389e90586298a814c4d5139540961ec93a89f630474176851f1e8d3dd628582f09d03280c5358e6f16191e7616c80f88a1f143c3ce46db8c463ec2288c5111ee9111e22386da83c753440f14c458a0a311207cc4bf01f12b1e32a8e8080474e1401141e983d20cc2251c4a3158d37466298dd104b235d243bcdd30b8621da80fd4372165179e2f3863e9a4b1ba4692456f8ade286a763d2ad0019003e0f2800e89bf137c0b58ec68acb170c2b25019986e337a809c4331a153d0621d8d0a824f1834093881e98c7171427e8f40825f132400d812f2aad19d626486748fb3041c644479d85be1e7213cc6370fb209dc609827901a2318a475c8eb09c9402e26e918522da45f477383a912313d9626286551d6d3d3608e934b1e9a18f2145c28b1ec92616584817b130918169a7860483972cac5938387166105ce0bb817303960512804c3c70915401e81580c8a0074c5476950018ada37840b84d1f8ca6347a7fec4bb13dd34de2858d36802b0cec00a87de9fcb162c2f14fe184ce3ad61ec8cd88b0f161c75a4fd784363e5a68ac1170b55292e21a8a4a8b5734542d544b7896e12e425f8a409fab05ec8234fd18ada34140b84fc7897a27921a1c3430a6d3ea6317862d17e930365eb8be9070e2ec2279cfa918190d0e1a184f29c5b13d47164c7787b631dc01a4f0b9e16392a7e0c62b0c522fd22f3c5e71f2d3c2e3068fe09d3b3c2c1fe4e6b84ce1a0270ace151cd5338674e9001075e338245ac36911693efe1f484289f7326445948b2b0d0e2cd2620c929188216c27d8c4c725593d4e7a98e589f574b742ee4115830e04527d4c26915893e9e32a92429f4b144463bc2f91ee91d8e3b183b328263c02406cc77101a46641d391929f2f18649c54f95872e4f3c49480d102113e4eaa485b09f0713545ff4f7987d6130c3ff80349eeb0fb42db44ada9ae12b27b9c65d211210127b5c5bd0c7d3d4e7a98f909ebf0acc9e44f5da1620ea48554f5b92524f3c8fd4f57a8423f9c1d28fee9cc339847324f1180620dea76cced922a60ea48a74cc7998e3d5c1d683af1e213d5e78383b1237537ce2e6903d1be61382692c5cd1a493d5628485369ea70ea47c24f518dd24b748fd4f499226153421f4ec59d8a3afa29fd309065514f629e853f0a8245ca29ed1030a7a443a7a1c6e910093cd64fc8e1f13e13b3648c8ecc9def138421f85949deb45b4a0c8ee69d8b440c1d491069d6b1ba42a791fa862b3bdc18a8f00998f46848cc83b31de9331666294051d6a094c8654cc5a1fa331c85e48879d6a43941d490e08dfb01741bd42c59d8a445c1d4911a80f3038412982c50dfa01e22d2c5a512151a8e01d80390001137e26f8cc48d431a9c35083a10d450b361668f42900b221c79a88051dc93d0e7759181075245c27a0c2691c013cde317906a90c316144304f35a8360e8476f4f3382f622b2798cea722223a922d5ce5d113e0dcc26385ab080a015c00b9423015e02fca069222896f257c25b895a9ce739cc5be4f2f87d63562784c6290c562e3276ac18500693b2e315863e96672ccc7848ecb1daa3cb625d8b289dab05c446c87a524b60dcc76a8ed7041a12f425a897d13323cae4ee90ba9daf227c72e9233024a04b46c74ed586e604ac72e8cdf041a12d460b8ad49d973b54784865902e223643d287a31d9612ec76b4ecb965e3b2c5664ed59e1205c446c87a50efe1dc432c8b2f097a13e47d090c51daa2642784cf2f02e22364a6987a50f461d1478485bd1e5e3cac53d8a6314fa10cc90c862b06a6522c7968a829e132b345948b2b287210cc78489909e5f3cac0b888d90f4a496c3d18373098e2b34a6791d129162cc4796c4fd1a153cae0b894d30b762cba4e3c4bb138d3ca63f982ae88bb17b422e4f279cba0dcca11822b002d3c9627c92d51daa242a791c29b07fd3c8631d8ef99df2032278fc4bb14d13be637d84d30a12401477c822c9e3b1fcc6a182ae9e3712f434f4f19897a260278ac89f284639a481f4f0b921a0f42654d52f19513c2605686be9e0708a429b4efd873e1a1277cd1cb0191134e2c784d2824f04bc0938d8e91f3094c47c4ef19a360d3caa74eef897a534a76ed4751192086c5324edb84d217148914ed795a22d2488e8a7a9dab08341a98ec883ef10cc0fb4ed18b7a513a723c399069211b2685c61d23cd2f2e1908d0a836b06d45e543b58c5e0ed223dc02b08f5158606f85609a13143c68443eb89860faa062c0bf0189388e2838e469957022c6554b17888e2c5a417c4b5105d35f630e91c08d7f12ec71142c38afa0b0a07fc0ff0d7d1e1670b87848fa316143e8447b803a11ea2acc4c30ab11b7e07286de8e6b227c39a40c5818a35f2765c7710c2e) (q (ReplayFast.packedGroup 6 0x45b2820c5ad0bb13eb65bd8b87174621a45c84f4b86de049c90d4c6998d241046348f4b1f590c5618a919aa053134481441759ee200d41158174862b0c541d483af23293c0e2848f0286f318341bc8d3ea0e3195426192748f9313543e44aeb9b4e363a559c3ef2279015e057801b00ae05d21a4ccdd121a0e641a484aa809b2434939804c85ff163c310913706d6134c37d8e231b4e183430386011b1e2bac17f41378b1e4d5c09b8367156541be76b837300461012835c5c50b7a487a82ac4c307de52425fbcab50b7a2fda700c4fd1c01414631b948b0b064f7c70e805f11c91f26317946b0f9241aa823c11d208d413e3b98c7aa08f24e491d90a098c716f4631479d95622ae43ce897a905f0d4c41747638ec646c2810c5c31faf141486e4fc9871e49cc90d47a789961e9a7cfc36506ee35622b7c34f080107e60fc856e9eeb10ec8ef48e384fe17723b9c2d90c5e12f40bd843b25923c5c2e1875b0ebe1dcc38c84f511c527964f2811d17d53d5e5f4811d13c53d0e9788e9c9e370d4c7594efd897a259276ec4bb17d53b0608e8a489d7b2ac408e897a913b18dc27087e111390ac62df82b09d2b087c10d8a669d1712d4a9248d186422342730c21f274536ee6dd93b69c5f52745384e258976288a4fbc00d043e27da707c4bb1c4a086c7074e259ffa087c78f4e219d2a525c10d8a6c9c1f088450049f7801a08844fb45d58c6a187c2ea82fc9bef05ec58c4dc19eae3982084c0d304fe41fc0844db9817e0fa41c240a986da02a47594203863e080a6d2c35510d135e625d8b069a4316fc6904d6d88663b02692ce8b184d34861108f9690d318b44344d1f8866135492a44ad898212b2641c48724a131de26383fc986347dc86e80f712023a4c0e88c5e895b111425645d1827e320a0c1d0dd120247dc2e785d103063a4c42d487b896a21ea3fac6190fe929de0ca88ae85630884158468f89761a3a158c6190561128e25d84a29293349481e47f18a2a3b723f3c6531ee90c0e3f9830301091e6e31b8d5909520c041208e248d5b1fcc202412f841a045c5e540a7814e04ba2b7d13526121782288c27f1ba5126e06680cf0bb10f96263851106c60fb414d8402812b02543f8420b827a082c0c08b330ca614541f280ad06424fd4356938887cb00948f4420b8ade14541f28d55027a2ccc31d831109363e941f78ff7207a1fcc2ca820a87cb0604a7c879b027a23643d28b330a16173486e83e48f3704f459988d90f4a1dc424d851524420d4c5988ebd1f3d126e09e85151d7a29dca69911d09350f9609e85151d7a0f92356c4cb01524082137c26f06e119d67a1804c8b9718341ed81851201138e1f68034894712d45bf449b896a2b52204c16902c623d21f2d04728f64474a80413d8ade04f21aec4471ad90ac63cb93b11f2d0a3e94c926c84173e54166413d827a060418f894f23ca02d4095867507ee0c920f3cd3f1a3d038607480e11dc904f60c081e510e606040f391e30279079e0f28180827b060418f84cb06ba04f40f380cd04ee033c105828f0a2a08bc00782b107ca176c24d8567182a00cc14c940d0cce01346a98e2f1b823884707839501ce023420480691df9126e2659215016a01343338345077638f21f2c18109960d7428a93c507ca3054019940d06f60ff21f2c56307ca15aa1aec5ff21090ac60c0831f27fe25240c18ea91a420c5c6dc41e7830204f410585150fce079c18f828f23ca132c31d832d001e172c2e985dd278a1e6c6aa82b107ca0d7460a802f006649b41bd8df706690d761ae941c87cb4854618804c86bb17fc05a841d0ad50ac61f38ff71b4a24d424581ad02dd082e0c0813d09960c7c31d851505620cb49ff831f051e08bc0c9800f1cae082c1f28948841708bc3f3800f0b96427472b820a8563189c31e87a50ee20d747e482b08417479426583e7041612ac2ca80c486bb242c006911d09450ac63ac87450302285c24d8a12841747941f38da527fe0d740c285fd041600d2147c1292a1d08ee271933727f904f60c091e31c96079c09e800f05960a3c11d8d790b610a3e0c091e3027a392c0f391e51fae074448084dc83bf37a469d84e91bc504f60c091e31c96079c00781df0302478c356800f12220af405480991c96079c28a822f09960c7c95685fd23ca0cb47eb813d18ee082c133818109963c346fb828f02f223643d293451b950a3e46c87a50ee247dc28a8181099637dc0bc828f04be0ac46e18e80851f1d1437885151aaa3c6c2df828e9faf478c725827f27fa172a356c18123c6392c0f384cb063e4ab400789110d5a077e0ef827f27fa3512356c515045e060418f81930d5a0cb41f2c15f1d5235d46cd8d4b18a600f41f24fb980664232612c3ef184939a62df8fd6927305ec49c4af9863a38ca2bec17b1d31075626384851cd207520c0caf90af614546aa857d1666097c2be818115f32be42be899111b21e943ac8b2d1e2e2caa57cc57d1666130c3ff83ef0c4e18f43d293451f72111457c890102f20744749827f0b6a099c6e58acc9f7315f431d8b3324420d4c7dc4f1b94d253fc536457d9e3615be0b8857d0ada39fc2b74e3389860fbc46985fb0bf212ac6d290dd03a238cc13f5049930e411e30c87309e37236478d9047063a21dc3d54f33863a21de16788769e373c6c0069049208e) (ReplayFast.packedGroup 6 0xa3e14787291da90dc61b8884d8b1a3be23eec0ad03750dc63ee82cf06e11f76aa087dd057246223fac32125591d2e82987030eae1c3c6d88fe11b951ce617383d929311bd62229054833b06745d146a1898e41ba34bc65509864d7a340c58f231d16e606485a58b1e3d2a22ec2cf001d0efe18e86da83fb1d2c22e419d96d6104c0ce41c9899e12d43db928f0eba075ca93419d833a194c59181c9063a07f4603894f17d23d5c2dc41fd839206744a58af883932c8c0e48c0b033a278c56495330b7e07f413387e120fa05e40bd8c071202180c308915083fb06741df8c0705ea1a0407b83ef1a92183c30081fd0b690efe4f184b926c907260ce89e3164612f45fe89e303920d4c1b981a717d107264f180cb017208346038c1702f610ec381907d0eae099c75a849e833b278c5918c0f033a4534564419d8b7a09a40ce821714bd06769b2907d182e06741df40578b1e0dac5a88057039115068e494b30769125e59a848f84162cba15dc55105764bda03fcba915e604744db4075934204745a74013aa360272002c4190a8a01fc03a8013000a4b141c54143891e050a248d0a71d4a0ea4857448f891e0eac1d38ea2891f42941d98e9e8797123426e43199d7a29d218bc22f1af608b618b8ff2838f071c1164317862e3faca518a74862f29747f58ac48487007c4648243016a1954329801f006200cc90a834f0d41090e00f88c900660c642b682430bee195430385ff0ca6123c1e586a50e7219a490a86f5164e0c5c2b38541059e22b41348aa0891f513418c4243982a4dbc1214319913a007c46486550ca600c4019884d1c1a123c2c482470bee2cf45088b41167e16ec2e2862d0db2176c9bc8fb70d2e49bc334824d09220c643fa85a5092e2cea464c7f3010a02fc7b9484d8caa23245e180c9137e05ec42648c98bfe1634324848f02d6192a44ec653003e18ec6aa81710192213431d8d55019222740bd8992913b195459d484d8ff2181c3298d831a52174404285832795200e2438a308fe3312c59b4707a46636f4106856d22f115a628185850c6653046d980d10576482c88a45638e8a496c7d782c3897e3ec2061caf114660b0c54d8b7101862ed42b18bb7042e305c38687af16721ec461a8bba858715a45dd82c301862ed45198563176e30d43d2925b0aee26d48bc8d9320a6083408b8e5d174d15a65b880c3176a16348c742c381862ed45b880c90f622ce212ec5bd04d21c1c9a640c38ac6030c5b8825d17760b0c519425d84ba087c519425d8fe20b642b180c3176e13dc30e8c170e121c0c3ba877d0ad22a6c519857312162ee4329907104ba2ecc21a8ba68ad3158c2b48bb68fe3158c5db831d1536088460b87090eea15a67378a328ac71fc42b48bb50ac6170c2e68bb910062eec3138171109a18f410687a50efe448c13381bf16e11fc659c87f11465213e035911c8fe32a6c5788569176a16fc86091d3177515a62c18af1167218dc281862111ce1fc454d85351ee2486c11583530ad23e7c5d38c9f1766384408b811d136a23d40f28b708fe32ce413e9050872b18dc2818e230ad2486c1bb94c111ca0e522b1c563207a138437487f10b06522462a89128fe31fc42b1850b207a1ba486f45638ac628ca426cbb909f216ec426456395e2158c5da8bb909f216ec10f884d10062eea426c1711f41200e8e98b388ac72ce431b85030b064f7c2b1820d046e178ca1982bd177605c463a47f194662eec6fa8bb48fcf186430e8af48d4703c469e46418d4601ea0a1cf5d1d4d04560a181148ba74b6c2ef45d18b1e174429b8d430bc1174637085e08ad701a4047841125d914363a0841686c71fc44648ae7042e2a421aecaab28b22c02053cee300df029c13c863700dd0bc6415864084f304f4599406f814e188c0378655088a1ee49a18e2916660d7413c82f086bb01bc9a180a70f722ccc2228e290c1e143442785d080df14ec037860d09ea0d74427832506a60d8c5e5820d280e23621b1c0a706c616fc93f4363a7f6431429294b900190d76264901126d60d4c190884d0fce377a13cc363292501be13c80a704160d7403780b486bb132493d82791c521454053820b1006188c30982f105ae0b8458b8ef1022e23643d2877124b60ba40068e451216534c25a8e2080df132493d8e2910060d74037856b0aa2178432f949307ee350c53983508ad7123c0b58dee80df485440184c924f615ac2e9940d006201ba43dce951921200e31180331266090405a940d242a174c2b54279814e132431185150c121844a4f927b041634fc120850f21da09e2287c34d24f109e6a4f84c924f634fc30486232a9e09e4117850e8fcf21ec88e90c11005029e053820a8a2718dc4a440a78a16392c2e6903d09c243741f6889d014e1f84289858b2125144e3118e290fcd029e28586530a26029a44ed03d07da142c2e690dd1c96194c44e8d09014f0c840538e8ca127180c69b4ee380d6082a742cee31dd21254742509182e2534a846d3cf0bb9422e25d8b4ea1130d4c9104f278b0637ca1f2c229098e0f9461b8f26a10f1ba493983fca10b176c48b42e385c6482a840c61d286941e63d287a30eb2473c2b250778a9e4b7220bc3a127410e2695e92a708f2105c1c44f118912537a66ac0b507b2072c37a4c6980363c423d4ccd518d20ea43d450758732)))) (q (q (ReplayFast.packedGroup 6 0x58475f80192202441c0d99101220e4ac4349874101be4e8488186e901650066884820702ba420c0a5901502c23afc06f80212206441c762840b0ac211e488580190dfa0d0426e9105091a080c3ef401989161634a198019084e21849c7402180ba081c6c58d8d068a008469c92730a06041c31993e48043081c02e833f068a0184015802900424f542c1910c80c3048c02e833f006a4424103805d068a064c082904b1cea05840a5815d22163afc80a908301fe01843c39273091618cc70e40618d36037c031808b217211ec49680611ece443c1fb841b19a10416103805d068a024c0828d8f1912132c0d688fa840f4424242910708d644040d9845102c23afc01f92b10d161c7c681835922060ce4374910483670ebc0b08ebe8153037464e809c813f054480a40399d26442c01c844f210500e605480bf017602f46a380f51ece43e401c827d050243c41038272807306cc34c80bb017a02fc6a38f6701e23afc01c80d5013d06ce05d80bd017e351c7b380f103663afa227c4e9220d02a674980a885f3143434940b391de4412054d107017e02ec05e8d8b1b1a442c20684e9210644240788d4701ea3afc7b390f905f2440c05483c120ee0e6c7619202815302a488380d5253e02ca17cd10b05f2441405d80bd017e441c27490831a8e3d9c04480f11d7e018c07a90f90152113c13e8287050242e4878889b0d9a443a227c0bb017a02fc88384e92106351c7b380f11d7e103405480d5193a1e4217cd10709d2420c07a90f9017602f405f8d471ece03c475f840d01520cec17c87910d321a54974871d0e4e133c1ef42f9a20e02a406a80bd04fa0a1c14090b921e237142cb8c6e84071c7492b41b381521a3458740b3964a2c12054d109220e02fc0d980a9221a0eb405940a983660e7c83b81b3017e443c05480b39b424402054c0a92216441c1d780b31d7d02a6883840f03660e7c06a8e750dd2440488283af011e3afc0b380eb02aa420c7b39015015201949c141b39d8a440c07990f900d2441c20580f1210603ac7b3808901521b7c34a40b381e213a484140a99a3a05847e240a399963324333406d814601b479640a3894602a40519444815302a403584528153080c13e80b30152060e064844f09a502a60548453040644740c140a980da247a051c0b30366108417c80a309b601b425d8b84814706cc059842109661ffc101827d1f4a0fbc0c2903d0b2a02a47fb85a11ab20f6c05187e121ba09fc61881410d51136e036820308a6189ca34891e88a701b422944218b1e03220d9c56d0c3e16242c6859103660be60368e24836701b410180b30cb2108448f91b505b215743848a0b06a61dd41ce8e6f03660be2251c06d094506ce4698eb3013206cc735898c83071084036c06d01660c7c101827d0306136c7d3822f0b220c246b24591840609f470784bb06b9060e0c1813d016601b432a831f10663ae226dc0b300da19542598eb68307060c26d8d78830712cc059806d0caa3adc0c186d909b702cc03683718caa34d20c1c4b301660c7c036865518c2080c11091e323ca060c2b68d9518623b720c1c4b300da02cc8f291e3030612cc059831f00da19546308fa7040609f476e826909b6177c84e837089b7080c13e8edd04d2304c1b8c22f1ab90be625d8be685e30a349b386f280db3a2ca80820304fa085c17c822f05e201b48bc806d01661c040b842f1840609f417c822f01660c7c2598d2318c20bc48308e7b200a232433442f9aa02080c10b80b3063e09f4259837100da348c6308e7b1abe0be413b80d105310dc6a808203042e1cb4a81900122f10bc62c88c288407136c101806d05e202cc2e383710e5a540a101c0b30bee0bc42e384b30ffe0c2418f820306560b1c1f3954e8bef136c17885f7027a422a2fbc2f10166171c1b88eb88b8f51ec32a80b309b61a3c17884b31ffa3c7ca3f8eb71d55136e26d82f10c3e02cc18f85c689b70bc42599275016a0b3c0f9903520fe0c2c121940e838b0714133921285e3136c22984db1d4217dc05980ad0d4a0c8425982f1041a4fd4012882d0e5b196439642f18cb220aca8088d923aa0bc2396d50121823a2a394c11729c10bc632c85291e360bc236cc4bb17c91a9622980b3096605c425180ad07de1002347c4bb156106160c2844d120117de05981dd123d136e30f84db0b8e02cc2598c8f0caa128a2e3c0b31f4e51ea26dc0b306423a82059c0b316c90cf625986591a66235a059c9c10b8e51f432a84b3067a318405984db1c09171e4e0865509660cf49af44dba8fe220a19ec5c7067a0c7426d888305b21a3c4e294c50e121c343ba87af1cde30d4a3e87b10165171e19e831d09b61a3c2e3947d0e5a02cc0359179042e220a2e3c2d90d1e2704110884f182e02cc38494170eea220c2b6884714160d4c91089c689b70c7c702442189762b8200ac069011e0052147c28f1c461954329945d01690a3e32e828f084214c495244218ca60a3c7b1865f0caa181c13e853706d63c742e385f700ce30b426d86a50086431c35388370db10a3e303865f051e3b3c156428f8cba14c420281dd0c0e0a3c6498d82851f1bec3f941dd8c420c8405681dd23d21e9c0678f7283bb550405684cb06420774802939924f61ca40e28bcb04520a3c21094331df11ca668d8365099649ec091884d02e9) (q (ReplayFast.packedGroup 6 0x474423544a3947a27fc46c87a3239e1e943bf87710c4e44744f6831d059e136c51d85bb1e4a128a26dc81b1c66407c51a44a39b922562235cc171a16083491b442181f211ac2b6858d08422d0c4c988d928721e943d18b3724b61d648e78ed7041a14b429882e705da3cac2f88117167615942d5446b81f22c9c44b846b168603244c994390fe111ae18794cd0c96030c59b806d0c02476c743921a81f32bd4235861f01f22cf45ba831f0616128c60b870b0ed2136c1178d672a11136e92693ff03ae4b1c5de40f981f22dd2239c1f3045d03e6235847305b22cf464189b9175603e4061447388e6128c10682cf037606fc51b87f312260c3c76944a3841a505c1858a370b12085c54f847f859e06ec0df87f3200511ae23588ed11e22f1c706862700d618f43d6876908fe26e406194bd09aa242493b913328f111fe5e38e0d00d645e41068b750fba11ce2518a9e88d72dd4259846b063a11cc6308655096a2ef2239c46b0cb211cc5e3446b953e11fc23544a39b2e28da23fcb3d153e0c2c51b822f042e359c23f9253175511fe25f8d35137111ce59e831d15ea189c035863f0c7a45e46c987a5041a045c9a280a913722da425c8daa88d72f1c706806b29ee45e215ac2b51bc1118629883fb0375114e6d686dd037d113e036879680e3162403893de8837187c8f444178b1239fa20ac42118520322146c701001906b62228cdf1d6615640d6890081b7088427c85bd05b209a460b907d2a461c24024839d0f06263414685a70b52036c0cc841525e905d67118174881f01ac46c43db9fbe191c7fc43c9841a3b5a1ddc5850dd6522c3e883bb067e15a444c43b786aa0eda1c5c79d14e90e26116936486b314149ab434b898e111c1cc91ab09ba11146188e430b9630921a2d1310a690cee2de909080eb01d456e42f9866a05a4402429f853e0b6e147935e857f05ec3a542b58ba610fa140c863211d09ce1b983690b29081e06780bb019a073460c86ba840718b483541c5849e33320d9cfcd13f627a41108a18830b08b46b2417f845a43620aec4bf1e99048e31784d50866186c9db8cfb0f7a1edc90f80e70eaa103c085847e823f10d483c410782e24b52082c445030a40dc71483da815f1014057932718ed03fe9bf843e81fb18d492340d78c1a14bc23940b3a68a02a62658321015a07141a5407b9dc23bb2038ce230ad101062c1918e80730ef493940299406086c5354021817a0ad49d64007800e3afc014839f00323f1401d910701c601ec3498741004202ca014d107004244140149101000e3afc95886890d161c7401c881d09a2442a014c029067e482ca5f910f0052108c336910a805300a4003c00700e2420a014cebf1d8a00647e2803b004244148818411220e038c7364007889e44248858029000e02a402080d71d89037673c86df0df1035e3f98f668153442c01091050052440c208833b01521cf488380e711dd02a69de8021220a0f2c1ef4039a77a0f2c40e400781520e7c01091050052440c19d841100d200647e2803907920f1c8838ebf221a039c01d807b000e1a24953838b0a7a326c8788c5f03a2412c0ca8946815344040149103220e039c05483cd1d7e02c617c92b0815344040109105220e039c1cf9103221a02a482581d1082e1cfc39e92e9277a0afc40e853d091a4cda054c021220a441c07380191f8a362420b819501fa012419d8069011e1cfc39e92e90d5e1c8433b86bd0e4e0afc08f835b05b613ec0bf843b0c62146c27591dc8053075c01091051cea440488380e700520e7c1e18ebf0e4a4ac204fce5109b900a6211920b003239d401083ff162e122c1fe84c3241e3c42010d107013e420c05480212206027c841910900323f143748029073e0f0c8258ebf07961f6a014c1d10051008604f9083220e008488080b12096022c1d0840b00d20fca058c0b101ae074436b40d7a20e027c07f40b1a20e027c841841f0151027e01091012212441c0388ebf01c6027c05891030dd20f048868151261e4052058c021220201c475f92b10d261d040718021082e440204fc0191f8a03ec04f407182ce4422010d10900323f141fb8f6701ae440c883802101ba067c0cc90832096059c75f8ec50c821a240a89015071202c4885404180323f140cf8021a212008488380990082440c03881671cea03fe84180a989d2442a038c3c30dd20ffa020d10700323f14020840b00e244041d080a880e3008401c83c91025008600c8fc500823afc038802081af0eec3744071a20e3afc67a91011b1636341cf8ec50766443493985530a96162419f848b08c201c430940819f9e4b34359406181ca076a02ec0fb18b9011e2f286e10a6900a621186d680472e342b98b8a80432c3c06b87ba80334424883801902ba05840a590831d7e405401091030776440495886890e3a13a488580290046412a014c4231a560744646910480471f04958402182ba420c0a5901502c23afc031910701ce00641cf840b0ac211e48858021078e00a4825808b25da001e886837d1d7e3634974868d161e01ec0408f67000e23fc48b87930a7a0ad401140299d7e00641cf8d2b220a15ac3468b0f01023d9c47f8917035a2d5a010c14b202a0574841910702c23afc2b08479221644049588689257a307482580471a560ff200cd109003205748414019a212) (ReplayFast.packedGroup 6 0x151419e81cf0739043646890c70c3e12b42a292250fae0694329810c8a8b0dfc056808b01123d3a256c8d122920c84460439d918602243368f8908f23cfa1bfc8d109b90dc626281c303ea0734256433d9ede3e742a28f86834b452490b926c831306240d2888d125e022c0478e990ebe1c6473e41a5834a21e400c8487120a122447489150f661c5c73e41a58032121c244830f034a1d7c38c8e7d034a1d6c3a9874710ea21ac437843b099e30ac48d888110c21b120d2c08b011e36c48e489028313069419e90710c3e4ffc26183ef070a02ec4938188867b0dc432a833d06fe0e7425984bd24ea1e143f2439d811e02341ce8f3b00190e76045808d2a990dfe19e858d0f62022c046829f00da553442f433d867a0064045808920e2391470b8e7d0e2e1b24602848719310cf6838858d067a16f40068e7d268a476c490433d8b1a20e473e934523b6212a0d2c655034a1ff4262888d067a253473e87150f064afc75b893c867b0cf449e888d0112023473e8715073a263428d8858867b06947b287fc834b223425e808b011218741bf88590bce196c54a86cb0dee243c0d2833d13b9179e42c84bd032616f42df894d127a0fbc17f80b9124a40f447e835306e61b14434890e86ff0dfc1c8890e86ff022c0448c050d821c3c73e433d811202344c683731279086e46c87a30e9e52f41da853d2aba04161bf8736814f029c082813d081e1e943b8806b0d66086c2df833d088a179c0d68e2d2061179e09e840f0f4a1dc4427827d0a2a179a19ec105027a213c053840f0f4a16fc82440a7820a04f403586270b7e18fc19e8105027a213c359831f098e103c3d2877f0c463b1c25a8edb014e2c5219ec1050f721aca082c6b30d9a082c035884f081e1e943d1877f239e1abc43384b515ca0414222800d067a029c57446cd84360604427897e8d7b0d4c0d646b380da1abe2df92588bcf1a7c2ef421b8326060403585bf223a179c10d806b097a3b2c50145e78326060403585bf097a179a344d387055d138e04b84e2838b08d467f407b838a01ea312c4f70ae639a22ffccb11966199a1dbc47500a636a200cc30f00310dee10b821f031a2aaa1a5c4c71bf211ba199c631143501661bd8059055d0cc6195802916150cae10f86888563241c9398cc684b720046e941fb855e01440fd401984b600649288ad2803319442c9858d04b600641db856d199e0ac42758809140e0e1c27d81f312a613543e489e7097a00342df834b19f62802158c6510b1a096c00c856d24a213ec0f98ad709ee298c4be8fcd0b7e12f47cb425b83e619442c6822f24a206cc328858d0b26096c00c8ccf24a203e41998b5284b71934301825b065619442c6859300320edc2b68ccf24a207cc11783310562087c53c8a7d06670e1c26a90e119ba43a2198c56d03e60ac44f4425b8ca20cc42c9858d04b603e4667833284b7006427b8353076e19442b6825b199e19442c9833109d60cce9398ef48663350c351833082e7469449d91bc803319442c6864d0c0600641958625076e333c328925102e615b41588b62865712cc236806c82e7333c92881f3150500663128651199e00642c6822f02e62b044fa821f21a905ce66792511436189400c86510b1a08bc10b90d480330c7432685ff199e1944928861f06560ccc35786b302e641c48f484dd04aa34e47298019143505ce35986af0ca2164c328831d0666494463481728d67163432846af8c9a17fc6e740198032435c1278ee88c4b333c9288ad88667350c35183328657395c19543b78c9a045c3128ccf0ca249442c9858d0d5e2b4c56c89fb159e2b5c1c386bd15a21acc2198355097e115c1db87488d5f045c3268603194e1aba35ec64d0c06329a357c6510b1a15b466792510d7a2d2c5a4806d0d5d1af6328858d0b26193431285ff199e494408e861d1a6a25544ce89970d52264c21984f7070e0edc16c878a8d6719342ff92511a6a25f2357c5d303e629ea354cad7023a266a352c6371a6d1a3e2ca85cd1ded090e12182988d17083426940af898e111c2d58373025a42d40574689842e2ad232fca1d116a162c7a1459d8b56045c1e482ec85ff167417f4645888a337c1fb84b08c833fb477245f79da6191c3ea45df801a05c448545d79c463ee22e9c4f71a41172e53b88f28b8f3d1c08b8bcb041a4dda2d4c30b06a1169e7dc83988b4312fc2c8c11d03fb087c176825b03fa1c2a2b5c5bb212115861f7809f23ed15663b8821f0bdd154e1108e12816723648bc8d930f4a083408b80b28a0f18cc3228fc905990fce315863d0f5a1da493b94bd09aa17241f984ec875b14146de4071875a1f0c3b68070875b1634a2284870b1a135403691db0e8a284c90c835324361804283864b2a5a42340b584eb14364f8c1d6883c8a97341c1664115889a045229ec62b2651146e9968af88a1b41a4803429f913e312a001c5d70005071e3fc865f0cba0c140e38711053e08ca1a1c6210685137e26f880c89d713ac2358a2109f70c7ca1e44eb9442030c4ac89ff09d628c408e84bf102a206431784d51a1a1d0c3a291cf0eca19bc27784ed121244ca275c4eb08d6114440144eb88d6494450844db86a63ab2235c46b1441128e2dd8f2488d728f4235806b142111ae4ff8a3d0c4e23643d287a324b6128c07c80c912b250e451884c706e6))) (q (ReplayFast.packedGroup 6 0x234c6918bef057e273a221cbd305de0f8c58681e90c3e087c4698d2317de08fc4e742ef961a2fec17784a7088639845fa444383d2084c22144a797f60f8c586861d11422ada221c31d051e4d7c5e98b0d03d2132c83889cf208e2fba177cb0d0966110c10b821f156e0bbc5fa444387c62c3456d8bf5097a12d44e78f6517dd0f8e16c8b0c83d32d540ce830903e62adc58681e901822d520f4c217149d066e11081e8827714742538b8708862e0c5118577104e066c2e280870c5a01b445e8b7d0fda375c073840302760f8c1cf837e87c7129c5c38b7d08862e0c5b7848b04360e1c5bf83e309860fbc84391a2894f288c26b8b81094e12b228ec4d516f9135e3b68b28895b2ca42568b850b76186403684431706288c57091ff011912b630c806d08862e0c51184ad10862a2a256c653095a2e1c30f91e9134a288c5708443170615cc27b8c170e121c0c3ba87570a4a0d4c5be8f1724422dfa256c40f0f4a496c60b8ae0894f087c570444388862e1420b8443170a17345708b87094e2e042c188630bc5129e6088a2288872b84036859708862e1c0b8909122f216ec10684a688872b842c484ad0886305a256cae1041a4f7c2d144a7a7be2e02221d25b23b62df2220c5731cc110e68fe85f10d3901c60388a14867b279c4a881a713dd018603086d3067910de9a19018883b1b8441a853884c7098c19a439592f205745574011a8560042177c28f2815004600880c1a6ba103a008c55b0b06004489b863b091601ac1849186802318ec89b848b00d6160c8c391370c76122c03685030c6e103c3d6876900d614d41a283950bae38fc0ee822929821044179801105de05bc45881d70182325ca6a84ee8837103c95987a4882318843ec4009801233e21f9c00907e5037600480dc8217002408541238012048a0d8c0090361101e00486e28807002435543e180124a8a013c009004d0f7e004891c873b0024979437f80121a121adc0090ce10cf60048cd0867300249be42eb801219fa148c00925050a1e8b0853121a509ee8bc8a6684c7058c402423f823a3134175423987a6059c1e74213890e00620fdd4b31e2d07a62df852283b71fcc0fd41cfa25e53ac13d41a58eea023452c418b843e289a04ecbd913a604743cc408393ae50e45ee405d9a2a0bb2027ca412872257a022c5ad07fd004e0098161230d004e009808301e2426c07991470fe63dec7f18045124635cc34d86d300c101168a38f7b04fa0a1c99f937f21b1004e3f98f7b010a013c7f18013231601148b8805d0da2461c0b3909b124603640ed4045a30e02140278fe31026007c00e87f302ce248c0d2920a80271fcc40980850036013c0228013230e059c0de84cb03a249b42538402808b3f8c0e789228027021400f80450026482c8b84013810a204c8b3803700361fcc7bd8337039e426c06c809d20c607440c587cf091a45ec208801307bd02763f98f7b010a073c84d80d9006e461c0aa902710a602720e7c167230d01162119171008a460202ed2cb230e055402e9026808b00244099167066e01a4042804f1fc619f486c80370fe63dec02283a10d3213ac390918706b6055428e821301f619da0d2c40701a2459c7bd841d084a45ec8c08339008a1a5438e83e10b2e09ec66141898d12322a086cec11419036e16981e88153524430685b6811f002406d408d8ae64f4a045c61d05b2342c2f991dd0e06147c60b4089822e02a2005c8d90f46473c3d287590e8a002c043c4d70b92209a02bc06700c6098a005c00925da002c57f85650882110c33b400b8012115c21c843725450026086800b01120234004400b80ae002c0048c350d8a522c1b5808680af015c004808b1046370c41040878012189c207808680af002c004840f00ae002440586270016021e004863d186a15b40b88df30d89015e32a810d0012021c26180570112023609e88a28113002c207800880af20c42c786fb1d6e463c2828056801704343d2808f00164d140d2839104724d143788089011a06244c685bf100e0a420d2d3450472069473e886e834b002409e93450efe4afc0d2806b039e4ffc2fd85f9206200220e7c009027a073c3f284bf20be0c240f98838839f4d1473e400b8f4a1dfc9a28009039e08e495f81a5001604f211cce7d1101002e32992630db6002403593450de20224046831d031226342df800b29a5073e3ac93451cfa073a047c7a5047e188400487a5268a39f43d1874f0eb21b0c30b808b011e02243138e9910f24ffc3f284bd0346075c4398309107208e443a8ed109aa06946dc87c50ac108fe9a28e7d10bd073e045808f10de36c443c41a59cfa00320c4ce7d107104360d2810d119a0624432410d821a1fa443281dd1022085c41f41a58116023483e8864821b022c046886520fa0834432810d119a062610f8810821b219400494391dae22fa005c87909721f92004c00b0012062404580890fd2219473e87170d92301445f92531125002e0c488de8013062446f81890012022c046883f10ca41f410b88108013023c0868089015a00247c7837f0cda3e32004c0ad0112023c0868cab11a2073c79c837f1f1a230c23c8f811f16002424492dc80130224047800b001214ec2af8f691a2e08fa086c0ad021a02240468c7d083504361bf88d1015a0224863810d0c6a18cc362890d0dba) (q (ReplayFast.packedGroup 6 0x305c9b287030b7a473c5e68fd718a2030a0f5c9bf039e2a9407c94411762111426084bd2a41073e0e782cf16f5073e0e781d115f60b645e680f903d617920fbcb7b03e30b3c44241eb8ada139c23541d180822dea0e7c51b16f505ce70a86e702e507363c6800c835f05744bb8971123625b2009c16b002506ae2ef8ae682ff08bc0bf418f801a16f453141878c525394a28815d13390166a36805882ef004c166411580da534a087c2d9021e53142de8962821f0e544b8896f03ee25da062c6550c420c8c91e407180e21634a65830f0c961ec4062841d0032145408740718b1a51140628071208616341dd938f0b1a05dc24383bb0f8634141a98115165505de2c683bb0f863eac06280712086090c20e86490c02486c1a981770bd6241c3508115018505de06280710b1a0eec0d741739fde398c1d98ff4822b01b45938b2910d22cc2087c507084103162c685e480e3045428280010c02192c3e1810f0bca10740628f710a0614cc324876d02d2094403840c5822a14bc30385050c42183c30080c528660d3400085e505420ffa062c1150c0e188491e81150a0a183433280c50956045428185050002517ca194115800214d4633862111a604540ee8041000214d490d876d0f86011c0b9865d1c460fec1fa85e525b633643e181770c6642340c38907164d061e2838b2682ef14d4a1987c30c92192c20881690ad252fc24d929d13221ea45934173851e318209fc631202504560008dbc821f031431088d309b903160008c7127be03149c740d983a23502015c40f0f46473c6138ae28003036401580010a62043c149829b008a1782087c02b051e000429686210b6633642ed866707f20aaa06cc0010a6219941528404805703642c680410002083401581dd0a6208a4115858f0b0615b408784c307d610dc3ff8f790d5a3564036848b192e045485d8349027e39dc19a80c307e62bda08ac48b00da130c08b811502e6133425583e7238a368c6a3840482e7103c3d6876909de075c8e2410f81b2160c0208001041a00ac20787a524b6305c8e1845281b3160c2c6819d0082163c2b68b7b174a1f245c8402b8b1a010426b802b0082160c598402b80560004020820d0ada18a431e82fb0f4900ae0ee80010a6202e42c6820d16c22b7406c82d900550366000901707c900ae4d0823f169d00062c1810f01b23d540d581871a86163c06c80330b060e642c6810f1dae12b47aa81ab030e01042ed83530a1207b4017802b03ba15b428a8173055a19942008c890002033c5e283e702de05dc17b82f30289000613e818f059201b46a6953718da0734000819d03d223643d68b770f6604ea0c7cf9b235e3c4c8de83a90fed000673b818f1f863fe47338001007a20da0c7d1390b8a09ac00689e50dde1704a6941738b1e03640198583073216340878ed7095a3d540d581870082176c16483530a1200bc01581dd051e15b4310827d262a0a549af923d07ea073c26e818f0c7210a46a68c892aa213746368e7703d633bc48c82551ea6221c16281730086093c41b8f1283d7137403686b5145e288c16d94d50e6648c20c3c2af0552199413685e1275e100206cc10f01b251cc67140d98b1a043c76b858f095a160c3df806d008207742b6851504fa0d4c295836506ee49cc0d588a908c219942e881eb052a49ec200803505ee0f9c64b8d4d040e061c35d81d31cee07c4ab483110dda045c06c80c316f6237409d40d99ea6221c24882c5008603641278eff1e26106433541f189d63d4c4438491008607c41ee85ae85ef01b4a0691f9019e2f1494e82f7145e288c16d873309e2257217bccef1232095424884e902e50b6e5178a23149653820f5c10f035611842f041ab8b1e16340f5840107de06ac12585db052a3bda0f5c66507ea41cc157410f8b1e160c0878537071e3b5c0878f030b1e1fcc2c6858303d619942618a3909160cd4275891909ba33ba0f5cf030b1e1fcc147858d0b060b6c256833503d613aa16dc62119e107ae66291350bc1043e2c785230a3a1fcc052809103ba0a3c2c685830ada01041a98f9f0a560dcc1fd83f705b60a8c2f084ad24e6126c47581eb095e1514805862105ee043c1a1454580da05bc09d8ca90e523eb216dc3fb05b5148e147862101960fec62286668a3b163426dc04109af2ccc59a44ad9dae122a230c5db0e09114e035882709a22b92020d14d231e01046e9404f94b2013c5024041863a0b6c2308681059e01042c182b9192a1a04229858325ba0be443944a78fe606ea229c1f30d0213ac16780410b060ae498a831d0c4202d4439866702d205942308f2319890ae615c907f208101063408041059e178496e84a7059e1884340918f063a0aac14785e10082199c1fc8cd909364cdc0df853108a61fcc256442188422b3a256c2cf03e621cc0b482f91d99129e18e869688870b3c18e8621037e06ec147866707f63c0c0658f0487c7003453885bd0c764244444806d097a16e44c541e983d22e32177c70d00da196a0f4c2ef0ada07a4187864b0c02084c0368bd308862fd41f18b0d195e486c29a8353041a1cac4e78d23094e293a221c2ef03d25434061857f149d0bbe52782ef042607a2177c1e905de0f8c5868bd300da110c55b819b17ea1414691858d2436136c4e7444385de0c742218bf517a60c7458681e90c3e) (ReplayFast.packedGroup 6 0x2c2c08b811d1b0e27320e0c0f51eb103be0358f5881bf198c1848185058e078419640d9861237b2010c02103de198473f890d18b20ff2010c39f0cc2198c01081711bda38f40b483c30147058c0ab8d5318b6071405140218c42187c010802501a731ec06980d90c42009430f862301be2fe45888bd728822ae206fc62300da187c310802518f61854a7840d98c4601b430f861529e22742069c6210c3e0094116822f05a60b2c0f282771aba13cc68c81850612034c65181c101b224d46bb8cd71f0601940478a8681a7045c311806d0c3e188463d9080804331ac01080ef01a60d1c2178da10c42187c0128201045e037a100c0f51d263bca069c661080100866358e490bf217d40698021271d07de2fc939283df033c05f88e283b705c471e41d18c42187c24b40df845a35c2061cd4b1b3635d406f80c2830b188430f822f0309073e330830282f718840d94135804a049e30f83110c4208bc1b18d6481f3188430f8316818707bc1278d111a5d0236310822f036635d203fccd7046a328a037c16102ce1fcc113405d80de01fc929805c80df01bc03f91d300b901be04680f9024e01fc036806f175a2efc09a8aa10b7e030a09ac06f15ee411c4dd81f116ed049e02e807f061a017403881268187048c061412780de049c5bb951300b9049e09380f900ba544c02e806f15ee2eb4a2090711541049e07c806d00de0174093951315ed049e03f805d0c6a01bc30f95130c9626ec2b68fa703360c84550407f80ba01fc4368b2680ff2cfc037c05d00de049c316813500fe13f42e2817b20e22bcc04680f90fce16ec12b864f0f6a487c24983130ef905ee03f806f09d6023422080f880ff049c03f813500ba07cc1858b40826b01fc037805d00e203e4275857315be0174275807101f239845bc408b83ca493203fc05d024e194c0e78071063a0b3c93a81db026a394c10680f904fa14ec30f808b02f62bcc8f484c7136e01fc6b18ba908e20d5c59d830b0a7e001c7e988f91cbd05ee02e9071024d022e02e81cf024e194c93a82cf063a187c04591e9098e2604577817b086a0e341879260811701740388127039e194c93a80f90c32187c8f484c7011626cc3b980c2811713dc316806f086a022a0e7c135117613ac106805d00e203e427b862d0ca6049c30f91e91ca63ee456f8c170e121c0c3ba8d0b189210c41a98b2720aa18d45b988cf086a0c945b7413589d6017403880f90a76049c32981d1043e073c27b862d182e1c2438187751a1631242188353164e04d4261893f0ac1074656f81cf80ba01c400c9275063a0b3c0df81db262a17da09ac05d061a137448c90d6824f13ac04680f9024e299c0378624824f049c02e84eb04260174038805d003201bc07c822f043e15cc2e98a9908d204d43238d671f7a047469a896c826b017418790d8824f01bc544808d01f21894275408d80e20172037c08d00de12cc02e8a67024e49d432a82131c31049e56f808d80ba01c407c82d909d61964046821f280501be037805d00e203e42758e6f0ede1c6c02e807101f212cc30f8adf1db60034956831f1e3101be02e807101f213ac737956f0ef1017603780f900ba049c09a81dd1e3104d603780f9019204d40e8817100de03e402e806d024e16ac44f9423022e0de485d8207207d049e0e8806f01f20174036813503ee103c3d2925b0456049c35c85ab022e073c176412780da227c1b98127040248ca115c05d00da01bc07c8f19096a0dcc77d8af283ef01bc210405d826a07440fb806f01f205c430b8421081e1e94064925b0e6201742de896d1082299ca1c8a990ab6231c1f980c280bb03e40068aa3137a50e42758baf042e0172103c20d095907de03780f903a2136c000804103ba0a7c56f8135081e1e9492d89a320a62dba037c1d1026a185c13c840f0f461eb49aa91cf0ed207dc3cb8d270b7623dc03789bd01861354613927709da24240ec837e80df09e4006840f0f4a1d1492d877102e202b40378baf288608ac35f406f91ee05c403780c307e62f220fbc06d026a029c0fb86b9153a1ee454441f7826a074413c840f0f461e940b880c30c5607dc11f800c83ef01b432c877f0ee2128c86284f91e320d4c6be41d183a203e409a820b03a207dc07c8135040e2b7a11fd47f08d507de0fb823f096601b43118dfa847f04d40fb80c309aa37f43f641f7826a074407c81f700d621ec13d422b88aa171a114c43509a220bc0be41e3899604a619080ad0fea08a401285f927ea1a2444a81e3025235ba114c2c904dd081e608846a83ef029c07c41d1826a07440fb80c9040e04d420787a524b646d4275420784fa103c3d191cf0f4a1d643a285051e32260410380cb24660d4c577845702fa10c49358af2840f55dc1ec83ef0afa2bca0fbc1f7019204d40e8806b0a0a081c4b69439153248cc106827a840f04d40e8840f0f4a496c28280010a6a08061068c1683ef2b7c0208a6683a3145421041cf842e11aa09acb43026a2a940e88135154a073c07c820103ee26fa100cafb0c3a2f0c061873b0ee636ba09acafb039e2f0c10380c909d612d44df8217236a05ec38182010bd241f409a8bcc840f2bec0e78bc301f216fc11081eb896a4d920e7cafb039e2a9410380f9044216fc0f5936500da1ee45bd4207819207ae4df81eb097a073c55284eb042e))))) (q (q (q (ReplayFast.packedGroup 6 0x84c0388bd880ab084c5a3821300da0c3ca86805d06aa012c238821f142d012e4e588692a26275201fc07113a5009e0388bec804b163c26986fb226e0dac711850508b607fa010c59706750016013804b0042001401283cd0bc900960128055022e012c01f80211c7a0f140b2815301a500962b6802480ab00fc010816b00a9012e01080050cc6018c794804a80c74c5c010404b804200fc0b58d750096188430f822c809700fc01081650096170c2668827007e0014331861f00d64c6a02ac15f1981012e01f802102d63c3201fc005007e179402a8020807f187c311848b1bcd008601f80050bc2109c01085f50bfa198c0c888eb065e074c18381d0804f00142f040218042009c1cf803f099a001433185e50bc215b42c582bb0b864c54153804b185e35c46b592e300c6102c1bf404b8c42187c413822c8043008401380250782314a012c0050bc9008601380050bca0ef41e0858b1b9a17841cf8621011a040c4868fb90042009403e86930e82009c1cf8e2711de386a01fc04b000a1794013809b1b9a00fc6798cf707820f1c67580b119d100fe01f815702a2077a01fce27007e379a04dc04b184608946294027800a17842f2861f0c4641dc013805d0c3e188c24581b680ff153c2ca404b800a17842f2856d0c42187c03f820d265e08bc7298fb9057609f4046804b0136028c06c80df0b9a16541cf80a10c3e18845fc8b110c462f5c10680051ac6274408e8471183e32b4652835711f1028600285e10b9a17e42fa85fd0cc6187c2fd8bf3029a2b1c13f82b90141037e30f862117f22c442cf8bfe81b3188406c86731615036609985f50bfa0c1c10540a38c3e294c3398a028137001404d404b800a17942f0862100fe3ee4046822f04fa0aec025809b9c56315c6ea8e0b1b3a0ea420582530fc5012e0328479009502362128c86809700147018dc7188e3644025840d04a60a4203fc0050bc2170c2f286210cc6187c03f808d004a154498a8103054e028c116809b08f2371c12c8c46814735dc23c8d6a811b04cc00285e10b8617942b6861f011a028c06c819d09ee187c099808d033a00142f286210b2a1784330866301be38e46bb83c7045a0ff415c82a681bf18c4311861f149210cc50680050bc2170c2f2856d0c2a11e416c88a681b300142f2856d0bc2170c099808d0146188c313863d0f561dec06c8a4509ee026c23c854681b300142f2856d026602342f085c3014600142f2856d0c46189c31e87a50e8a17842e186610cc6187c03680a71e6a4864153835305720ff2051c6210c3e028a046c0050bc2170c2f2856d0c42187c2e6858b0aa2017404680a3a97a2972046c61f0c4602345248a6100da35b2046c5f50bfa0c1c13c407f800a17842f286210c3e188c03f85cd0b16154402e8025149a294c51f8a5106aa189c083407f8c3e00142f2856d0c42188c03f8a4d14a6280c51f815d12ba44749fa89f080ff00142f2861f0c42165403285e10cc6009498a8103054e01fc1e3808d185e35c46bb8d5d1ad635a46e6840d19364ba458e408d8c420cc203fc0051ba1012e0028dcd01d230ea01fc14f1de500f63548b48804b009401e8c2f04a6356a01ec259186500960028c3b1ac2093c6c24021807a310c0258c2e800b0014046807f000a00943748661004223ea012c0050c3e188c012800500ba187c31183a90916389a01ec03f007a35a2046c0f3039d01fe002861f0c46009e2458c52804b122c7044021928a0ff2002c0050cc249ea002c663004e01fc9a88021000a028c2c58248800b036403f8021073e188401285db045e02341e080df0612001206fc02100fe0364310808d0782009411785db073e037c002cc3f000e37746f88d65049e001206fc02100fe0364310808d0782009411785db073e055c73b817b1ae230bc6bf80e30011023601280df0119036601083cd1bce00841e280d881bf0c246f340d9804e00840a983cd02be034e67b8d4b1c4e382466080e70187102c08540a3859601fe010807f05660e7c31080250bb608bc16a937301aa03cc1b18c2f1ae231cc6bf8063161e1a34203407f804e0e7c31085f50bfa00941178127095232fc0618c52804f009c03f82b3026a17d42fe93da804f0ca40108055187e0794194839f0cc218843318623004e35949c2822f1ca6358c640827d102e17fc3d081991a25009e1948021073e19842fa85fd0cc6187c3118de720120f0475481511bb637746f185ff19ca0c0419b840b01c603ec0138d51000e14ec72b407f804a48d2010c39f0042028c06980f301ea0f5401286210c3e08bc1168185185e34b40b1815700fd034e05180210c4217e42fa861f01de034c06c8025045e08b40f78d6b01be24442b380f881b3028c06c40f98c3e06748c1879481a7028c077861f004a188406940ef8146008430f8e4901b200948218cfd2812518449b819c81b3009407c40a3873e198433180ef038201ac06c8ded038a076c0b581690145071672488e2838303bc01081c106a619842fc866307a60f3c11c816b1bda34ec6f1817109d248446f481f710b60cb472441c18382188c310820b00da21245a941c18c46188410586b117a103be3108623004202f405d80bf01e603d474983d300da0d4c0778627041648fc3d28745038207145e88a431c3e15dc2e1946117c10716310884908be) (q (ReplayFast.packedGroup 6 0x31040e59170808f02cc31d80db0192015c05c8027008e160c2b681870c7a141408f809b0166011c2c18057019649c47ad863b01b6032405c802700ba15b40c3863d0f5a1da43d191cf0f561dec3d287590a0a01b45a590b31212390483c92c70b860e841d785ed1dee47ec2a4937f27020f64033803700a2395435b8e98813702cc023858300ae18ec06d80c90172009c2b681870c7a1e8c8e787a50eb21d1404d817d0b8647ec1ec91c91689015e05980db00da18ec0648505008e15b42c181870c7a1eac37287ad0ed20d4c06287a50e8a009c0be8b4b0c2e4d5468080df14f6002c83c85f11d2e0362005c0270512085c107821900ae260c96381d90015037e013817d1425031605980470b061414620853106a63d242b6863b01b60324036805d07de43747fb90090bb61fcc66288871db20cf414494d2813742cc013404781663c9c00280b31a0a1414329863b0192017462080df0b8603142f280470136152a062c627018a48fc01380e38f46473c85940df8a0a0d1407f8de081b702cc07180df0b06036c282923324e23d6c29886270ada18ec064805d098e02e4356863901d20c94218863d0f4a1d640779381050503be26e802719b20f6417c83151b82338481481950342127a074c0051b4e49c480b8653119e118c19a40e38166036c31d80c901c6131c2d594af0505038e59980b301be160c9e58dd881bf001405983670c76036c0648e83267a369c1d680df0c1a181c30088cf0b55037e6de80b281b702cc31d84db00020eb206cc06d15a21ccc56940b38416028e0518b2e816300149ff40a381620174051813d15022d4c16c8e371431028e002831d014638c43d687691bfd02c609e8ad68147234c0134083800a020a03ecdb7258e3a640ca89c280c7017403185750af228ba031c05d033a01ac2c08a1a804f009c0318b2c807f201402e4027807e13ec0134063804e00fc0318d350616006418f85a902ce0cb2031ca2701462e5403e8ae500ba00fc18680631726087c5c484dd09aa0e1c8b785a721ad028e8e9803e80fb00fca868b2d01fa00fa031c071007f00fc051802700c601f459987011725028e031820b00fb018c05880a700fa02c403180270042028c426873500d902c601380b100c6103c3d2925b011a02cc058802703ba2c4a059c027016201f4031840f0f4a1dfc3b8806b0c4e128a058c03f151d01f601f807d151e018c01380b10e02029c05140b1807e2e5a051c03f172501f603e802700c6103c050c7a5013b496c046cc17025e4d3203ecae5007f0014013831f23c200fc031807d027a103c3d2877f0ee201ac31380270946023452b403f800a018c03e813d004e0c7c8f0803e811b3044006403f881e1e943b8806b0a2a3884485803f0bbd01f603e8415004d01f6589800514aa018c013831f00fa2aec265821722f24ab40b8407d80fa00140138083863e478203ec063004e05c405940639262009c0318c030e0203240ee85a50226302455f8bdf00da06742de82690b8a186c700406396c2009c5cc806303e22afa031c005004e132c5cc831f255a30244958b1909f208840478d9505e24d6412e404f86aa0172013c04f00e2009c57289a928ce2e4c30e8063172e16ec3cb874700fa04ec08e8d0d171101f6013804f24a62cb2031c027165a009c0278ae500e22e4c513821f082e2e5427b862d182e1c0c02acd0b24a632a2027c02711aa2b945cc804f00aa2e4c051840f0f4a496c0c58c1680ab009c57289a9287204ec2828359246601741068e310f4a1e8c596925b0e9e0b9c5c48011298e17c492a8b94809f009c57289a9287204ec5998b9702e2103c3d2944f1da216ec5478b930002156c7418f09041a0ada025c001053d00fe55e884f1801009e058802701420154031803f083601b40258986807f018c027807d009600fa03ec00d0b7a29b2027c04f00c7009c050806300fa2aec60889f280fb015401380a1081e1eb43b487a5268a01ac4278ebb13a62fb420d82d91b2645e493b8195050a0c6a031ca6d014e2c4a027c055004e028420787a30e9e189c0358505002200947a88063009e01f415b8217155205640d7407d804e028402a840f0f5a2c240468afe80c7017426e84c706e61ab403194d50629018e01387070141012e01380a10c4e015403583c9056d00fe32c80270142020c2b585bd007e01044b99439155100fe01380a100aa01ac16c809c804f0154185950d0426017403e821300da543402e8055282e15b418580270a2a1374a89819b007e2f3c8648a4117b62aa410f838721ae45bc7dc825a807f0154109950d00ba009c036830b06aa069c025402780c6009c0c6811d007d028605080b1a29a0152050c0a1033a2afc46a89d90162318c60440b1926201540588c030142067455f8b190a0a29648da87090dca00947d2805d1eb615e406982bd05a6098411b83610476351413f8fbe81a72244282830901b61e2408440b18142067455f8b190b7e088460b81a50e11028655f8b1913b202842a98c0281434f7c140820d181216f49b2405581420154051c18116b5015602a8b60814301545b0862715aa01040508171133229fc7b58b5e81431414383903a813734141fa913c811b01043d982ff00b90156a86805d04260c3c02a807d96122bfc03680712a262c4c6d28b1480ab01c402a8b5a80c7) (ReplayFast.packedGroup 6 0x1e942b1895680bf0024105840f0f4a1dc4035802900be2f2c1068d1b06a617ba02fc02901b20024105840f0f4a02b41908745022e21fc106805f0116044a02fc1e500da008c428813a8013061c0d0813d041601ac01485150c76219c00484c307de069481e80d1003602ac81c905501523acc02e859508624c5402f805317820dd431d848b11722802068c4c30ca63cbc64b8901186215846a4860101a204cc18340098416061c09e81a1130e009c20787ad0ed21e8c3a791cf0f4a1d64a6a80090a1640f483c83d90876261424e4009804e42cca6a8e4d023e4b1c72080e700120194034848110e1069613882f4834300a40f1813c8333381c014418784164534014413d8416103c3d5806b005200340c388770416103c3d287710bbe08343bf800d0b7600a427c806b218a0d4c764813c830f082c035840f0f4a1dc400690c506a6177c106877f0b7600a427c8ec9063a04f6777897e823f009c574955d0045029e26392388053029c0cc8187027a103c3d2925b005200344fb8c16805314540c3813d081e1e9492d8617023e020c34f802920a6087ca2581a5004e1dcc4f84029830e04f40d08a6901b2144c0c3813d0106068453481a5004e036402e811f081e1e8c3a78e2f2aba00a20d2c06b0c760fbc0d686f5206e111481e8273005e0b8430089010a6619ea0d0c1870a2a04f4041811f0d3e103c3d28faf0a3e1a1c535411f830e145409e822f081e1e943ac877100d618ec0d0811f0c1a13d48f1850b0a4a259c1a981a514d2488449c8026834b03640d683250b2a009c71a8fd4823f06840d281a1030e04f42078a69035e0d4c910811f004d06be0c3813d081e1e943a2877100d614a429286590bda115a0d2c1870ca6066409e840f00d640dc931802712ce12e406c805d020a29aa0d0c187018204f207bc0f70aca009a0ccc6270332009c0c3813d081e16ec9aa86171a0106660c3813d00d6103c3d28771121616ec28a80b11b921a7a0c7c4ab004d062e3158f40829f11149a18cdf162e09d41a98d59029e14820c3c0a714ca14540c3925b06c6305a0c3c7a5081e082a082c7a30e9e473c3d28759298613640824181a056009c0778827151a041621d83b524aa04148e340ef89a2009a007c00f0fb9022e32e865311520c140e1400f8cba0c7c0f2800f0542071c0e1402d963e18745fc802d004e022c07789df209e1cea077cbf9005a009ca52808b03022f9458f861d173e0c7c09584c901de07220c0cb1f173e411c4ef831f0996048c077c0ef18f5022e5b38b9f063a00b426e802717f213541848deb0116253c5f2408b973e0c2458f90470116277a016cbf9030e521c32a8b1f173e130c07e831d16ce0c240c087c7184e170c0168c7b071100b61f790dd0b6a1f840164181973e195426180fd063a2b1458f82d924b606020c3c0b1173d061618f80fc8303531452e417b863e03ba0a7c4f51d21053625a87a50f461d6439891cf239216646134147a2ca457c24a905880ab0cd41e8805c804705340a3814f15c628940118b8b1cc201545c7414f8142474c5954147829a2e2c0a7805d0cf2051a0a7c0d900d9051e5718659029a2e2c25a8027028e05345c582d90aba2b6c1a98355171e06b409d414d80e20286571814d1716051c5c88ae301420304023414d829e131c5c880a1008e103c3d2925b15c6053476b8373053e083429682ed23a2045c2d5815999be055e83c8026829f2b8c0a689a7172204ec7399414829b02840a78b91029a1e949a2925b01420174571857b223a0224546414f81922e2a0a6c0a1172204de2078046814305345c8813717163b8c571911d11b202845464089982e4d341068088829b2e4409b8b8b1dc62b8c4d38181081e1e9492d874501b204ec73982c329a504de512814d134e2b8c5c888c5026e50e409d414d829a0774546414d9722053c282814c829f2b8c10b8b910c4e05c415b414d829a1bec5c5414d9dc605347da4055843e305c3818c111722053c595841703d213dc3168054829f087c60b87090eea30445c8841703d24224624414d95c6496c4a04147843e2892002c005245d04d600282e28267001428b412f800a3d7a096c0051b31049e0028c78822700148f44109800a1fea083c0051265040e002920c81ff001410240fd800a199a06fc0050c25036624180d881b7263c78b8b1081b353e406d8485116a037c978825f01b1036e06d84c706d240440ea8f0301fa125c0028dfa81fb0da426383fd116a1f34242846d088e5034304894f054641fa07cca5304162932071c0e3081d03be00292ac81d300146da40db800a0da426384852992313c092846d025a180c306861101b6392c0f388b507fa03a42d6827125e252847f28e9c81d3036c6278369098e121423686030c22138474e815f028e0c0206fc36929921214263865e81b712141b484c708da313c06d8e9d02be051c11840db800a0da42428cb7098e4044738846d0c22183430486030482143c87640d986d2131c74e40af9e2a02ba031c37300ba488c374826280af161c7a84047816618ec06d806d0192011c0b884db00ae018ca69405782e22364036805702e2534c4cf85bd12d1031626180268137279c768895280af50e402b40638c76136c0c740578f4a185c5a689951da229ea023c0b30c76141402380410002486c793831100c6))) (q (ReplayFast.packedGroup 6 0x496c0b8800929a639146c991b51522045c184864503223d12054c40f097205c400494d317ee1e8c8e787a50eb202a408240a782f202ac059840f0f4a4d1492d80a100be03440b88eef014e45e46e5832b0b36387a068c1711c8a3bba055c0d9012b0284044817100be02540558e171932057472240ab881e1e9492d800902e202ac068815d236a25d2068c0090f4a496c8da8aaa812b028404a40ab93123ebc58040a1801202840558be3001205c446c87a3239e2e741678391203e009a055c0a10012022422881cc815313648e385992985028605480ab004e19540b880a1063a130c07e40a1897a23643d687690f4a4d1492d863b29a6028425e80091c3e49dc2cd911315cd02ae0b888d90f46473c00486172166170c6e9814d171502a60b88089015200244d5865911b21eb43b4800910e6075c93b89cc815302240b894d3001251f475d83911355029e004800d236a2b0a048c009152246d45734089814e02cc04881f10166103c3d2934524b600240448ae6814f024400480a701b202b45e584cb0376101408b8b3306a6103c3d2874529b62e02053c091014e07c420787a5041a496c3b88c170355029e22e8b328123185c048806d014e2ccc20787a50e461cc2053c09100da02c40138095081e106c3d28c990e8a1d64114409582e22a1408a40918012024406c80a281231324004805f0c2e103c3d287a326aa496c8e78091063e03643dc80fd23ca009c6808e45236a4d345618117203e42cc40f909d106a166c3344091801205c4573836322f1022e035803680bf002402f808b0122290ca1c8e3112c21e943a28759099608a40138655030a28a2048c0950012022c048841314510256004808b14310246045863b0122103c75880f881230024045896100be20a431d87a524b61d64514934d022e036458b80b30612293478b8e1f004e170c22292c104ea1e6c080408b80be3c840458091008e103c3d2925b012a0834176811705ce17c404dc4c706e616ac06b8158812b3b5c048c08b00ba3c8471887ad0122256c3d9895c8123022c02f8673041a011c71887a500ba185ca1c813b0122291c768844313dd02461848e310f461d3c80086270b2e141451f821b09aa1f1481880268117017c0459001041a19ca045c8d90f4a496c3458c1680bf18ec02f808b101216e44fe805f01b2011c20787a501160dcc7e886170082026c00686db019606b45ae802714060f6429e408b8012281a02fc009140e017c4a9806d0c7607744f380210519017e0048a071402064c30b8e310f4a1d6449c802713fa010404d800d0a0a43742e18e1f140500de01280468053141437d8046802f337c013400f801e44ea00ac4b30205002600a820b081e1e9400b800900d61dc48628353006e496c9a6811719be01b200ac009002e082c20787a528fe00549a2925b0052022409e820b081e1e9492d8009269a045c014806b0ee24d1400a80170cb2022401b8327029e18dc25e89e0802f0024105840f0f4a4d1492d80290112017c00b80150012082c20787a524b6413460b405f8012005c02f8037002a082c035802902ba2f541c8802280bf082c20787a50e8a017c02e9057006e130c32a800924b600a4048808b022e4d32048c1030275022e01b80150ad600a41c8820b00d6103c3d28009006e337c1a98559002a28b201bc0090416103c3d2925b0f46009c60b80370116062c28c93ba811700dc1058009081e1e9492d8c17043e00542b58a50806f0024105840f0f4a496c60b821f268a00a404480150cb200dc25b820b081e1e943b8806b0a420d4c00487a30c4e35f201bc027097213e44b140178b76106c10540158416002400a840f0f4a08347d9401580be145431d8015006e005c34785e4802f18ec014805f002a00dc28a82710116025426383ef07da092c61b80ab07ee005a01bc02904160664263865324f600dc270903d0a160a5c13883ed014e3a3201bc0290416017c168805d0012103c3d2875900d6145431d8595210e137c0bb8353102600dc72d82b1004e13740b181690ec605cc0a1902904aa0b940ca823d09263a6200ac091005200540f180a881830c8407e40a980be0174105840f0f4a1d1401480c1006f194c26183ef034a3c2c81e80d1003602a414a80fc802b024402f80090416103c3d1806b005218ec30b93f5012a01b40739395023e12341f583ef034a0344ab386270916006c01b863f21d646b48db9055042a146400a843105ba1df208fc0910012082c20787a524b6305c105840f0f4a1d1402f805d004e53fc004821f1445039e02f805d0416103c3d287450a2a18ec2ca903d07de030601394ff02750246329805f0052145431d831d059e06ec07e83f9011734c42f2405f80be00a407380090416103c3d2806b0116396c1a992210122009c822840e81230a5c013840f0f46473c3d2875924b642cc17385c30be240942da408b80520364004821f01220b3c0454091841600a40738091014a017c08f85e1112209fa045c08b1445017e02f80090182082a02fc05f01b20024105840f0f4a4d5430b821f027a16ec227413d948e158c4b140e78052082c8a680e70012082c20787a50eb2496c03584c3004e047c72d83530e720ffa08fc0d90276022e105840f00be002410f808a81cf082c035840f0f4a002420283530ab2017c06c8a230117) (q (ReplayFast.packedGroup 6 0x241c5413d80120c6209bc0091341047e004819c82370024116411580123032087c0091df9041600494828207002463d4101801206a207cc009170d03de004947681df00244ec40e78012223a072c00911b5038e00488e081bf00245eb40d780122d62068c0091621032e0048964816700244bd40b180122bb2057c00915b902ae0048b06815300245d240a780122cd2051c009156102860048a96813700245434095801226c2048c0091571022e0048a52810f002453a4077801227e2039c009131d01ae0048a0c80c30024517405f8012287a023c00913a100de0048a48805300244e4401b8012006c8a68b6c803700240068acb003600b41108c7b005200247e39364805300240068acb003600b41108c7b016207ac01340218f72009a00dc1830012003400d89e517d606345ff401b801202bc76b85ab02c6052c9b182fd16d900462b8805c801711140134009801600240f18010801300a4010801b00be002456b81b316c615dc8bc40298c76002c38080108043002c008863b0e02004400584cb02f6103c3d2925b0122017a005c0110042141437d802100160004010800b0082017c02e8581002200841d688d90f4a1d1403685051a0a0d4c03b813a804300240108b53001600a44458e1e8057039403040218052008400883bf0015008620787a524b6002401480110f4601ac00d8fc10042002c13e86530b2e017c00a863f00561fbc4ed89c3139a04fc46e821d09fe140408d876105d500ae20787ad0ed21e943ac925b0012414c5e8934d0b96146c0134029891e103c3d6876900d6002400d8fc1001609f40088597173626ac4658b8b2682021c25e84d50b8249dc2019478804b1fcc3708188804300240128011001600844c48009161600a4013851b15cd00a620787a50eb23c5a012c00b008200440058001004200ac2e182b48043002456b80290021002e004802100162b5c00580210012262400d8b1b10fa00945858037073e036458084bf07e500de004800b00422c2c20787a30e9e1eac3bd801b163618a41178025002218ec02e8595070e00dc27a860f0c020e3c2a491ad046e12a201bc05d2aba009c1f79221206e11ec7c9400b804a0044010801b00be141446c87a50f561eb43a286e50ed200dc065923306a601b403994d3008e01dc57e8b030016408470f407782fa115c0138431186101ce00880370726032c282923300da017400d8c41004a18ec46c87ab0dca017ca698047095a221c03987f300ed011e0108011006e0e4c282805d2466009400d88d90f461d3c5388a691a3e29aa01bc02511b21e8c8e780112aee0fbc01385052166170c21f878925ad0096010801b00be00240358577006e2c6a010c01b00be00240108025008e15dc4ed943917c1011e02f8047042e45e2044c9cd023a2f4203bc28b04c9011e01280210036017c0048ac112ea2aac2bb815c804b0044010801b001218ec06c805d036a1654059802515823e947ca8ab5070e45c41848a90804b036409b87a524b646d402f40218042017c10b8011006e103c3d2925b05ce17c417687a3239e1d6400d80250a0a18ec023848b20f203dc013931515660fbc2618fd72aee0e142ed840101d63312023c1170022141404d9232804300840088505008e103c3d2925b0eb201dc91984c706e655dc05c91d101de0f64013902b093101de0108011008e103c9aa87ad004a017404585970012185c03687970d061d8403b896f0f6625c203bc06d081e1eac39787a524b6006c02f815d28222ab4422855522f2087410882eb06720e0421680770771008604580110a0a165c37d805d11b21e943d187590e9e00841b980b903010086545943912d5006e010801b0012004412f80a280fb0d7408e869e8043006c20787a524b6008400884e10b9a3194013808905c20b7c81e84e307b20b5c30887ad0ed21d640048095059e0a4c03e82e915cd01f60048117179609d403e4095802217342f0408980221734632802700420b7c270840f0f46473c8bb901e8043004428586370ca6037c218840f1d12055a00dc2810023022405080110112029c01080950036022402080270142103c3d2925b004202242d58ed7022e083417680e3001a17141f1405b86de4aa402d8aea80430084050c01b01120104023c047006e478c37d4021881e1e9492d805f004246d401080890036010420787a524b601b40b88617014200941ca8731182e08349ef80a920a6043a054c05d081e1eac3bd8aad1e6e2a9a050c63b0829008600d80890082103c3d6806d0c7600340108a6910760284012805d0f6629aa050c0c9109a02a200dc0ab01a225fc0448b330142103c06880d700960a3c0008f710f4a1d6409d8867127205d4013801b05c2325c45891c30055035e00685bd14c9034604480ab00be0344000829f011202840558b33081e1e9492d8c17041a017c06880010a720d4c32c813b1092008a068cb33081e1e9492d80d1236a25ac3d2925b20a604ea068cb33081e1e9492d859c81570224053c84d0c76032441280a70153134c9c88e231b4e14248028034814f077404440a19666106c599840f26aa185c0368d01004e025604480d9088a47c41b984c10d5a018a044c1710112028404a800913121a7c8bc4095897a029c04a805f014202ac02e80b30152009c0fa84c7088a12c420f840f0f4a) (ReplayFast.packedGroup 6 0x5405840458006000406c817f0012000406c814f014a186403b808b0b7e1ef2001c00101b2002400a80030043053c03040038002036400a8023012a048c08f80150002008c057800900c206242cf8c1700361c0c3ab8f170006018a00ac01500020114035855b01b200242df805f0c6e2524010801b0012046c039804680bf01ac00a80010ab600242df90ad00be006c81e808307b2044c05280d709a23dd202fc001008a00542ad811b00120364010805f00e7053c9d1406b8002011400a806b114a414404d406b80020114043861d0122005426380d900d6040c81e808302261dcc05940218002029425a802080d70004022808705b2002403b811b029e4d9456d80a502f6006a031c4c70016044c04f805b822600da016c0e70351005600a802d00020dcc039933d00d6016c26386ad00c60002039c02d1dae0002035c001005a39740398001005a01ac298801709a2163c106884d014a047cabb83d923e210c424c875b245a1d4c60b810f01a101ce000802d00d621342d5406b805a32e400040378016062a016c009023e000422880370ae600b40da4037806e000402280d9023608bc2ca811f1f56438c09180d6808f4d9403540378002011418480d90b2a06d40a6403581b20002014c0cd249100060238035063e01cc01b8047005200d418482d900da308400a80010f2e48b4173820d0236143427a80f680e7036c07780fc808f00d40148047061201d2023c03500520c2406b804700020652023c06d000233ec0554029805200de055800101520342014c037006a00540008047042e00a40c8404780da00049b24037806e022c219803518420004036869d1b760c7c08640418c3610cc317877c806b04ec01a8001004610cc036931c806b02c400080350202065201ac035232e028201ac0b11842000417791b500c100a60548090800300a400080090b7e16ec00d8035099605ec0504035823604fa014c0150046005407c8015000200242dd801b0052078c04a4029806a01ca000c001003616f4014804103ba0282020c02900e6008c07c8095006b04740c640298002006c2de80150122028c0398041019204f40c6400194121c0400085050cae01cc01a80290322037c60b87730c5e1354381811303061d3c81e8431022a11f201ac0010e020a0408f862d00e628242828035008e0afc0d3811306a655dc29b403580e6048c0c6813d021a13548da94b510b90006282901703ba0004504828124363f2429a848b023e0d4c1068073006a055c8d681150246027201ac1dd019600dc01a82bf018900d6282901b20a60afc38181130e1e16dc13382711b9605e40838027020a00d20d4c4a1004d051e0a3815d1d0906160c78e8502e245bc82d849522d105660c2815902fe3b920c2c1851dd503dea1680f723b90696062811307f9068e7328ffb02b23fba0d0cf8502e239620ced1611dca05cc8b54199824640ba04bc097004d043e09183b4820f041c0878026831f063c8ba4195814a46320c9c35b0d29043608680ca832302ac0518217006d063e8bf849520b904460c58027022231fa0c5c0e7031d0626004821f015e046a0c3c00b01ce11ba008c1870022055c50c41879436053c5b1418582e246020c1c113018a3e4c013818f005e31fa02ec38300b906061d0805c82ff0e9c02e4177885a01720bac42b00b905ce1d2805c82e30ea402e415d875e01720acc3ab00b9055e2bc805c829f15fc02e41438746017209bc3b100b9048e1c3805c804f12c4013411387de009a087c3f1004d041e2258026820b113401340ef898a009a073c4c1004d036e32a80268083010417f40d3849a4f5a05cc0710b7102d633a805c815312ec0914073816a01cc0c986590162005404385bf001202a41f78fd70172488c2e1835301a2349405540a9815201ca05ac01b0b7a021c057c015016101ce03980b5015e006a05ac5bd0b76021c0ee8008815f194c03980af001216fc0898086815f1c0403940a9804e039c0c980b1002a021c2df85bd0012006c05480af01b60a0408f862d002a1d743e5866f0b8610fc8fd8dd901a61f841f483611a9d02a626a80d0814b0294077806d06e602e400d844523e2045c32c855b1d36047c1ec94290f0248b49a68104814b002403680ef0cb2043c08280d900ba15fc10f859f0aba1af400d409d81a20b64068872b008d02665158ae91736167c5d0408da12a191c853407f8562017202cc3c319b9005600a8025059e010402c808d00fd01660228015063a0b3c0208059006632142f08cbd0bc9023602280150915009618e8041004a129a03fc5e10bca01fc02a404583e621cc18e815b02d20d2a00ac01500360114104932d0a21011616785e1002a006c0208dbf014a02340224015802a0b3c2f0842520fe0c74020887303e602d407e816902ca0f441fd808d86da1f4a00ac2cf0bc202342cb86cf0082002418e9065059e17942b681f310e6075c79987090d8e06fc155820d1f72026414c80fd002a130c1848137182e050c0d1408d8b16463a016c0d9006d003e025832126e2006c00490ad001e13e42dd80b1004618bc26a80a7013a1f1ca35811f011a02b41908703245a342c6808431004e38a432a8c1b06e2041c76a401b803602a2004c0090059036e00480da829b00240bf4075801201d2086c0090219050e0048df6827f)))) (q (q (ReplayFast.packedGroup 6 0x28400a806e81cb01ac0af8042811b025c0544001811a0002071cf3100010266a228000801b003404c40e1801a072a06fc4170001035e0068cd481a3175400040cb801a2caa064c00d1789031e0068722817300346d140b3a4a60002058c00d141d02be0068b30815b215400040ab801a410a054d2470001029e9228000814b194400040a3861a0002050c4890001027e3248000813b190c000409b8c6a000204bc633000102560068990812700344d64091801a203a045c00d12ad02260068a2c810f00344d740838b0a000203ec00d165d01e60068a2a80ef19340004075801a27aa038c00d152501be1eb83d5067e0004635879e80d7000403084891ff10186000806107b63fea033c5311941018602180670ada018419f94bf0bb901862b6804300c2068a033cfe7026e3994030c16b1ff1008e006802280a300344fe4049801a2b32021c00128ae0124021916b08461094ab240438002010c02480bf0cfa3b94106917d090e0df40ac8173033a0a1c6504049800201c40008061000e019c021917d090e32847dc822f22c2482c13e916b007e0cdc0aa81610fe6059c02890231fbe3ddc84b823301f601246b981ed0325018600080432a2607e2021c00100e2434c021800d06c5011665a805318d21fac1a793988087434c8be827d0086450c0228f7700c23b940aa816102ce408c7ef8d81212d018612c8604808b09f43f98ee5018e1a4437f825901c20b02021c0431eee1fcc00080ad05463794a898c61000a03141fc803f07960e6c1cc818f019e00c46cf4043800209f4869917d0086544c16882c9008a05540b08167106a02148118fdf212e458400e801f01f635cc12283990d2a001c8b5833707390116000917d090e3b943028641000e091401987eb008900ee0008633001a15b45978b3119b600ea004ccbb0011017ea32800080b3121c0004047898e49cc723403b801a00049298acc804b0034594401982760036000830f0002009400c950d0096017c00680470076284c50d8955066613540918fff20cd00ee00080710002505c2b68019008e01b4a86804b00be003402c843300761d0c3a7806109aa01ac23e819b0246296a035c74f239e0064025800d03e6018426a8c2713ea150c68540598002012ca0b856d001a0064023806d148a290c0f985d313dd00ee035800c804b000400c80472a1a017c006895d147e069c027800314990066000807100020094a86804b00be00340238473010600ec00c835324e631a48688d391f7a01bc09189db08e22f8200cc00108e6012ca868019219e01d40b390d30302434402c8cec80770034023832b00760dea03ac087219d00ee006804700f90096000950d0096017c0068047029e087c03a8077011208bc7298ca1063a00941678d631fb63b7c29f9141007601e400340898002003410f950d029e01d403b804b008e0064867927318d21fac86890d302e23abc0b3883500a61fcc98c856e80ef0004a86801906a6013c03b808702ce05843f9815520f63ef47b08121201d021e757815d21a5020e025847e80ef0004a86822f1f72009412d803e80eb463c11790d880e7013c0fe406f801a011c044406ba432419c027896080c714ac20840618c5a18bc0f4405f89f6000202dc62f00c1003600084fb00b600344368000801b0034000830f03e50036000805f008e00340388b00801b000402f806306a601c45858989163629bc7d48123097e10cc30d84d510ba080c3a88753001a1d143ac876708b2172c0d240638002017c25d807116162c6c7d4806189aa066202fc001008e01b4187951300b6017c027806100c632bc5909275001a036c21a877680c7013c031806f09aa01aa037c5bf015101ae538862f0331018e50181e90c4a29aa030c001061e016c02f804f018a0f2c03084d122c90186000805f0032016c02780c502fa1d0c3ab87490eea0f2c18795130a2a011c65083f507f649cc0dd8e81099e22bc0bc818521ae01bc34f405f8002011c4c184bd061e544c58181f314d21894500405baa1a000202bce5f02e23f72025d5130001011e1098000808b0e6401f40378492091c066802f028900d62c48000804f1bac000401b800200640e5916c802f057c03f40158b260002007c0010c9218cc03f400380e20006007800300960002007c003002a000406c84c701621874050802301c6156c05c8017023e421c05284d90796048c101916f2356006c0b5800e8043024c04b40178006000444f80e701b6005405c80e8801f000c000837301b20eb402b91951e0205748d340098dd200da001c00909a2003c00180150046025421d862f03f611f2004c0470042005400780010016029406c84c70012029c0728023012a00d400d811300b640f40318027022200a438985cf1a92005c20085b50b620a74233860106be0c1a01ac62f05b2186427c85bb0f7a4d948c691dd02ee05d410a8223023210f41f04021801e000426380090002002c05280152a420282007c047002a0b6400080230006002426a800f014216fc11082e726ca1c2438184b50eea1d3c00593070a4e524a001c0030042003e00084c90252003a010c045006a011c004822105b216fc00a80230246047c010814315b6006c00a84e10b9a029c3f086a480430054010855c808b00540504003808a005400180a50012011c0cd80a0808f) (q (ReplayFast.packedGroup 5 0x51a008c0070036054417e400780360284025801d003600dc0aa80d702960164015800301620044017801301de030411780071da500be02b8042802302c4025801d003600dc49a81510296055402c802b00060f2c01781bd00260042017c03f07ee0612015c399073600c40678144803b012c00d80a1003a132c0178351000603041178e4f006602ac01580b1000f421400340339da602c2017c01b00b2007405080030fe6011200ec01b00b2000c025802f003a0046019806d00320044024807300f900ce03680191432013c22f874d0e1a4d34028401d805e012c08b801d002600649fb89fa8027006c0198019007a0044027801322ce328448b403380da15b400c803d009e00cc01d805b15a500ee027811d0ab2265c3a881230c5e22da019cad9023a267200ec249048e02f405c801d1ef900be050801a800f001c03d80ae8037009c001805f014a01dc04d802f228a178483b854d008645b4205801b00d206048b18d3d00a61a8c000823321322fc406e402f814a017c021801b01e620d40429163003e060483a402b925230f41fe401b8056006c01c916c8057458c0ae8ee6803705c4773400f807613640654001806602f405f80d5001e015407980eb004e17941cb80610492006c0af8153005e00ac02e8000805f015400d815f00c203ac00780bb005e329c0c384491b3e22ac04a401b804e02fc0308033072e006a030c09b014601da02ec05d1f463cf4816807f20390176032805d21fa3f2c7b6806f222d017602e8f8508ee3fc202ec1810816020c0d883df0216019c94681231f86034c7ec400180023eec061900c8057003c857805501d63e44030801d001e067c04091a518720174034802a810302048194083a3323fa48c9914b21463dfc03fc06900df102c0cf802a80ab009c03f8027017e00cc1cb806f00060152037c0b300dd01563f5805480df02ec01380bf09ca00bc0a28033072e003c0b78117002a00ec274806b8ada038c0b88000804b06840cb906d02e23a3a007c033017e482c01280f1001d00960788055004a000c3f540258006009201dd1b91e1e05c48d54025804a329c30180770146009c07688b3017a02fc07a85e10bb2044c1ec80e10a82032a012c0f100aa0d4c08b815b00ee026c01d80b0802b010c00a806b02be058c007809d00de028c3538f07004a4664041846501ca439412c824f22a604bc88d40e58a6204b2012c06b0086058c1a980248107019c8728259049e454c88d8c151cae020c3f540638262018c37e406f8086028c0584025802a01ac0378003004901be021815f00aa009c0234025802a010c0519199004a013c03e401581ca) (ReplayFast.packedGroup 4 0x3fc1fb8007094a0054012806a800f13546774001819600cc26383cb099e004c0038813016e00041db40078196133c1e58033002638ec00e84c702de1e3c06780068027032c71d801d005600a42328f0f01ca02c467790e9021204bc12c8557002500ce263846d08ea002c01483cb0196133c787919f02ba46e2002c00508dd00c62e180a6802f006c09c4005802e0012017c409000900ae0a480048053057c002402782ca001200fc0a30009007604e80048037056c0024013a29e334c8ab4011800a05a40134007826a003a002c04b000e006c050801d0132004400280390025001600d8011000e0504050801d06a200fc014801f0796107c06288eb08020014055401f8036007c0084029800e00440a084e50036007e00e8151000e006c0508099008601ac00f817119cd007e274916e8023006c050801d00b2004401f80b507360e6409880c902d90046003801b0142007404c835100b2026c008816d00c6132c07e81b9000e006c050801d0132026c02c8351002205b403193990682000c36a4011800e007c00882df0c22026c099913527b1007e003809b06010076003801b02aa3e6405087f3013602b4180823112864c5430582df01a244d405e80cd0052204c042801f0b660ffc65a88570d75004e0218cdd0dd2421c02680c51a92))) (q (ReplayFast.packedGroup 3 0x12fc08e801305da029c38185c31aae008a005c00f0012002c03c80070002037c00c8089011616ec25f811d0871002e0078007002a004406f8089012213e416c800b022e023c47a80748017000400c800b05d1005600480788027000400c804f0012001c03c8093029e1642004c0030012003e00f807c8013000400c80070012087c27b82d9182e002e01180410e05002600f80b0800f007c0244005804600c46134001803e00040088059004e006c0c383cb002e011c007400181b201642638001013e180c04b8004800300cc00e84c70196000406d800b0042061c0048127022e00a407280b10256049461b802d012a) (q (ReplayFast.packedGroup 2 0x234027814f0b42021c2dd8d0f0ed6113a004c005012e02a4000800f000a001c00580df043e0064027814f0012031c2ae4009800a025c01a802f013d0016003800f0016087c00880010012001c007800b043e00642658c170e121c0c3ba91cf000a013c0a78847001a04a403840118002002400c80070126) (ReplayFast.packedGroup 0 0x18001000e187400c800f0016087c00280df0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39947 : (runProg 6 (evenMask 217) (s39947,get4 s39947 0) p39947).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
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
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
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
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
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
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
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
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [34, 43] [57] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h31 h44 h48 h63 h64 h76 h84 h90 h93 h102 h104 h107 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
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
  have u32 := (R u63 (R u31 (R u29 Z1557 29) 31) 63)
  have u27 := (R u63 (R u31 (R u29 Z1566 29) 31) 63)
  have u23 := (R u63 (R u31 (R u29 Z1568 29) 31) 63)
  have u15 := (R u63 (R u31 (R u29 Z1569 29) 31) 63)
  have u38 := (R u102 Z1924 102)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39947 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4122 u84 84),Z7170,(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R (R Z5078 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z5824,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u121 Z2955 121),Z6632,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z166 u12 12),(R Z4291 u90 90),Z7409,(R Z166 u12 12)⟩,⟨Z1079,(R Z5216 u27 27),Z1079,Z1079⟩,⟨(R Z2214 u44 44),(R Z6062 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3326,Z6766,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z402 1),(R Z4554 u107 107),(R Z7589 u28 28),(R u1 Z402 1)⟩,⟨(R Z1390 u95 95),(R Z5376 u90 90),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u57 Z2522 57),Z6228,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3551,Z6866,Z3551,Z3551⟩⟩,⟨⟨Z626,(R Z4940 u90 90),(R (R Z7761 u28 28) u104 104),Z626⟩,⟨Z1768,(R Z5611 u32 32),Z1768,Z1768⟩,⟨Z2686,Z6400,Z2686,Z2686⟩,⟨Z3805,Z7016,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4155 u84 84) u107 107),(R Z7250 u28 28),(R u65 Z24 65)⟩,⟨Z882,(R (R Z5115 u32 32) u84 84),Z882,Z882⟩,⟨(R u71 Z2019 71),Z5960,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6666,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z287,(R Z4340 u27 27),(R Z7463 u104 104),Z287⟩,⟨Z1114,Z5253,Z1114,Z1114⟩,⟨Z2325,Z6112,Z2325,Z2325⟩,⟨Z3382,Z6787,Z3382,Z3382⟩⟩,⟨⟨(R Z462 u12 12),(R Z4607 u107 107),(R Z7627 u44 44),(R Z462 u12 12)⟩,⟨(R u126 Z1546 126),(R Z5408 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2581,(R Z6278 u44 44),Z2581,Z2581⟩,⟨Z3635,Z6888,Z3635,Z3635⟩⟩,⟨⟨Z665,(R Z4964 u27 27),(R Z7813 u44 44),Z665⟩,⟨Z1819,(R Z5643 u32 32),Z1819,Z1819⟩,⟨Z2735,Z6444,Z2735,Z2735⟩,⟨Z3854,(R Z7048 u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4205,(R Z7302 u104 104),(R u1 Z40 1)⟩,⟨Z958,(R Z5149 u84 84),Z958,Z958⟩,⟨(R u57 Z2100 57),(R Z5992 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6698 u44 44),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4434 u32 32) u107 107),Z7499,(R u71 Z324 71)⟩,⟨(R (R Z1205 u23 23) u56 56),Z5298,(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R u126 Z2380 126),(R Z6154 u44 44),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3451,Z6810,Z3451,Z3451⟩⟩,⟨⟨(R u76 Z525 76),Z4694,(R Z7689 u28 28),(R u76 Z525 76)⟩,⟨(R u65 Z1692 65),(R Z5450 u27 27),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,Z6322,Z2623,Z2623⟩,⟨Z3696,Z6919,Z3696,Z3696⟩⟩,⟨⟨Z701,Z5013,(R Z7849 u44 44),Z701⟩,⟨Z1852,Z5683,Z1852,Z1852⟩,⟨(R (R Z2795 u38 38) u56 56),Z6486,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,⟨Z3879,(R Z7090 u104 104),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4256 u27 27) u90 90),(R Z7359 u28 28),Z88⟩,⟨(R Z992 u28 28),(R Z5188 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2164,Z6028,Z2164,Z2164⟩,⟨(R u126 Z3205 126),Z6740,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4464 u32 32),(R Z7548 u44 44),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),(R (R Z5342 u32 32) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z6188,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3505,(R Z6841 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z587 76),(R Z4915 u84 84),(R (R Z7743 u28 28) u104 104),(R u76 Z587 76)⟩,⟨Z1741,(R Z5486 u27 27),Z1741,Z1741⟩,⟨Z2660,Z6358,Z2660,Z2660⟩,⟨Z3756,(R Z6949 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u76 Z790 76),Z5047,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1894 u38 38),Z5774,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R Z6548 u28 28),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,⟨Z4055,(R (R Z7133 u28 28) u44 44),Z4055,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4128 u84 84) u90 90),Z7195,(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R (R Z5083 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1981 7),Z5833,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2959 121),(R Z6638 u44 44),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4296 u90 90),Z7420,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1089,(R Z5235 u32 32),Z1089,Z1089⟩,⟨(R u76 Z2288 76),(R Z6082 u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3351,Z6772,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z422 65),Z4570,(R (R Z7593 u28 28) u44 44),(R u65 Z422 65)⟩,⟨(R u76 Z1426 76),(R (R Z5382 u90 90) u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u121 Z2542 121),Z6238,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,(R Z6875 u104 104),Z3568,Z3568⟩⟩,⟨⟨(R Z646 u93 93),(R Z4946 u90 90),(R (R Z7765 u28 28) u44 44),(R Z646 u93 93)⟩,⟨Z1787,(R (R Z5617 u32 32) u107 107),Z1787,Z1787⟩,⟨(R u120 Z2697 120),(R Z6409 u28 28),(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3816,Z7021,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4168 u84 84),(R Z7267 u104 104),(R u65 Z28 65)⟩,⟨Z897,(R (R Z5121 u32 32) u84 84),Z897,Z897⟩,⟨(R Z2024 u104 104),Z5968,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3020 57),(R (R Z6676 u44 44) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4351 u27 27),Z7471,(R u102 Z291 102)⟩,⟨(R Z1125 u118 118),Z5269,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2339,Z6122,Z2339,Z2339⟩,⟨Z3388,Z6793,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z477 76),Z4631,(R Z7639 u44 44),(R u76 Z477 76)⟩,⟨Z1649,(R (R Z5433 u27 27) u32 32),Z1649,Z1649⟩,⟨Z2586,Z6288,Z2586,Z2586⟩,⟨Z3647,Z6893,Z3647,Z3647⟩⟩,⟨⟨Z680,(R Z4983 u32 32),(R Z7825 u104 104),Z680⟩,⟨Z1825,Z5664,Z1825,Z1825⟩,⟨(R Z2744 u61 61),(R Z6454 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3861,(R Z7058 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4218 u107 107),Z7320,(R u1 Z44 1)⟩,⟨(R Z968 u84 84),(R Z5155 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2119 121),Z6004,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3118 u128 128),Z6713,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4440 u32 32),(R Z7517 u104 104),(R u71 Z328 71)⟩,⟨(R u120 Z1212 120),Z5305,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u126 Z2393 126),Z6162,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3456,Z6816,Z3456,Z3456⟩⟩,⟨⟨(R u76 Z575 76),Z4703,(R Z7707 u104 104),(R u76 Z575 76)⟩,⟨(R u65 Z1700 65),(R Z5467 u27 27),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2637,(R Z6332 u104 104),Z2637,Z2637⟩,⟨Z3712,Z6926,Z3712,Z3712⟩⟩,⟨⟨(R u71 Z733 71),Z5019,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1859,Z5698,Z1859,Z1859⟩,⟨(R u63 Z2842 63),Z6508,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3884,(R Z7102 u104 104),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4266 u90 90),Z7377,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u29 Z1032 29),(R Z5198 u90 90),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z2175,Z6036,Z2175,Z2175⟩,⟨(R u63 (R u31 Z3229 31) 63),Z6745,(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨(R u7 Z344 7),Z4483,(R Z7561 u44 44),(R u7 Z344 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5347 u32 32) u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u48 Z2463 48),Z6202,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3519,(R Z6845 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z591 76),(R Z4922 u27 27),(R Z7748 u28 28),(R u76 Z591 76)⟩,⟨(R u102 Z1749 102),(R Z5499 u27 27),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2664,Z6370,Z2664,Z2664⟩,⟨Z3762,Z6965,Z3762,Z3762⟩⟩,⟨⟨(R u76 Z801 76),(R (R Z5058 u27 27) u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u102 Z1900 102),Z5781,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z2940 57),(R Z6558 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4071 u32 32),(R Z7148 u44 44),(R Z4071 u32 32),(R Z4071 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4139 u32 32) u84 84),Z7208,(R u1 Z16 1)⟩,⟨Z866,(R (R Z5090 u27 27) u84 84),Z866,Z866⟩,⟨(R u7 Z1990 7),Z5874,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),Z6648,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4318 u27 27) u32 32),Z7437,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1101 u30 30),(R Z5241 u32 32),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2304,Z6090,Z2304,Z2304⟩,⟨Z3357,Z6776,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z430 65),Z4584,(R Z7607 u104 104),(R u65 Z430 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5388 u90 90) u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2550 121),Z6252,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3591,(R Z6879 u44 44),Z3591,Z3591⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4953 u27 27) u32 32),(R Z7798 u104 104),(R Z651 u93 93)⟩,⟨Z1791,(R (R Z5623 u32 32) u107 107),Z1791,Z1791⟩,⟨Z2706,Z6422,Z2706,Z2706⟩,⟨Z3824,(R (R Z7027 u44 44) u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4176 u84 84),(R Z7278 u104 104),(R u65 Z32 65)⟩,⟨(R Z913 u84 84),(R Z5128 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2083,Z5976,Z2083,Z2083⟩,⟨(R u57 Z3032 57),(R Z6684 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4355 u27 27),(R Z7481 u104 104),(R u7 Z302 7)⟩,⟨(R u71 Z1158 71),Z5275,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2346,(R Z6130 u28 28),Z2346,Z2346⟩,⟨Z3422,Z6799,Z3422,Z3422⟩⟩,⟨⟨(R Z491 u90 90),Z4644,(R Z7649 u28 28),(R Z491 u90 90)⟩,⟨(R (R Z1657 u95 95) u128 128),(R (R Z5438 u27 27) u32 32),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,⟨Z2602,Z6298,Z2602,Z2602⟩,⟨Z3661,(R Z6897 u44 44),Z3661,Z3661⟩⟩,⟨⟨Z685,(R Z4989 u32 32),Z7830,Z685⟩,⟨Z1834,Z5670,Z1834,Z1834⟩,⟨(R Z2766 u118 118),Z6468,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3866,Z7069,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4235,Z7329,(R u65 Z64 65)⟩,⟨Z974,(R (R Z5161 u84 84) u107 107),Z974,Z974⟩,⟨Z2136,(R Z6012 u104 104),Z2136,Z2136⟩,⟨(R Z3123 u128 128),(R Z6721 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4450 u32 32),(R Z7524 u28 28),(R u71 Z332 71)⟩,⟨(R u120 Z1224 120),(R (R Z5317 u27 27) u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6172,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3471,Z6826,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z579 76),(R Z4904 u84 84),(R Z7718 u104 104),(R u76 Z579 76)⟩,⟨Z1706,(R (R Z5473 u27 27) u107 107),Z1706,Z1706⟩,⟨Z2646,Z6340,Z2646,Z2646⟩,⟨Z3718,Z6931,Z3718,Z3718⟩⟩,⟨⟨(R u71 Z746 71),(R Z5027 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1866 u104 104),(R Z5755 u107 107),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 Z2855 120),(R Z6518 u44 44),(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨(R Z3911 u90 90),Z7115,(R Z3911 u90 90),(R Z3911 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4277 u90 90) u107 107),Z7385,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1056,(R Z5203 u90 90),Z1056,Z1056⟩,⟨Z2186,Z6044,Z2186,Z2186⟩,⟨Z3317,Z6752,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z365 71),Z4491,(R Z7568 u28 28),(R u71 Z365 71)⟩,⟨Z1370,(R (R Z5354 u90 90) u107 107),Z1370,Z1370⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),Z6212,(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,⟨Z3528,Z6857,Z3528,Z3528⟩⟩,⟨⟨(R u76 Z595 76),(R Z4928 u107 107),(R Z7752 u28 28),(R u76 Z595 76)⟩,⟨Z1754,(R (R Z5589 u32 32) u107 107),Z1754,Z1754⟩,⟨Z2669,(R Z6382 u104 104),Z2669,Z2669⟩,⟨Z3776,(R Z6978 u44 44),Z3776,Z3776⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5064 u84 84) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1914,(R Z5792 u107 107),Z1914,Z1914⟩,⟨(R u57 Z2947 57),(R Z6566 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4098,(R Z7154 u44 44),Z4098,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4143 u84 84),Z7224,(R u65 Z20 65)⟩,⟨Z876,(R (R Z5096 u27 27) u84 84),Z876,Z876⟩,⟨(R u7 Z1996 7),Z5942,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6656 u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z247,(R Z4330 u27 27),(R (R Z7449 u28 28) u44 44),Z247⟩,⟨Z1107,Z5248,Z1107,Z1107⟩,⟨(R Z2316 u61 61),Z6100,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3375,Z6782,Z3375,Z3375⟩⟩,⟨⟨Z446,(R Z4598 u107 107),(R Z7618 u104 104),Z446⟩,⟨(R u29 Z1464 29),(R Z5395 u90 90),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨Z2567,Z6266,Z2567,Z2567⟩,⟨Z3596,Z6884,Z3596,Z3596⟩⟩,⟨⟨Z657,(R Z4958 u27 27),(R (R Z7808 u44 44) u104 104),Z657⟩,⟨(R Z1815 u107 107),(R Z5630 u32 32),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2722,(R Z6432 u104 104),Z2722,Z2722⟩,⟨Z3835,(R Z7032 u44 44),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4191 u90 90),Z7294,(R u1 Z36 1)⟩,⟨(R (R Z938 u23 23) u27 27),(R Z5133 u84 84),(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨(R u57 Z2093 57),Z5984,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6690 u44 44),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4422 u32 32),(R Z7491 u28 28),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),(R Z5283 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 Z2358 62),Z6146,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3428,Z6804,Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z518 u12 12) u15 15) u27 27),Z4680,(R Z7682 u44 44),(R (R (R Z518 u12 12) u15 15) u27 27)⟩,⟨(R u1 Z1666 1),(R (R Z5445 u27 27) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2612 u118 118),Z6308,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3670,Z6911,Z3670,Z3670⟩⟩,⟨⟨Z695,Z4996,(R (R Z7843 u44 44) u104 104),Z695⟩,⟨(R Z1843 u44 44),(R Z5676 u107 107),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2771,(R Z6478 u44 44),Z2771,Z2771⟩,⟨Z3875,(R Z7077 u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4247,(R Z7354 u28 28),(R u65 Z68 65)⟩,⟨Z982,(R Z5170 u84 84),Z982,Z982⟩,⟨(R Z2159 u44 44),Z6020,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 Z3191 62),(R Z6727 u44 44),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4455 u32 32),(R Z7529 u28 28),(R u7 Z336 7)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R (R Z5322 u27 27) u90 90),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u63 Z2413 63),Z6180,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3498,(R Z6835 u44 44),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z583 76),(R Z4909 u84 84),(R Z7728 u44 44),(R u76 Z583 76)⟩,⟨(R Z1734 u38 38),(R (R Z5479 u27 27) u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2652,Z6348,Z2652,Z2652⟩,⟨Z3735,Z6939,Z3735,Z3735⟩⟩,⟨⟨(R u48 Z773 48),Z5034,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1871,Z5762,Z1871,Z1871⟩,⟨(R Z2877 u127 127),Z6528,(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨Z3955,(R Z7124 u44 44),Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4283 u90 90),Z7398,(R Z162 u12 12)⟩,⟨(R Z1074 u93 93),(R Z5210 u27 27),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2207,Z6052,Z2207,Z2207⟩,⟨Z3322,(R Z6759 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z387,Z4498,(R Z7578 u28 28),Z387⟩,⟨Z1381,(R Z5359 u90 90),Z1381,Z1381⟩,⟨(R u57 Z2512 57),(R Z6220 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3545,Z6861,Z3545,Z3545⟩⟩,⟨⟨Z599,Z4933,(R Z7756 u28 28),Z599⟩,⟨Z1758,(R Z5594 u32 32),Z1758,Z1758⟩,⟨Z2676,Z6392,Z2676,Z2676⟩,⟨Z3783,(R (R Z6997 u28 28) u44 44),Z3783,Z3783⟩⟩,⟨⟨(R u65 Z840 65),(R Z5071 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1959 102),(R Z5805 u107 107),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u121 Z2951 121),(R Z6614 u44 44),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4107,(R (R Z7163 u44 44) u104 104),Z4107,Z4107⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4124 u84 84),Z7175,(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u102 Z1975 102) u118 118),Z5826,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u121 Z2956 121),(R Z6634 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z178 76),(R Z4292 u90 90),(R Z7413 u28 28),(R u76 Z178 76)⟩,⟨Z1082,(R Z5217 u27 27),Z1082,Z1082⟩,⟨Z2282,Z6070,Z2282,Z2282⟩,⟨Z3327,Z6767,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z415 65),(R Z4555 u107 107),(R Z7590 u28 28),(R u65 Z415 65)⟩,⟨Z1391,(R Z5377 u90 90),Z1391,Z1391⟩,⟨(R u121 Z2535 121),Z6230,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,Z6867,Z3563,Z3563⟩⟩,⟨⟨Z629,(R Z4942 u90 90),(R (R Z7762 u28 28) u104 104),Z629⟩,⟨Z1770,(R Z5612 u32 32),Z1770,Z1770⟩,⟨(R u120 Z2693 120),Z6404,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3806,(R Z7017 u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4159 u84 84),(R (R Z7252 u28 28) u104 104),(R u65 Z25 65)⟩,⟨Z884,(R (R Z5117 u32 32) u84 84),Z884,Z884⟩,⟨(R u71 Z2021 71),Z5962,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6668,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4347 u27 27),(R Z7464 u44 44),(R u102 Z288 102)⟩,⟨Z1116,Z5254,Z1116,Z1116⟩,⟨Z2332,Z6114,Z2332,Z2332⟩,⟨Z3384,(R Z6788 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z467 76),(R Z4614 u107 107),(R Z7628 u44 44),(R u76 Z467 76)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5410 u90 90),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2582,(R Z6280 u44 44),Z2582,Z2582⟩,⟨Z3642,Z6889,Z3642,Z3642⟩⟩,⟨⟨(R Z676 u30 30),(R Z4979 u32 32),(R Z7819 u44 44),(R Z676 u30 30)⟩,⟨Z1821,(R Z5645 u32 32),Z1821,Z1821⟩,⟨Z2738,Z6446,Z2738,Z2738⟩,⟨Z3858,(R Z7049 u44 44),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4206,(R Z7303 u44 44),(R u1 Z41 1)⟩,⟨(R Z964 u84 84),(R Z5151 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2102 57),Z5998,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3106,Z6702,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4435 u32 32) u107 107),(R Z7502 u28 28),(R u71 Z325 71)⟩,⟨(R (R (R Z1206 u23 23) u32 32) u56 56),Z5299,(R (R (R Z1206 u23 23) u32 32) u56 56),(R (R (R Z1206 u23 23) u32 32) u56 56)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6156 u44 44),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3452,(R Z6813 u104 104),Z3452,Z3452⟩⟩,⟨⟨Z531,Z4695,(R (R Z7692 u28 28) u104 104),Z531⟩,⟨(R u65 Z1694 65),(R Z5452 u27 27),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2625,Z6324,Z2625,Z2625⟩,⟨Z3707,Z6920,Z3707,Z3707⟩⟩,⟨⟨Z702,Z5015,(R Z7850 u44 44),Z702⟩,⟨Z1853,Z5685,Z1853,Z1853⟩,⟨Z2825,Z6488,Z2825,Z2825⟩,⟨Z3880,(R Z7091 u44 44),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4262 u32 32) u90 90),(R Z7360 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z995 u28 28),(R (R Z5193 u27 27) u90 90),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2166,Z6030,Z2166,Z2166⟩,⟨(R u126 Z3206 126),Z6741,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4474,Z7550,(R u7 Z341 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R Z5343 u32 32) u90 90) u107 107),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6192,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3506,(R Z6842 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u76 Z588 76),(R Z4917 u84 84),(R (R Z7744 u28 28) u44 44),(R u76 Z588 76)⟩,⟨(R u102 Z1743 102),(R Z5494 u27 27),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2661,Z6360,Z2661,Z2661⟩,⟨Z3758,(R Z6954 u104 104),Z3758,Z3758⟩⟩,⟨⟨(R u76 Z795 76),Z5049,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1895 u38 38),Z5775,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R Z6550 u28 28) u104 104),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,⟨(R Z4058 u90 90),(R Z7135 u28 28),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4131 u27 27) u84 84),(R Z7197 u104 104),(R u1 Z13 1)⟩,⟨Z859,(R (R Z5084 u84 84) u90 90),Z859,Z859⟩,⟨(R u7 Z1984 7),Z5855,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2960 121),Z6642,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4306 u90 90),Z7421,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1092,(R Z5237 u32 32),Z1092,Z1092⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z6084 u104 104),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3352,Z6773,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z424 65),Z4571,(R Z7594 u28 28),(R u65 Z424 65)⟩,⟨Z1427,(R (R Z5384 u90 90) u107 107),Z1427,Z1427⟩,⟨(R u121 Z2544 121),Z6240,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3569,(R Z6876 u104 104),Z3569,Z3569⟩⟩,⟨⟨Z647,(R Z4947 u90 90),(R Z7766 u28 28),Z647⟩,⟨Z1788,(R (R Z5619 u32 32) u107 107),Z1788,Z1788⟩,⟨(R u120 Z2698 120),(R Z6410 u28 28),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3817,(R Z7023 u44 44),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4170 u84 84),(R Z7273 u104 104),(R u65 Z29 65)⟩,⟨Z909,(R (R Z5122 u32 32) u84 84),Z909,Z909⟩,⟨(R u48 Z2035 48),Z5970,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 Z3021 57),(R Z6678 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4352 u27 27),Z7472,(R u102 Z292 102)⟩,⟨(R Z1126 u118 118),Z5271,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2342,Z6124,Z2342,Z2342⟩,⟨Z3390,Z6794,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z479 76),Z4641,(R Z7645 u28 28),(R u76 Z479 76)⟩,⟨(R (R Z1654 u95 95) u128 128),(R (R (R Z5434 u27 27) u32 32) u107 107),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨Z2589,Z6292,Z2589,Z2589⟩,⟨Z3649,Z6894,Z3649,Z3649⟩⟩,⟨⟨Z681,(R Z4985 u32 32),(R Z7827 u44 44),Z681⟩,⟨Z1828,Z5666,Z1828,Z1828⟩,⟨(R Z2745 u61 61),(R Z6456 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3862,Z7061,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4219 u107 107),(R Z7322 u28 28),(R u1 Z45 1)⟩,⟨Z969,(R (R Z5157 u84 84) u107 107),Z969,Z969⟩,⟨(R u121 Z2126 121),Z6006,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3119 u128 128),Z6715,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4445 u32 32),(R Z7518 u44 44),(R u71 Z329 71)⟩,⟨(R u120 Z1217 120),Z5308,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6164,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3458,Z6822,Z3458,Z3458⟩⟩,⟨⟨(R u76 Z576 76),Z4704,(R Z7708 u44 44),(R u76 Z576 76)⟩,⟨(R u65 Z1701 65),(R Z5468 u27 27),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2642,(R Z6334 u44 44),Z2642,Z2642⟩,⟨Z3713,(R Z6927 u104 104),Z3713,Z3713⟩⟩,⟨⟨(R u71 Z736 71),(R Z5021 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1860,Z5700,Z1860,Z1860⟩,⟨(R (R Z2848 u23 23) u56 56),Z6512,(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,⟨Z3885,(R Z7103 u44 44),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4267 u90 90),(R Z7378 u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1046 u23 23),(R (R Z5199 u90 90) u107 107),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2177,Z6038,Z2177,Z2177⟩,⟨(R u63 (R u31 Z3230 31) 63),Z6746,(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨(R u71 Z361 71),Z4484,(R Z7562 u44 44),(R u71 Z361 71)⟩,⟨(R Z1312 u28 28),(R (R Z5348 u32 32) u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u48 Z2469 48),Z6206,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3521,(R Z6846 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z592 76),(R Z4924 u32 32),(R (R Z7749 u28 28) u104 104),(R u76 Z592 76)⟩,⟨(R u102 Z1750 102),(R Z5501 u27 27),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2665,Z6374,Z2665,Z2665⟩,⟨Z3763,(R Z6966 u104 104),Z3763,Z3763⟩⟩,⟨⟨(R Z808 u112 112),(R (R Z5060 u32 32) u84 84),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u102 Z1902 102),Z5784,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z2941 57),(R Z6560 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4074,Z7149,Z4074,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4140 u32 32) u84 84),(R Z7210 u104 104),(R u1 Z17 1)⟩,⟨Z868,(R (R Z5092 u27 27) u84 84),Z868,Z868⟩,⟨(R u7 Z1992 7),Z5890,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2964 121),Z6650,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4319 u27 27) u32 32),(R Z7439 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R Z5242 u32 32),Z1103,Z1103⟩,⟨Z2306,Z6092,Z2306,Z2306⟩,⟨Z3359,Z6779,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z431 65),(R Z4590 u107 107),Z7609,(R u65 Z431 65)⟩,⟨(R u31 (R u29 Z1458 29) 31),(R Z5391 u90 90),(R u31 (R u29 Z1458 29) 31),(R u31 (R u29 Z1458 29) 31)⟩,⟨(R u121 Z2551 121),(R Z6254 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3593,(R Z6880 u44 44),Z3593,Z3593⟩⟩,⟨⟨Z652,(R Z4954 u27 27),(R Z7799 u44 44),Z652⟩,⟨Z1803,(R Z5626 u32 32),Z1803,Z1803⟩,⟨(R u120 Z2709 120),Z6424,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3825,(R Z7028 u104 104),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4182 u84 84),(R (R Z7283 u44 44) u104 104),(R u65 Z33 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5129 u84 84) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2086 57),Z5978,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3046 121),(R Z6686 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4356 u27 27),(R Z7483 u44 44),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),(R Z5277 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2348,(R Z6132 u28 28),Z2348,Z2348⟩,⟨Z3424,(R Z6801 u104 104),Z3424,Z3424⟩⟩,⟨⟨Z493,Z4674,(R Z7650 u28 28),Z493⟩,⟨(R Z1658 u128 128),(R (R Z5439 u27 27) u32 32),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2607 u118 118),Z6300,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3663,Z6898,Z3663,Z3663⟩⟩,⟨⟨Z686,Z4992,(R Z7834 u104 104),Z686⟩,⟨Z1837,(R Z5672 u107 107),Z1837,Z1837⟩,⟨(R Z2767 u118 118),Z6472,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3868,Z7070,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4236,(R Z7339 u44 44),(R u65 Z65 65)⟩,⟨Z976,(R (R Z5163 u84 84) u107 107),Z976,Z976⟩,⟨Z2143,(R Z6014 u44 44),Z2143,Z2143⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6723,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4451 u32 32),(R (R Z7526 u28 28) u104 104),(R u71 Z333 71)⟩,⟨(R u120 Z1228 120),(R (R (R Z5318 u27 27) u90 90) u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u48 Z2406 48),Z6174,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3472,(R Z6829 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4905 u84 84) u90 90),(R (R Z7723 u44 44) u104 104),(R u76 Z580 76)⟩,⟨Z1712,(R (R Z5475 u27 27) u107 107),Z1712,Z1712⟩,⟨Z2647,Z6342,Z2647,Z2647⟩,⟨Z3719,Z6933,Z3719,Z3719⟩⟩,⟨⟨(R u71 Z749 71),Z5030,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1867 u104 104),(R Z5756 u107 107),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u120 Z2857 120),(R Z6520 u44 44),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R Z3915 u27 27),(R Z7118 u28 28),(R Z3915 u27 27),(R Z3915 u27 27)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4278 u90 90) u107 107),(R (R Z7388 u44 44) u104 104),Z141⟩,⟨(R Z1070 u93 93),(R Z5204 u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2187,Z6046,Z2187,Z2187⟩,⟨Z3318,(R Z6754 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z366 71),Z4494,Z7572,(R u71 Z366 71)⟩,⟨Z1375,(R Z5355 u90 90),Z1375,Z1375⟩,⟨(R (R u48 (R Z2480 u44 44) 48) u64 64),(R Z6214 u104 104),(R (R u48 (R Z2480 u44 44) 48) u64 64),(R (R u48 (R Z2480 u44 44) 48) u64 64)⟩,⟨Z3530,(R Z6858 u104 104),Z3530,Z3530⟩⟩,⟨⟨(R u76 Z596 76),Z4929,(R Z7753 u28 28),(R u76 Z596 76)⟩,⟨(R u102 Z1755 102),(R Z5590 u32 32),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2670,(R Z6384 u104 104),Z2670,Z2670⟩,⟨Z3778,Z6979,Z3778,Z3778⟩⟩,⟨⟨(R u1 Z823 1),(R Z5065 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1923,(R Z5794 u107 107),Z1923,Z1923⟩,⟨(R (R u57 Z2948 57) u61 61),Z6602,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z4099,Z7155,Z4099,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4144 u84 84),(R Z7243 u104 104),(R u65 Z21 65)⟩,⟨Z877,(R (R Z5097 u27 27) u84 84),Z877,Z877⟩,⟨(R u7 Z1997 7),Z5954,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6658 u44 44),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z268,(R Z4332 u27 27),(R Z7451 u28 28),Z268⟩,⟨Z1108,(R Z5249 u107 107),Z1108,Z1108⟩,⟨(R Z2318 u61 61),Z6106,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3376,(R Z6783 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z450,(R Z4602 u107 107),(R (R Z7623 u44 44) u104 104),Z450⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R Z5403 u90 90),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2572,Z6268,Z2572,Z2572⟩,⟨Z3613,Z6885,Z3613,Z3613⟩⟩,⟨⟨Z659,(R Z4960 u27 27),(R Z7809 u104 104),Z659⟩,⟨(R Z1816 u107 107),(R Z5638 u32 32),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2723,(R Z6434 u44 44),Z2723,Z2723⟩,⟨Z3837,(R Z7033 u44 44),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4192 u90 90),Z7295,(R u1 Z37 1)⟩,⟨(R Z940 u23 23),(R Z5134 u84 84),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u57 Z2095 57),Z5986,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,(R Z6692 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z320 71),(R Z4424 u32 32),(R Z7496 u104 104),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),Z5286,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6148,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3430,Z6806,Z3430,Z3430⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4686,(R Z7683 u44 44),(R (R Z519 u15 15) u27 27)⟩,⟨(R u1 Z1672 1),(R Z5446 u27 27),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,(R Z6310 u28 28),Z2613,Z2613⟩,⟨Z3689,(R Z6912 u104 104),Z3689,Z3689⟩⟩,⟨⟨Z696,Z4997,(R (R Z7844 u44 44) u104 104),Z696⟩,⟨Z1846,(R Z5678 u107 107),Z1846,Z1846⟩,⟨(R u62 Z2777 62),(R Z6480 u44 44),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3876,(R Z7078 u44 44),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4248,(R Z7355 u28 28),(R u65 Z69 65)⟩,⟨Z983,(R Z5178 u84 84),Z983,Z983⟩,⟨(R Z2160 u44 44),Z6022,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z6732,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4461 u32 32),(R Z7530 u28 28),(R u7 Z337 7)⟩,⟨(R u57 Z1244 57),(R (R Z5323 u27 27) u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u63 Z2415 63),Z6182,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3500,Z6836,Z3500,Z3500⟩⟩,⟨⟨(R u76 Z584 76),(R Z4911 u84 84),(R Z7729 u44 44),(R u76 Z584 76)⟩,⟨(R Z1735 u38 38),(R Z5482 u27 27),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2656,Z6350,Z2656,Z2656⟩,⟨Z3737,(R Z6941 u104 104),Z3737,Z3737⟩⟩,⟨⟨(R (R (R Z779 u12 12) u15 15) u32 32),Z5042,(R (R (R Z779 u12 12) u15 15) u32 32),(R (R (R Z779 u12 12) u15 15) u32 32)⟩,⟨Z1885,Z5763,Z1885,Z1885⟩,⟨(R u120 Z2911 120),(R Z6538 u28 28),(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨Z3967,(R Z7129 u28 28),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4284 u90 90),(R Z7401 u28 28),(R Z163 u12 12)⟩,⟨(R Z1075 u93 93),(R Z5212 u27 27),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2208,Z6054,Z2208,Z2208⟩,⟨Z3323,(R Z6760 u44 44),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z389 1),Z4506,(R Z7583 u104 104),(R u1 Z389 1)⟩,⟨Z1387,(R Z5361 u90 90),Z1387,Z1387⟩,⟨(R u57 Z2516 57),Z6222,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3546,Z6862,Z3546,Z3546⟩⟩,⟨⟨(R u29 Z609 29),Z4935,(R Z7757 u28 28),(R u29 Z609 29)⟩,⟨Z1762,(R Z5596 u32 32),Z1762,Z1762⟩,⟨Z2680,Z6394,Z2680,Z2680⟩,⟨Z3789,(R Z6999 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5073 u27 27) u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1968 102),(R Z5807 u107 107),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u121 Z2952 121),(R Z6616 u44 44),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4114,(R Z7165 u104 104),Z4114,Z4114⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4126 u84 84) u90 90),(R Z7183 u104 104),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R (R Z5080 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z5828,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u121 Z2957 121),(R Z6636 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4294 u90 90),Z7416,(R Z190 u84 84)⟩,⟨Z1083,(R Z5218 u27 27),Z1083,Z1083⟩,⟨(R u76 Z2283 76),Z6074,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3328,(R Z6769 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z418 65),Z4559,(R Z7591 u28 28),(R u65 Z418 65)⟩,⟨(R Z1392 u95 95),(R Z5378 u90 90),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u121 Z2538 121),Z6232,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3564,(R Z6869 u104 104),Z3564,Z3564⟩⟩,⟨⟨Z632,(R (R Z4943 u90 90) u107 107),(R (R Z7763 u28 28) u44 44),Z632⟩,⟨Z1771,(R Z5613 u32 32),Z1771,Z1771⟩,⟨Z2694,Z6406,Z2694,Z2694⟩,⟨Z3809,(R Z7018 u44 44),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4160 u84 84),(R (R Z7253 u28 28) u44 44),(R u65 Z26 65)⟩,⟨Z885,(R (R (R Z5118 u32 32) u84 84) u107 107),Z885,Z885⟩,⟨(R u71 Z2022 71),Z5964,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3018,Z6672,Z3018,Z3018⟩⟩,⟨⟨(R u102 Z289 102),(R Z4348 u27 27),(R Z7469 u104 104),(R u102 Z289 102)⟩,⟨Z1119,Z5256,Z1119,Z1119⟩,⟨Z2334,Z6118,Z2334,Z2334⟩,⟨Z3385,(R Z6789 u44 44),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z470 76),(R Z4615 u107 107),(R Z7629 u44 44),(R u76 Z470 76)⟩,⟨Z1643,(R Z5413 u90 90),Z1643,Z1643⟩,⟨Z2584,Z6281,Z2584,Z2584⟩,⟨Z3644,Z6890,Z3644,Z3644⟩⟩,⟨⟨(R Z677 u30 30),(R Z4981 u32 32),(R (R Z7823 u44 44) u104 104),(R Z677 u30 30)⟩,⟨Z1822,(R Z5648 u32 32),Z1822,Z1822⟩,⟨(R Z2740 u61 61),Z6448,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3859,Z7055,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4213,Z7308,(R u1 Z42 1)⟩,⟨(R Z966 u84 84),(R Z5152 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2115 121),Z6000,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3107,Z6704,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4436 u32 32) u107 107),(R Z7508 u44 44),(R u71 Z326 71)⟩,⟨(R (R (R Z1207 u23 23) u32 32) u56 56),Z5301,(R (R (R Z1207 u23 23) u32 32) u56 56),(R (R (R Z1207 u23 23) u32 32) u56 56)⟩,⟨(R u126 Z2384 126),Z6158,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3454,(R Z6814 u44 44),Z3454,Z3454⟩⟩,⟨⟨(R Z545 u107 107),Z4696,(R (R Z7693 u28 28) u44 44),(R Z545 u107 107)⟩,⟨(R u65 Z1695 65),(R (R Z5464 u27 27) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,Z6328,Z2632,Z2632⟩,⟨Z3708,(R Z6922 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z703,Z5016,(R Z7851 u44 44),Z703⟩,⟨Z1854,Z5693,Z1854,Z1854⟩,⟨(R u63 Z2836 63),Z6492,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3881,(R Z7097 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4263 u32 32) u90 90),(R Z7361 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z996 u28 28),(R (R Z5195 u32 32) u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2171,Z6032,Z2171,Z2171⟩,⟨(R u126 Z3209 126),(R Z6743 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4478 u107 107),(R (R Z7557 u44 44) u104 104),(R u7 Z342 7)⟩,⟨Z1296,(R (R Z5344 u32 32) u90 90),Z1296,Z1296⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z6194 u28 28),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3512,(R (R Z6843 u28 28) u104 104),Z3512,Z3512⟩⟩,⟨⟨(R u76 Z589 76),(R Z4919 u84 84),(R Z7745 u28 28),(R u76 Z589 76)⟩,⟨(R u102 Z1744 102),(R Z5495 u27 27),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2662,(R Z6362 u28 28),Z2662,Z2662⟩,⟨Z3759,(R Z6955 u44 44),Z3759,Z3759⟩⟩,⟨⟨(R u76 Z796 76),Z5052,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1897,Z5777,Z1897,Z1897⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R Z6552 u28 28) u104 104),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,⟨(R Z4059 u90 90),Z7145,(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4132 u27 27) u84 84),(R Z7198 u44 44),(R u1 Z14 1)⟩,⟨Z864,(R (R Z5086 u84 84) u90 90),Z864,Z864⟩,⟨(R u7 Z1986 7),Z5858,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),Z6644,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4307 u90 90),Z7427,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1098 u30 30),(R (R Z5238 u32 32) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2295,(R Z6086 u44 44),Z2295,Z2295⟩,⟨Z3353,(R Z6774 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z427 65),Z4582,(R Z7595 u28 28),(R u65 Z427 65)⟩,⟨(R u76 Z1430 76),(R (R Z5385 u90 90) u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u121 Z2547 121),Z6244,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3570,(R Z6877 u104 104),Z3570,Z3570⟩⟩,⟨⟨(R Z649 u93 93),(R Z4948 u90 90),(R Z7767 u28 28),(R Z649 u93 93)⟩,⟨Z1789,(R (R Z5620 u32 32) u107 107),Z1789,Z1789⟩,⟨(R u120 Z2703 120),(R Z6412 u28 28),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3821,Z7024,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4171 u84 84),(R Z7274 u44 44),(R u65 Z30 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5123 u32 32) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u48 Z2048 48),Z5972,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6680 u104 104),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4353 u27 27),(R Z7474 u104 104),(R u102 Z293 102)⟩,⟨(R Z1127 u118 118),Z5272,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2344,Z6126,Z2344,Z2344⟩,⟨Z3413,Z6795,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z481 76),Z4642,(R (R Z7647 u28 28) u104 104),(R u76 Z481 76)⟩,⟨(R (R Z1655 u95 95) u128 128),(R (R Z5435 u27 27) u32 32),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,⟨Z2590,Z6294,Z2590,Z2590⟩,⟨Z3651,Z6895,Z3651,Z3651⟩⟩,⟨⟨Z683,(R Z4986 u32 32),(R Z7828 u44 44),Z683⟩,⟨Z1830,Z5667,Z1830,Z1830⟩,⟨Z2761,Z6464,Z2761,Z2761⟩,⟨Z3863,(R Z7063 u104 104),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4232,Z7325,(R u65 Z62 65)⟩,⟨Z971,(R (R Z5159 u84 84) u107 107),Z971,Z971⟩,⟨(R u121 Z2128 121),Z6008,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3120 u128 128),Z6716,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4447 u32 32),Z7520,(R u71 Z330 71)⟩,⟨Z1222,(R (R (R Z5314 u27 27) u32 32) u90 90),Z1222,Z1222⟩,⟨Z2401,Z6166,Z2401,Z2401⟩,⟨Z3469,(R Z6824 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z577 76),Z4715,(R Z7713 u104 104),(R u76 Z577 76)⟩,⟨(R u65 Z1703 65),(R Z5469 u27 27),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2643,(R Z6336 u44 44),Z2643,Z2643⟩,⟨Z3715,(R Z6928 u44 44),Z3715,Z3715⟩⟩,⟨⟨(R u71 Z740 71),(R Z5023 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1864,Z5703,Z1864,Z1864⟩,⟨(R u120 Z2852 120),(R Z6514 u104 104),(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3899,Z7104,Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4274 u90 90),(R Z7379 u44 44),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1050,(R Z5200 u90 90),Z1050,Z1050⟩,⟨Z2183,Z6040,Z2183,Z2183⟩,⟨(R u63 (R u31 Z3231 31) 63),Z6748,(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R u71 Z362 71),Z4489,(R Z7563 u44 44),(R u71 Z362 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5350 u32 32) u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R u48 (R Z2475 u44 44) 48) u64 64),Z6208,(R (R u48 (R Z2475 u44 44) 48) u64 64),(R (R u48 (R Z2475 u44 44) 48) u64 64)⟩,⟨Z3522,(R Z6847 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u76 Z593 76),Z4925,(R (R Z7750 u28 28) u44 44),(R u76 Z593 76)⟩,⟨(R u102 Z1751 102),(R Z5504 u27 27),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2666,Z6378,Z2666,Z2666⟩,⟨Z3764,(R Z6967 u44 44),Z3764,Z3764⟩⟩,⟨⟨Z811,(R Z5061 u84 84),Z811,Z811⟩,⟨(R u102 Z1903 102),(R Z5790 u107 107),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u57 Z2945 57),(R Z6562 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4086 u107 107),Z7152,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4141 u84 84),(R Z7217 u28 28),(R u1 Z18 1)⟩,⟨Z873,(R (R (R Z5093 u27 27) u84 84) u107 107),Z873,Z873⟩,⟨(R u7 Z1993 7),Z5894,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2965,Z6652,Z2965,Z2965⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4322 u27 27),(R Z7446 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1104,(R Z5243 u32 32),Z1104,Z1104⟩,⟨Z2310,Z6094,Z2310,Z2310⟩,⟨Z3372,Z6780,Z3372,Z3372⟩⟩,⟨⟨Z436,(R Z4591 u107 107),(R Z7613 u104 104),Z436⟩,⟨(R u31 (R u29 Z1459 29) 31),(R Z5392 u90 90),(R u31 (R u29 Z1459 29) 31),(R u31 (R u29 Z1459 29) 31)⟩,⟨Z2560,(R Z6256 u28 28),Z2560,Z2560⟩,⟨Z3594,Z6881,Z3594,Z3594⟩⟩,⟨⟨Z653,(R Z4956 u27 27),Z7800,Z653⟩,⟨(R Z1813 u107 107),(R Z5627 u32 32),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2716 u84 84),Z6428,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3830,(R Z7029 u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4184 u84 84),(R Z7285 u104 104),(R u65 Z34 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5130 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z2089 57),Z5980,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),(R Z6688 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u15 15) u23 23),(R Z4362 u27 27),(R Z7485 u44 44),(R (R (R u7 Z317 7) u15 15) u23 23)⟩,⟨(R u71 Z1165 71),(R Z5279 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6138,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3425,(R Z6802 u44 44),Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z514 u12 12) u15 15) u27 27),Z4675,(R Z7651 u28 28),(R (R (R Z514 u12 12) u15 15) u27 27)⟩,⟨Z1659,(R (R Z5441 u27 27) u32 32),Z1659,Z1659⟩,⟨(R Z2608 u118 118),Z6302,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3665,Z6899,Z3665,Z3665⟩⟩,⟨⟨Z689,(R Z4993 u107 107),(R Z7837 u44 44),Z689⟩,⟨(R Z1839 u44 44),(R Z5674 u107 107),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2769 u118 118),(R Z6474 u104 104),(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3873,(R Z7072 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4240,Z7340,(R u65 Z66 65)⟩,⟨Z977,(R Z5166 u84 84),Z977,Z977⟩,⟨Z2145,(R Z6016 u44 44),Z2145,Z2145⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6724,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z334,(R Z4452 u32 32),(R (R Z7527 u28 28) u44 44),Z334⟩,⟨(R Z1229 u84 84),(R (R Z5319 u27 27) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6176,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3489,Z6831,Z3489,Z3489⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4906 u27 27) u84 84),(R Z7725 u104 104),(R u76 Z581 76)⟩,⟨Z1726,(R (R Z5476 u27 27) u107 107),Z1726,Z1726⟩,⟨Z2648,Z6344,Z2648,Z2648⟩,⟨Z3722,Z6934,Z3722,Z3722⟩⟩,⟨⟨(R Z754 u95 95),Z5031,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R Z1869 u104 104),(R Z5757 u107 107),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u120 Z2858 120),Z6522,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨(R Z3923 u32 32),Z7121,(R Z3923 u32 32),(R Z3923 u32 32)⟩⟩⟩,⟨⟨⟨Z157,(R (R Z4279 u90 90) u107 107),(R Z7392 u44 44),Z157⟩,⟨Z1072,(R Z5206 u90 90),Z1072,Z1072⟩,⟨Z2188,Z6048,Z2188,Z2188⟩,⟨Z3319,Z6756,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z368 71),Z4495,(R Z7574 u44 44),(R u71 Z368 71)⟩,⟨Z1376,(R Z5357 u90 90),Z1376,Z1376⟩,⟨Z2507,(R Z6216 u104 104),Z2507,Z2507⟩,⟨Z3531,(R Z6859 u44 44),Z3531,Z3531⟩⟩,⟨⟨(R u76 Z597 76),Z4931,(R (R Z7754 u28 28) u104 104),(R u76 Z597 76)⟩,⟨(R u102 Z1756 102),(R Z5592 u32 32),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2674,(R Z6386 u44 44),Z2674,Z2674⟩,⟨Z3780,(R Z6988 u44 44),Z3780,Z3780⟩⟩,⟨⟨(R u1 Z825 1),(R Z5068 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1955 102),(R Z5802 u107 107),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z2949 121),(R Z6610 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4103,Z7156,Z4103,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4150 u84 84),(R Z7244 u44 44),(R u65 Z22 65)⟩,⟨Z878,(R (R Z5098 u27 27) u84 84),Z878,Z878⟩,⟨(R u71 Z2016 71),Z5956,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6660 u44 44),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4334 u27 27) u107 107),(R Z7452 u28 28),(R Z269 u38 38)⟩,⟨Z1110,Z5250,Z1110,Z1110⟩,⟨(R Z2319 u61 61),Z6108,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3378,Z6785,Z3378,Z3378⟩⟩,⟨⟨Z459,(R Z4603 u107 107),(R Z7624 u104 104),Z459⟩,⟨(R u126 Z1541 126),(R Z5404 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2576,Z6272,Z2576,Z2576⟩,⟨Z3620,Z6886,Z3620,Z3620⟩⟩,⟨⟨Z661,(R Z4961 u27 27),(R Z7810 u104 104),Z661⟩,⟨(R Z1817 u107 107),(R Z5639 u32 32),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2729,Z6438,Z2729,Z2729⟩,⟨Z3839,Z7035,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4196 u27 27),(R Z7297 u28 28),(R u1 Z38 1)⟩,⟨(R (R Z942 u23 23) u27 27),(R Z5136 u84 84),(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨(R u57 Z2097 57),Z5988,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6694 u44 44),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4429 u32 32),(R Z7497 u44 44),(R u71 Z321 71)⟩,⟨Z1182,Z5288,Z1182,Z1182⟩,⟨(R u62 (R u48 Z2364 48) 62),(R Z6150 u104 104),(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3443,Z6807,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z520 76),Z4687,(R Z7684 u44 44),(R u76 Z520 76)⟩,⟨(R u1 Z1678 1),(R Z5448 u27 27),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2619,(R Z6312 u28 28),Z2619,Z2619⟩,⟨Z3690,(R Z6913 u44 44),Z3690,Z3690⟩⟩,⟨⟨Z699,Z4998,(R (R Z7845 u44 44) u104 104),Z699⟩,⟨Z1847,Z5681,Z1847,Z1847⟩,⟨(R u62 Z2781 62),Z6482,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3877,(R Z7085 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4254 u27 27) u90 90),(R (R Z7357 u28 28) u104 104),(R u65 Z70 65)⟩,⟨Z986,(R Z5181 u84 84),Z986,Z986⟩,⟨Z2161,Z6024,Z2161,Z2161⟩,⟨(R u126 Z3198 126),Z6733,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4462 u32 32),Z7539,(R u7 Z338 7)⟩,⟨(R u57 Z1245 57),(R (R Z5325 u27 27) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z6184,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3501,Z6837,Z3501,Z3501⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4912 u84 84) u107 107),(R Z7741 u28 28),(R u76 Z585 76)⟩,⟨(R u102 Z1739 102),(R Z5483 u27 27),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2657,Z6354,Z2657,Z2657⟩,⟨Z3739,(R Z6942 u44 44),Z3739,Z3739⟩⟩,⟨⟨(R u76 Z785 76),Z5043,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1888,Z5764,Z1888,Z1888⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z6542 u28 28),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,⟨(R Z4050 u84 84),(R Z7130 u28 28),(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩⟩,⟨⟨⟨Z164,(R Z4289 u90 90),Z7404,Z164⟩,⟨Z1076,(R (R Z5213 u27 27) u107 107),Z1076,Z1076⟩,⟨(R Z2210 u44 44),Z6056,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3324,Z6764,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z392 1),Z4507,(R Z7584 u44 44),(R u1 Z392 1)⟩,⟨(R Z1388 u95 95),(R (R Z5373 u90 90) u107 107),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u57 Z2518 57),Z6224,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,(R Z6864 u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u29 Z618 29),(R (R Z4937 u27 27) u90 90),(R (R (R Z7759 u28 28) u44 44) u104 104),(R u29 Z618 29)⟩,⟨Z1765,(R (R Z5608 u32 32) u107 107),Z1765,Z1765⟩,⟨Z2681,Z6396,Z2681,Z2681⟩,⟨Z3801,(R Z7011 u104 104),Z3801,Z3801⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5075 u32 32) u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z5809 u107 107),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u121 Z2953 121),Z6620,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4115,(R Z7166 u104 104),Z4115,Z4115⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4127 u84 84) u90 90),Z7185,(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R (R Z5082 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1977,Z5830,Z1977,Z1977⟩,⟨(R u121 Z2958 121),(R Z6637 u44 44),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z194,(R Z4295 u90 90),(R Z7418 u104 104),Z194⟩,⟨Z1088,(R Z5220 u27 27),Z1088,Z1088⟩,⟨(R u76 Z2284 76),Z6076,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3337,Z6771,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z421 65),Z4566,(R (R Z7592 u28 28) u104 104),(R u65 Z421 65)⟩,⟨(R Z1393 u95 95),(R Z5380 u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u121 Z2541 121),Z6236,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,(R (R Z6874 u44 44) u104 104),Z3566,Z3566⟩⟩,⟨⟨Z638,(R Z4944 u90 90),(R (R Z7764 u28 28) u44 44),Z638⟩,⟨Z1773,(R Z5615 u32 32),Z1773,Z1773⟩,⟨Z2695,Z6408,Z2695,Z2695⟩,⟨Z3811,Z7019,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4166 u84 84),(R Z7255 u28 28),(R u65 Z27 65)⟩,⟨Z887,(R (R Z5119 u32 32) u84 84),Z887,Z887⟩,⟨(R u71 Z2023 71),Z5966,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z6674 u44 44) u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z290,(R Z4350 u27 27),(R Z7470 u44 44),Z290⟩,⟨(R Z1124 u118 118),(R Z5268 u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2336,Z6120,Z2336,Z2336⟩,⟨Z3386,Z6791,Z3386,Z3386⟩⟩,⟨⟨Z473,Z4628,Z7630,Z473⟩,⟨Z1644,(R (R Z5431 u27 27) u32 32),Z1644,Z1644⟩,⟨Z2585,Z6284,Z2585,Z2585⟩,⟨Z3645,(R Z6891 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z679,(R (R Z4982 u32 32) u107 107),(R Z7824 u104 104),Z679⟩,⟨Z1824,(R Z5663 u107 107),Z1824,Z1824⟩,⟨(R Z2741 u61 61),Z6452,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3860,Z7056,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4214,Z7318,(R u1 Z43 1)⟩,⟨(R Z967 u84 84),(R Z5153 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2117 121),Z6002,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3117,Z6708,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z327 71),(R Z4438 u32 32),(R Z7512 u28 28),(R u71 Z327 71)⟩,⟨Z1210,Z5303,Z1210,Z1210⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6160,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3455,Z6815,Z3455,Z3455⟩⟩,⟨⟨(R u76 Z574 76),Z4702,(R Z7695 u28 28),(R u76 Z574 76)⟩,⟨(R u65 Z1698 65),(R Z5465 u27 27),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,(R Z6330 u104 104),Z2634,Z2634⟩,⟨Z3710,Z6925,Z3710,Z3710⟩⟩,⟨⟨Z704,Z5017,Z704,Z704⟩,⟨Z1858,Z5696,Z1858,Z1858⟩,⟨Z2837,Z6506,Z2837,Z2837⟩,⟨Z3882,Z7100,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4264 u32 32) u90 90),Z7370,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R Z5196 u90 90),Z1023,Z1023⟩,⟨Z2173,Z6034,Z2173,Z2173⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z6744 u44 44),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4480 u107 107),(R Z7559 u104 104),(R u7 Z343 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5346 u32 32) u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6196 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3517,(R (R Z6844 u28 28) u44 44),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z590 76),(R Z4921 u90 90),(R Z7746 u28 28),(R u76 Z590 76)⟩,⟨Z1746,(R Z5497 u27 27),Z1746,Z1746⟩,⟨Z2663,(R Z6364 u28 28),Z2663,Z2663⟩,⟨Z3760,(R Z6961 u28 28),Z3760,Z3760⟩⟩,⟨⟨Z798,(R (R Z5057 u84 84) u90 90),Z798,Z798⟩,⟨(R u102 Z1899 102),Z5779,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z2939 57),(R (R Z6554 u28 28) u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4064 u27 27),(R Z7147 u104 104),(R Z4064 u27 27),(R Z4064 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4137 u32 32) u84 84),(R Z7205 u28 28),(R u1 Z15 1)⟩,⟨Z865,(R (R (R Z5089 u27 27) u32 32) u84 84),Z865,Z865⟩,⟨(R u7 Z1987 7),Z5864,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),Z6646,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4308 u90 90),(R Z7430 u44 44),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1100 u30 30),(R Z5239 u32 32),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2297,(R Z6088 u44 44),Z2297,Z2297⟩,⟨Z3355,(R Z6775 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z428 65),Z4583,(R Z7596 u28 28),(R u65 Z428 65)⟩,⟨(R u76 Z1439 76),(R (R Z5386 u90 90) u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2548 121),Z6248,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3589,(R Z6878 u44 44),Z3589,Z3589⟩⟩,⟨⟨(R Z650 u93 93),(R Z4950 u90 90),(R Z7768 u28 28),(R Z650 u93 93)⟩,⟨Z1790,(R (R Z5621 u32 32) u107 107),Z1790,Z1790⟩,⟨(R u120 Z2704 120),Z6420,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3823,Z7026,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4172 u84 84),Z7275,(R u65 Z31 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5125 u32 32) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z2053 u38 38) u56 56),Z5974,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6682 u104 104),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z294,(R Z4354 u27 27),(R (R Z7479 u44 44) u104 104),Z294⟩,⟨(R Z1128 u118 118),Z5273,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2345,Z6128,Z2345,Z2345⟩,⟨Z3415,(R Z6796 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z484,Z4643,(R (R Z7648 u28 28) u44 44),Z484⟩,⟨(R (R Z1656 u95 95) u128 128),(R (R Z5437 u27 27) u32 32),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,⟨Z2596,Z6296,Z2596,Z2596⟩,⟨Z3656,(R Z6896 u104 104),Z3656,Z3656⟩⟩,⟨⟨Z684,(R Z4987 u32 32),(R Z7829 u44 44),Z684⟩,⟨Z1831,Z5668,Z1831,Z1831⟩,⟨Z2764,Z6466,Z2764,Z2764⟩,⟨Z3864,(R Z7064 u44 44),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4234,Z7326,(R u65 Z63 65)⟩,⟨Z973,(R (R Z5160 u84 84) u107 107),Z973,Z973⟩,⟨(R Z2131 u107 107),(R Z6010 u104 104),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3121,Z6719,Z3121,Z3121⟩⟩,⟨⟨(R u71 Z331 71),(R Z4448 u32 32),(R Z7523 u28 28),(R u71 Z331 71)⟩,⟨(R u120 Z1223 120),(R (R Z5315 u27 27) u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u48 Z2402 48),Z6170,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3470,(R Z6825 u44 44),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z578 76),Z4716,(R Z7714 u44 44),(R u76 Z578 76)⟩,⟨(R u65 Z1704 65),(R Z5471 u27 27),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2645,Z6338,Z2645,Z2645⟩,⟨Z3716,Z6929,Z3716,Z3716⟩⟩,⟨⟨(R u71 Z742 71),(R Z5024 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1865 u104 104),(R Z5753 u107 107),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u120 Z2854 120),(R Z6516 u104 104),(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨(R Z3903 u84 84),(R Z7114 u44 44),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4275 u90 90),Z7380,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1053,(R Z5202 u90 90),Z1053,Z1053⟩,⟨Z2185,Z6042,Z2185,Z2185⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6749,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4490,Z7564,(R u71 Z363 71)⟩,⟨Z1369,(R Z5353 u90 90),Z1369,Z1369⟩,⟨(R (R u48 (R Z2477 u44 44) 48) u64 64),Z6210,(R (R u48 (R Z2477 u44 44) 48) u64 64),(R (R u48 (R Z2477 u44 44) 48) u64 64)⟩,⟨Z3525,Z6856,Z3525,Z3525⟩⟩,⟨⟨(R u76 Z594 76),Z4927,(R Z7751 u28 28),(R u76 Z594 76)⟩,⟨Z1752,(R Z5588 u32 32),Z1752,Z1752⟩,⟨Z2668,Z6380,Z2668,Z2668⟩,⟨Z3775,Z6968,Z3775,Z3775⟩⟩,⟨⟨(R u1 Z814 1),(R Z5063 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1905 102),(R Z5791 u107 107),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u57 Z2946 57),(R Z6564 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4097,(R Z7153 u104 104),Z4097,Z4097⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4142 u84 84),(R Z7222 u104 104),(R u65 Z19 65)⟩,⟨Z875,(R (R Z5094 u27 27) u84 84),Z875,Z875⟩,⟨(R u7 Z1995 7),Z5906,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6654 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4324 u27 27),(R (R Z7448 u28 28) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R Z5245 u32 32),Z1105,Z1105⟩,⟨Z2313,Z6098,Z2313,Z2313⟩,⟨Z3373,Z6781,Z3373,Z3373⟩⟩,⟨⟨Z440,(R Z4592 u107 107),(R Z7614 u44 44),Z440⟩,⟨(R u31 (R u29 Z1461 29) 31),(R Z5393 u90 90),(R u31 (R u29 Z1461 29) 31),(R u31 (R u29 Z1461 29) 31)⟩,⟨Z2564,Z6264,Z2564,Z2564⟩,⟨Z3595,Z6882,Z3595,Z3595⟩⟩,⟨⟨Z654,(R (R Z4957 u27 27) u107 107),Z7801,Z654⟩,⟨Z1814,(R Z5628 u32 32),Z1814,Z1814⟩,⟨Z2719,(R Z6430 u104 104),Z2719,Z2719⟩,⟨Z3833,(R Z7031 u44 44),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z35,(R Z4190 u90 90),(R Z7287 u44 44),Z35⟩,⟨Z917,(R Z5132 u84 84),Z917,Z917⟩,⟨(R u57 Z2091 57),Z5982,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3059 121),(R Z6689 u44 44),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4364 u27 27),Z7490,(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R Z5280 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 Z2354 62),Z6142,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3427,Z6803,Z3427,Z3427⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),Z4676,(R Z7668 u104 104),(R (R Z515 u12 12) u15 15)⟩,⟨(R u1 Z1663 1),(R Z5444 u27 27),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2611 u118 118),Z6304,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3668,Z6900,Z3668,Z3668⟩⟩,⟨⟨Z692,Z4994,(R Z7838 u44 44),Z692⟩,⟨(R Z1842 u44 44),(R Z5675 u107 107),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R Z2770 u118 118),(R Z6476 u104 104),(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3874,Z7075,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4246,Z7346,(R u65 Z67 65)⟩,⟨Z980,(R Z5168 u84 84),Z980,Z980⟩,⟨(R Z2157 u44 44),Z6018,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u62 Z3188 62),(R Z6726 u104 104),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4454 u32 32),(R Z7528 u28 28),(R u7 Z335 7)⟩,⟨Z1235,(R (R Z5321 u27 27) u90 90),Z1235,Z1235⟩,⟨(R u63 (R u48 Z2409 48) 63),Z6178,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3491,(R Z6834 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4908 u32 32) u84 84),(R Z7727 u44 44),(R u76 Z582 76)⟩,⟨Z1732,(R (R Z5477 u27 27) u107 107),Z1732,Z1732⟩,⟨Z2649,Z6346,Z2649,Z2649⟩,⟨Z3733,(R Z6936 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z758,Z5032,Z758,Z758⟩,⟨(R Z1870 u104 104),(R Z5759 u107 107),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2863,Z6524,Z2863,Z2863⟩,⟨(R Z3939 u107 107),(R Z7123 u104 104),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨Z160,(R Z4282 u90 90),(R Z7394 u44 44),Z160⟩,⟨(R Z1073 u93 93),(R (R Z5209 u27 27) u32 32),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2204,Z6050,Z2204,Z2204⟩,⟨Z3321,Z6757,Z3321,Z3321⟩⟩,⟨⟨(R Z386 u104 104),Z4497,Z7575,(R Z386 u104 104)⟩,⟨Z1377,(R Z5358 u90 90),Z1377,Z1377⟩,⟨(R u57 Z2509 57),(R Z6218 u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3534,Z6860,Z3534,Z3534⟩⟩,⟨⟨(R u76 Z598 76),Z4932,(R (R Z7755 u28 28) u44 44),(R u76 Z598 76)⟩,⟨(R u102 Z1757 102),(R Z5593 u32 32),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2675,Z6390,Z2675,Z2675⟩,⟨Z3782,(R (R Z6996 u28 28) u104 104),Z3782,Z3782⟩⟩,⟨⟨(R u1 Z827 1),(R Z5069 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1957 102),(R Z5803 u107 107),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2950 121),(R Z6612 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4106,(R Z7158 u104 104),Z4106,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4154 u84 84) u107 107),(R Z7249 u28 28),(R u65 Z23 65)⟩,⟨Z879,(R (R Z5100 u27 27) u84 84),Z879,Z879⟩,⟨(R u71 Z2018 71),Z5958,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6664,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4336 u27 27) u107 107),Z7461,(R Z270 u38 38)⟩,⟨Z1113,Z5252,Z1113,Z1113⟩,⟨(R Z2320 u61 61),Z6110,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3380,Z6786,Z3380,Z3380⟩⟩,⟨⟨(R Z461 u12 12),(R Z4605 u107 107),(R Z7625 u104 104),(R Z461 u12 12)⟩,⟨(R u126 Z1542 126),(R Z5406 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2579,(R Z6276 u104 104),Z2579,Z2579⟩,⟨Z3633,Z6887,Z3633,Z3633⟩⟩,⟨⟨Z663,(R Z4962 u27 27),(R Z7812 u44 44),Z663⟩,⟨Z1818,(R Z5641 u32 32),Z1818,Z1818⟩,⟨Z2731,Z6440,Z2731,Z2731⟩,⟨Z3840,Z7046,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4203 u32 32),Z7300,(R u1 Z39 1)⟩,⟨(R (R Z943 u23 23) u27 27),(R (R Z5148 u84 84) u107 107),(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨(R u57 Z2099 57),(R Z5990 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6696 u44 44),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4431 u32 32),Z7498,(R u71 Z322 71)⟩,⟨(R (R Z1203 u23 23) u32 32),Z5290,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨(R u62 Z2367 62),(R Z6152 u104 104),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3446,(R Z6808 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u76 Z522 76),Z4688,Z7686,(R u76 Z522 76)⟩,⟨(R u65 Z1689 65),(R Z5449 u27 27),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2620,Z6318,Z2620,Z2620⟩,⟨Z3691,Z6916,Z3691,Z3691⟩⟩,⟨⟨Z700,Z5000,(R Z7846 u104 104),Z700⟩,⟨Z1848,Z5682,Z1848,Z1848⟩,⟨(R u62 Z2790 62),Z6484,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3878,Z7088,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4255 u27 27) u90 90),(R (R Z7358 u28 28) u44 44),(R u65 Z71 65)⟩,⟨Z989,(R Z5185 u84 84),Z989,Z989⟩,⟨(R Z2162 u44 44),Z6026,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u126 Z3199 126),(R Z6738 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4463 u32 32),(R Z7547 u104 104),(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),(R (R Z5340 u32 32) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2449 u107 107) u112 112),Z6186,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3503,(R Z6840 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z586 76),(R Z4913 u84 84),(R Z7742 u28 28),(R u76 Z586 76)⟩,⟨Z1740,(R Z5484 u27 27),Z1740,Z1740⟩,⟨Z2658,Z6356,Z2658,Z2658⟩,⟨Z3741,Z6947,Z3741,Z3741⟩⟩,⟨⟨Z787,Z5045,Z787,Z787⟩,⟨(R Z1893 u38 38),Z5766,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z6546 u28 28),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨Z4054,(R (R Z7132 u28 28) u104 104),Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4290 u90 90),(R Z7406 u104 104),(R Z165 u12 12)⟩,⟨Z1077,(R Z5214 u27 27),Z1077,Z1077⟩,⟨(R Z2212 u44 44),Z6060,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3325,Z6765,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z398 1),Z4508,Z7586,(R u1 Z398 1)⟩,⟨(R Z1389 u95 95),(R Z5374 u90 90),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u57 Z2521 57),Z6226,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3550,(R Z6865 u44 44),Z3550,Z3550⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4939 u32 32) u90 90),(R (R Z7760 u28 28) u104 104),(R Z621 u15 15)⟩,⟨Z1767,(R Z5609 u32 32),Z1767,Z1767⟩,⟨Z2682,Z6398,Z2682,Z2682⟩,⟨Z3803,(R Z7012 u44 44),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5076 u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z5812 u107 107),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u121 Z2954 121),Z6622,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4116,(R Z7167 u44 44),Z4116,Z4116⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39947 ok39947)
