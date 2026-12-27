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
private def s41394 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490125) (lf 90117) (lf 90117)) (node (lf 106113677893777) (lf 9150566931048665137180) (lf 106113677893777) (lf 106113677893777)) (node (lf 14295867589) (lf 9150566961834990714964) (lf 14295867589) (lf 14295867589)) (node (lf 9445746397716005191888) (lf 7305793443383040573466) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 80999653353768227677749252) (lf 9060024331) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926672416811) (lf 1117012562409111592) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912724082829) (lf 7453178237092054122508) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976913) (lf 7969885242734605287460) (lf 7449976913) (lf 7449976913))) (node (node (lf 14161191059) (lf 4832313355) (lf 14161191059) (lf 14161191059)) (node (lf 864788446912544912) (lf 7527136373262611120182) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569875) (lf 7010483405318030360596) (lf 14698569875) (lf 14698569875)) (node (lf 1810621) (lf 1044942878038360132) (lf 1810621) (lf 1810621))) (node (node (lf 10477894764999764770828) (lf 136348502573176) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 69823350956063) (lf 1117019159478976570) (lf 69823350956063) (lf 69823350956063)) (node (lf 121510733439179) (lf 6051252714582900473878) (lf 121510733439179) (lf 121510733439179)) (lf 3162407))) (node (node (node (lf 1204359) (lf 3539291) (lf 1204359) (lf 1204359)) (node (lf 12013838499) (lf 1116987273641295912) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 101164466003980) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118798886) (lf 8560036935707285307424) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 647185) (lf 1116978478555529244) (lf 647185) (lf 647185)) (node (lf 103915460059277) (lf 819749698637578284) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449747535) (lf 7674593209172499939340) (lf 7449747535) (lf 7449747535)) (node (lf 974899) (lf 1044936279760633894) (lf 974899) (lf 974899))) (node (node (lf 85771907383428) (lf 954868679756480523) (lf 85771907383428) (lf 85771907383428)) (node (lf 1499191) (lf 8265060179407863906358) (lf 1499191) (lf 1499191)) (node (lf 972894631594852500) (lf 7231871355800711905300) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3318163) (lf 1044957171689521246) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682645) (lf 7822194192156302082076) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581121) (lf 8265096213702441074752) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 6494001593950499291158) (lf 15101305037) (lf 15101305037)) (lf 3391797))) (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912192706764834) (lf 119852807700520) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1663051) (lf 5903624713299868942348) (lf 1663051) (lf 1663051)) (node (lf 1108016365720617126) (lf 7969876233336327274528) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1302663) (lf 119852807553035) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 918828887084433452) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 7674728317161321299980) (lf 16040845519) (lf 16040845519)) (node (lf 8523800631) (lf 7674728333653995716650) (lf 8523800631) (lf 8523800631))) (node (node (lf 270359) (lf 9060728904) (lf 270359) (lf 270359)) (node (lf 100617327796375) (lf 105557948629050) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577519767) (lf 891813891221798932) (lf 16577519767) (lf 16577519767)) (node (lf 3293453) (lf 8781623067663315697738) (lf 3293453) (lf 3293453))) (node (node (lf 2080595991) (lf 85766739279900) (lf 2080595991) (lf 2080595991)) (node (lf 106115557171361) (lf 1117004865827602504) (lf 106115557171361) (lf 106115557171361)) (node (lf 12913288357382577569822) (lf 972878684648833046) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3244351))) (node (node (node (lf 335889) (lf 3539321) (lf 335889) (lf 335889)) (node (lf 3288670245) (lf 126450682888232) (lf 3288670245) (lf 3288670245)) (node (lf 8043708269824413548682) (lf 5903633720499123699724) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15973564586) (lf 7969741127546529169444) (lf 15973564586) (lf 15973564586))) (node (node (lf 5436088337) (lf 1035922479140667403) (lf 5436088337) (lf 5436088337)) (node (lf 26941189365801) (lf 8265123224305089069100) (lf 26941189365801) (lf 26941189365801)) (node (lf 1008921229322190992) (lf 7231799298206673846292) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 136905775456441) (lf 7674737344151785357360) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85232590831888008332066826) (lf 1117009263874179083) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16644571321) (lf 981896874993221690) (lf 16644571321) (lf 16644571321)) (node (lf 8120967257) (lf 7969885233938512265236) (lf 8120967257) (lf 8120967257)) (lf 3522841)) (node (node (lf 8191210140627843104918) (lf 981870486714122268) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5570617411) (lf 136347898544200) (lf 5570617411) (lf 5570617411)) (node (lf 1585320401457250336) (lf 8560289131788860375062) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3211591)))) (node (node (node (node (lf 155659) (lf 3342673) (lf 155659) (lf 155659)) (node (lf 1008894837821505680) (lf 1008892086894460956) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 954875284410613892) (lf 1008922873220038740) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9445746397715736690848) (lf 7969930273233320935450) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 112710479126669) (lf 864776894657298443) (lf 112710479126669) (lf 112710479126669)) (node (lf 59926672416805) (lf 123153758814248) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724033677) (lf 8781343810401557757964) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449747505) (lf 828759099599880230) (lf 7449747505) (lf 7449747505))) (node (node (lf 12013756563) (lf 116557292929082) (lf 12013756563) (lf 12013756563)) (node (lf 450611) (lf 8486367065097252634678) (lf 450611) (lf 450611)) (node (lf 1531272257522515988) (lf 7969714097152671875092) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 14093884496544902529086) (lf 972886383511928902) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1279039888305586188) (lf 85765799608348) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 69823216672799) (lf 954868679756546112) (lf 69823216672799) (lf 69823216672799)) (node (lf 122610245001371) (lf 7010483406417541988374) (lf 122610245001371) (lf 122610245001371)) (lf 3309863))) (node (node (node (lf 1335435) (lf 3277151) (lf 1335435) (lf 1335435)) (node (lf 801734203301724323) (lf 100060390408232) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 5436416071) (lf 101165002874900) (lf 5436416071) (lf 5436416071)) (node (lf 131407277777063) (lf 855785095008075808) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 385055) (lf 94567060045864) (lf 385055) (lf 385055)) (node (lf 103915460010125) (lf 954857684640153644) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989319) (lf 828759097855049740) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 7969876236634862157862) (lf 811059) (lf 811059))) (node (node (lf 954848892909928580) (lf 1035933474257109003) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437512784544503578646) (lf 8265096208204882935862) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967054535) (lf 7969741118750436147220) (lf 14967054535) (lf 14967054535)) (node (lf 3482023) (lf 7969885260326791331908) (lf 3482023) (lf 3482023))) (node (node (lf 121506572181645) (lf 774704906270769180) (lf 121506572181645) (lf 121506572181645)) (node (lf 1441187619047604256) (lf 8265123235300205346880) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14832738461) (lf 7969741119849947774998) (lf 14832738461) (lf 14832738461)) (lf 3522869))) (node (node (node (lf 4630814725) (lf 3457393) (lf 4630814725) (lf 4630814725)) (node (lf 127005875298467) (lf 105557948629032) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175202411205714526218) (lf 6493920523659648335884) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7047274537) (lf 7969885240535582031904) (lf 7047274537) (lf 7047274537))) (node (node (lf 1695903) (lf 126452897726504) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 1035922479140896812) (lf 7449600047) (lf 7449600047)) (node (lf 6510223439) (lf 7969903243938975268876) (lf 6510223439) (lf 6510223439)) (node (lf 16712130743) (lf 855785096081817648) (lf 16712130743) (lf 16712130743))) (node (node (lf 5972959253) (lf 1008918473160097803) (lf 5972959253) (lf 5972959253)) (node (lf 7010591510958326464662) (lf 1008911876090232890) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108004269683425430) (lf 999900282278887444) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3244303) (lf 8560289168072744091736) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 1008892084880883740) (lf 6375596055) (lf 6375596055)) (node (lf 141300197695649) (lf 1035944469373550664) (lf 141300197695649) (lf 141300197695649)) (node (lf 15101321423) (lf 7305793441184017317910) (lf 15101321423) (lf 15101321423)) (lf 3375425))) (node (node (node (lf 1188989886728896516) (lf 3391869) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 1400875) (lf 981896874993221672) (lf 1400875) (lf 1400875)) (node (lf 59928551710789) (lf 828744804203675660) (lf 59928551710789) (lf 59928551710789)) (node (lf 892973) (lf 828759099465662500) (lf 892973) (lf 892973))) (node (node (lf 14026940557) (lf 864791188308672523) (lf 14026940557) (lf 14026940557)) (node (lf 3288703017) (lf 9150620983040286703660) (lf 3288703017) (lf 3288703017)) (node (lf 123159329734800) (lf 8191029990041315360788) (lf 123159329734800) (lf 123159329734800)) (node (lf 136904835801273) (lf 7969930285327948841008) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 120407060603027) (lf 1035947767908483083) (lf 120407060603027) (lf 120407060603027)) (node (lf 11585104751532957843482) (lf 981901273039798330) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16711950553) (lf 7969903248337021779988) (lf 16711950553) (lf 16711950553)) (lf 3277083)) (node (node (lf 4362346527) (lf 85770363273244) (lf 4362346527) (lf 4362346527)) (node (lf 13624729795) (lf 9150539935839179931724) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179345) (lf 7969714100451206758426) (lf 123710025179345) (lf 123710025179345)) (lf 3342663)))) (node (node (node (node (lf 548883) (lf 3473749) (lf 548883) (lf 548883)) (node (lf 1008911880453062800) (lf 94561892663336) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12027736546106405347394) (lf 9150593986731289870426) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 1900708) (lf 6125057710773940551712) (lf 1900708) (lf 1900708))) (node (node (lf 112711552966797) (lf 954848891969896476) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068532859376786292748) (lf 819749694074175532) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 936861435992506508) (lf 7453205258689818394636) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7047094321) (lf 8560081975002093977638) (lf 7047094321) (lf 7047094321))) (node (node (lf 1946329107) (lf 136348502523962) (lf 1946329107) (lf 1946329107)) (node (lf 3959873587) (lf 954863182198407222) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530389) (lf 6493992585651732906004) (lf 119311307530389) (lf 119311307530389)) (node (lf 17249018049) (lf 936859785516154954) (lf 17249018049) (lf 17249018049))) (node (node (lf 121506840682651) (lf 954848888546983964) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691372719) (lf 1116998268757803072) (lf 106115691372719) (lf 106115691372719)) (node (lf 999920078253801626) (lf 7969714098252183502870) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244331))) (node (node (node (lf 1597603) (lf 3408225) (lf 1597603) (lf 1597603)) (node (lf 11611185315) (lf 1008906378532012072) (lf 11611185315) (lf 11611185315)) (node (lf 5436416069) (lf 101166210834470) (lf 5436416069) (lf 5436416069)) (node (lf 135805726941383) (lf 936849888300892192) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187979) (lf 3892641803) (lf 1187979) (lf 1187979)) (node (lf 846771849111306380) (lf 94566456180780) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027448519) (lf 891813890684928012) (lf 14027448519) (lf 14027448519)) (node (lf 2023603) (lf 7969930279830390702118) (lf 2023603) (lf 2023603))) (node (node (lf 3691241495) (lf 112155286896651) (lf 3691241495) (lf 3691241495)) (node (lf 101717107957911) (lf 9150566945342316298294) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564253847) (lf 7969759133148945661972) (lf 14564253847) (lf 14564253847)) (node (lf 3178761) (lf 8191291225207982391364) (lf 3178761) (lf 3178761))) (node (node (lf 8117414157133615939724) (lf 7527091322972686172188) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691421857) (lf 1008911878103760960) (lf 106115691421857) (lf 106115691421857)) (node (lf 69825498701903) (lf 828759098526138390) (lf 69825498701903) (lf 69825498701903)) (lf 3522871))) (node (node (node (lf 11074183301) (lf 3359091) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981061849222) (lf 1008911876090232872) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893214411) (lf 7305577262904345001996) (lf 13893214411) (lf 13893214411)) (node (lf 8121032745) (lf 8560226086891635212320) (lf 8121032745) (lf 8121032745))) (node (node (lf 139277) (lf 136347495235595) (lf 139277) (lf 139277)) (node (lf 16040468655) (lf 8043699245025388494892) (lf 16040468655) (lf 16040468655)) (node (lf 5436448785) (lf 8191327223218675843084) (lf 5436448785) (lf 5436448785)) (node (lf 2039929) (lf 972878686393663536) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 112159246762060) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 112155286896698) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332425) (lf 7969849205141493235732) (lf 53332287332425) (lf 53332287332425)) (lf 3162391)) (node (node (lf 12819112095) (lf 7527136358968959959068) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933595545760) (lf 1035947767908483144) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1008928926708908190) (lf 7674737329858134196246) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3506497))) (node (node (node (lf 352267) (lf 3506557) (lf 352267) (lf 352267)) (node (lf 10994520702000933650442) (lf 112158642372648) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 59928820162573) (lf 7969669056758351577100) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927727) (lf 8560081973902582349860) (lf 7449927727) (lf 7449927727))) (node (node (lf 936845490254913676) (lf 954863185621057590) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 3288670225) (lf 918834384642457654) (lf 3288670225) (lf 3288670225)) (node (lf 1745107) (lf 6125012668180596998164) (lf 1745107) (lf 1745107)) (node (lf 1121531562716496056) (lf 936853188446388286) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 981871590655615114) (lf 1035951066443415563) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12684992669) (lf 116556688949306) (lf 12684992669) (lf 12684992669)) (node (lf 52232909905995) (lf 8781587009179482718228) (lf 52232909905995) (lf 52232909905995)) (lf 3440925)) (node (node (lf 53328528777233) (lf 918820094346887196) (lf 53328528777233) (lf 53328528777233)) (node (lf 1613893) (lf 9150566957436944203852) (lf 1613893) (lf 1613893)) (node (lf 141302345490593) (lf 7969786158045244817434) (lf 141302345490593) (lf 141302345490593)) (lf 3162443)))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1138821) (lf 1138821)) (node (lf 2886000675) (lf 954857684640038952) (lf 2886000675) (lf 2886000675)) (node (lf 13893165251) (lf 9150621011627589025888) (lf 13893165251) (lf 13893165251)) (node (lf 61029942616135) (lf 6494001599448057430048) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7527046286980976582794) (lf 1008892084880637963) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 103915728511147) (lf 7822239236948668891180) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695823) (lf 7969732107153134878732) (lf 1695823) (lf 1695823)) (node (lf 1657385142991847472) (lf 909828290939273254) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 5704491029) (lf 9329164346) (lf 5704491029) (lf 5704491029)) (node (lf 20669939748) (lf 1116992771199664182) (lf 20669939748) (lf 20669939748)) (node (lf 119311307415701) (lf 8191093040436098662420) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195139) (lf 1044949475108126800) (lf 3195139) (lf 3195139))) (node (node (lf 103914386186381) (lf 1116978477548240924) (lf 103914386186381) (lf 103914386186381)) (node (lf 105565935550622) (lf 8265060184905422045248) (lf 105565935550622) (lf 105565935550622)) (node (lf 14832853205) (lf 6493992586751244533782) (lf 14832853205) (lf 14832853205)) (lf 3457325))) (node (node (node (lf 172037) (lf 3539297) (lf 172037) (lf 172037)) (node (lf 56628540153895) (lf 105557411708968) (lf 56628540153895) (lf 56628540153895)) (node (lf 5973352521) (lf 118759604838488) (lf 5973352521) (lf 5973352521)) (node (lf 1108016365787996358) (lf 1071957877122252832) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 1695889) (lf 9328721960) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 8043645201829859950636) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 999900281742016524) (lf 14966972619) (lf 14966972619)) (node (lf 8523817079) (lf 828759099868315690) (lf 8523817079) (lf 8523817079))) (node (node (lf 819742003734659206) (lf 126452897726536) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802102669479) (lf 1008906380545622070) (lf 135802102669479) (lf 135802102669479)) (node (lf 14161600663) (lf 7969786154746709934100) (lf 14161600663) (lf 14161600663)) (node (lf 3178765) (lf 8191291226307494019142) (lf 3178765) (lf 3178765))) (node (node (lf 2214846491) (lf 8486322014807327686684) (lf 2214846491) (lf 2214846491)) (node (lf 106115691323553) (lf 954875276826345544) (lf 106115691323553) (lf 106115691323553)) (node (lf 12913153249393756454942) (lf 855785094336987158) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3473723))) (node (node (node (lf 1368199) (lf 3424633) (lf 1368199) (lf 1368199)) (node (lf 2751782949) (lf 112155286896680) (lf 2751782949) (lf 2751782949)) (node (lf 120410416439491) (lf 8191020978444014092300) (lf 120410416439491) (lf 120410416439491)) (node (lf 16644907238) (lf 6494001601647080685604) (lf 16644907238) (lf 16644907238))) (node (node (lf 270353) (lf 864785690750451723) (lf 270353) (lf 270353)) (node (lf 12819226791) (lf 8043735273822407524396) (lf 12819226791) (lf 12819226791)) (node (lf 101553310987325458780586000) (lf 6124994653782087483412) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 206716307046488) (lf 7674701315354766327856) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 50029725442067) (lf 1008922874092453972) (lf 50029725442067) (lf 50029725442067)) (node (lf 136352328261814) (lf 126450682888250) (lf 136352328261814) (lf 136352328261814)) (node (lf 5973385289) (lf 7674728321559367811092) (lf 5973385289) (lf 5973385289)) (lf 3293463)) (node (node (lf 14966579355) (lf 9150449837458353291292) (lf 14966579355) (lf 14966579355)) (node (lf 1597507) (lf 1117015860944044104) (lf 1597507) (lf 1597507)) (node (lf 53332689952801) (lf 7969930271034297679894) (lf 53332689952801) (lf 53332689952801)) (lf 3195205))) (node (node (node (lf 1400971) (lf 3408255) (lf 1400971) (lf 1400971)) (node (lf 783720904639398026) (lf 1117009263874179112) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12249124496039062568972) (lf 6272586616372495335436) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040911055) (lf 972878685588357156) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812127763) (lf 1116992772206690358) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766673) (lf 1035927976698921014) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794259) (lf 6051252713483388846100) (lf 1794259) (lf 1794259)) (node (lf 1007725) (lf 909834889216999492) (lf 1007725) (lf 1007725))) (node (node (lf 18143888236565) (lf 1117019160485757030) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244527) (lf 119855223881786) (lf 35738356244527) (lf 35738356244527)) (node (lf 12765696389844702937114) (lf 8560289130689348747284) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3178785)) (node (node (lf 87046201075363972919820304) (lf 9150539909450900865052) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 11953832472922519257092) (lf 1008918475173527628) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 141302345441489) (lf 972878684917268506) (lf 141302345441489) (lf 141302345441489)) (lf 3375437))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 155653) (lf 155653)) (node (lf 123705863938193) (lf 981870489130188828) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747289221) (lf 981901275455766612) (lf 117111747289221) (lf 117111747289221)) (node (lf 8302034753247350751392) (lf 7969885237237047148570) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 81000833945388945089052676) (lf 9060286475) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 119855223881768) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849541) (lf 7674539165976971395084) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449976881) (lf 7969930278730879074340) (lf 7449976881) (lf 7449976881))) (node (node (lf 10403111059) (lf 112159246352442) (lf 10403111059) (lf 10403111059)) (node (lf 105564995960976) (lf 7822284278442500816950) (lf 105564995960976) (lf 105564995960976)) (node (lf 1744981) (lf 7231844334202947633172) (lf 1744981) (lf 1744981)) (node (lf 17181671612) (lf 1071964475802632260) (lf 17181671612) (lf 17181671612))) (node (node (lf 1279039888305635348) (lf 136347898544139) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 69823216705591) (lf 126452293746746) (lf 69823216705591) (lf 69823216705591)) (node (lf 121510733439131) (lf 6125039690877872898070) (lf 121510733439131) (lf 121510733439131)) (lf 3211559))) (node (node (node (lf 1335431) (lf 3162463) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 94566456066088) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964805) (lf 909804098797781004) (lf 48933166964805) (lf 48933166964805)) (node (lf 108203214755541699262988326) (lf 828759099197227040) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 253963) (lf 1116978477548142603) (lf 253963) (lf 253963)) (node (lf 103915728511141) (lf 864785690750566444) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302214727) (lf 828755799320117260) (lf 5302214727) (lf 5302214727)) (node (lf 1007699) (lf 1071957877524906022) (lf 1007699) (lf 1007699))) (node (node (lf 954848892909928580) (lf 954868683447631936) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638307581975) (lf 9150503894947532996662) (lf 34638307581975) (lf 34638307581975)) (node (lf 990909030104334484) (lf 7305658332095684329492) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3350935) (lf 7305793463174249873470) (lf 3350935) (lf 3350935))) (node (node (lf 103914654638221) (lf 8043555121041219354652) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738356162593) (lf 8486457142587358347328) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101304989) (lf 828753600967917590) (lf 15101304989) (lf 15101304989)) (lf 3424565))) (node (node (node (lf 4630618117) (lf 3342703) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912193109426215) (lf 123151745237032) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 50033081294923) (lf 6051198665889813790732) (lf 50033081294923) (lf 50033081294923)) (node (lf 1908841) (lf 8191237162221244547104) (lf 1908841) (lf 1908841))) (node (node (lf 1433735) (lf 123154362794024) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 954857684640268332) (lf 7449468971) (lf 7449468971)) (node (lf 1712209) (lf 7969876222341210996748) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 7674737340853250474026) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972959255) (lf 8456306699) (lf 5972959255) (lf 5972959255)) (node (lf 105015642742935) (lf 918839882200645690) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568621060294) (lf 909828289731313684) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3326221) (lf 8191327260602071187536) (lf 3326221) (lf 3326221))) (node (node (lf 4228112411) (lf 918820090991296540) (lf 4228112411) (lf 4228112411)) (node (lf 106115557105825) (lf 112158642372680) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101321435) (lf 1044936278686892054) (lf 15101321435) (lf 15101321435)) (lf 3277119))) (node (node (node (lf 598033) (lf 3187075) (lf 598033) (lf 598033)) (node (lf 57727649128485) (lf 136347495497768) (lf 57727649128485) (lf 57727649128485)) (node (lf 1679437) (lf 6051207673089068548108) (lf 1679437) (lf 1679437)) (node (lf 1654954) (lf 8560036937906308562980) (lf 1654954) (lf 1654954))) (node (node (lf 5436219409) (lf 1116987273641295883) (lf 5436219409) (lf 5436219409)) (node (lf 3288719401) (lf 9150566939844758159404) (lf 3288719401) (lf 3288719401)) (node (lf 114912791199888) (lf 7305586274501646270484) (lf 114912791199888) (lf 114912791199888)) (node (lf 141303956185305) (lf 7969885249331675054128) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 85232590957989897410068490) (lf 116557293273172) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576050203) (lf 1008918473160097850) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901705) (lf 8191246162823429537812) (lf 8120901705) (lf 8120901705)) (lf 3162395)) (node (node (lf 1318945) (lf 1008892084880998428) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 8043735291414593568844) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401054597152) (lf 6051252716781923729434) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3227975)))) (node (node (node (node (lf 286731) (lf 3375445) (lf 286731) (lf 286731)) (node (lf 1008911880453079196) (lf 9150620974244193681436) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1630279) (lf 9150621005030519259220) (lf 1630279) (lf 1630279)) (node (lf 9445746396616225063072) (lf 8560226083593100328986) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 112711552868493) (lf 864776899690758172) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926403915789) (lf 1117019159478976552) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301325) (lf 6051252709085342334988) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315726417) (lf 7305703377987562766374) (lf 7315726417) (lf 7315726417))) (node (node (lf 14161240211) (lf 116553870163979) (lf 14161240211) (lf 14161240211)) (node (lf 483379) (lf 9150449851752004452406) (lf 483379) (lf 483379)) (node (lf 1531270608053633044) (lf 8191075026037589147668) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 14093884496544902398014) (lf 999907981276201030) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88521223397525) (lf 864776894657396764) (lf 88521223397525) (lf 88521223397525)) (node (lf 96111964126363120197550110) (lf 981890277923422272) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 120410684874907) (lf 7231844335302459260950) (lf 120410684874907) (lf 120410684874907)) (lf 3326247))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 918834384642424872) (lf 1351717) (lf 1351717)) (node (lf 5973286983) (lf 972858891627593748) (lf 5973286983) (lf 5973286983)) (node (lf 135805324288199) (lf 882806692772347936) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 647199) (lf 94560953106443) (lf 647199) (lf 647199)) (node (lf 846773498580123812) (lf 981879282807029804) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449731143) (lf 7969786150348663422988) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 7674737338654227218470) (lf 679987) (lf 679987))) (node (node (lf 116558702747780) (lf 1116998268757737483) (lf 116558702747780) (lf 116558702747780)) (node (lf 11437512780695877238806) (lf 9150539923744552026166) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16577716441) (lf 8191102047635353419796) (lf 16577716441) (lf 16577716441)) (node (lf 3514795) (lf 8191246189211708604484) (lf 3514795) (lf 3514795))) (node (node (lf 6936696433977169445004) (lf 819740897981153308) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 175926222913568) (lf 9150566950839874437184) (lf 175926222913568) (lf 175926222913568)) (node (lf 8265136760400524181660) (lf 8191102048734865047574) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3359031))) (node (node (node (lf 10000375941) (lf 3482023) (lf 10000375941) (lf 10000375941)) (node (lf 127005875364007) (lf 918839882200645672) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175256455500821782538) (lf 828743704692031500) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 66527500754985) (lf 8560181050895361425440) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1695919) (lf 126450682626059) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 1116987273641525292) (lf 11879702699) (lf 11879702699)) (node (lf 53331750395977) (lf 8191264172823892541452) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023655) (lf 882806693846089776) (lf 2023655) (lf 2023655))) (node (node (lf 729109) (lf 1035940071326973963) (lf 729109) (lf 729109)) (node (lf 9076653869361651925158) (lf 1035933474257109050) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568620961942) (lf 1044936278552674324) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3260687) (lf 8781695132953935151192) (lf 3260687) (lf 3260687))) (node (node (lf 6375858207) (lf 1116978477548388380) (lf 6375858207) (lf 6375858207)) (node (lf 141300197630113) (lf 1117009263874179144) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101321375) (lf 7674728322658879438870) (lf 15101321375) (lf 15101321375)) (lf 3408193))) (node (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 1008918473160097832) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 7305586270103599759372) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 7305703376888051138596) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879587985) (lf 100064618414134) (lf 11879587985) (lf 11879587985)) (node (lf 4362477613) (lf 1116987274044571692) (lf 4362477613) (lf 4362477613)) (node (lf 1728595) (lf 8559964871516177481748) (lf 1728595) (lf 1728595)) (node (lf 1153058410315186392) (lf 8560226095687728234544) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 120407194820755) (lf 1117012562409111563) (lf 120407194820755) (lf 120407194820755)) (node (lf 11585104749883086422042) (lf 1008922871206674490) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 136904298930389) (lf 7969930269934786052116) (lf 136904298930389) (lf 136904298930389)) (lf 3293467)) (node (node (lf 2214830097) (lf 7822338307344378200092) (lf 2214830097) (lf 2214830097)) (node (lf 14161600707) (lf 954875279644983372) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179297) (lf 828753601236353050) (lf 123710025179297) (lf 123710025179297)) (lf 3424585)))) (node (node (node (node (lf 548899) (lf 3490133) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 864785690750451752) (lf 1335331) (lf 1335331)) (node (lf 1468229558448218178) (lf 1008926171754922074) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 15570862244) (lf 6493992592248802672672) (lf 15570862244) (lf 15570862244))) (node (node (lf 6346382602072256233604) (lf 954848888546885643) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068532857727317475340) (lf 7084369473998944649260) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 990906280989769868) (lf 7969714092754625363980) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1657385143260479568) (lf 855785095410728998) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 237589) (lf 136347495383051) (lf 237589) (lf 237589)) (node (lf 12282388643) (lf 981884780365283382) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 7305649324896429572116) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248821441) (lf 1044946176573243466) (lf 17248821441) (lf 17248821441))) (node (node (lf 86322065875085) (lf 981870486713860124) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691372703) (lf 105561572573248) (lf 106115691372703) (lf 106115691372703)) (node (lf 990912328639266970) (lf 8191075027137100775446) (lf 990912328639266970) (lf 990912328639266970)) (lf 3309867))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 1035927976698888232) (lf 11611185285) (lf 11611185285)) (node (lf 5973286981) (lf 101166881923120) (lf 5973286981) (lf 5973286981)) (node (lf 135805726941351) (lf 972878685319921696) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187975) (lf 105562176487464) (lf 1187975) (lf 1187975)) (node (lf 846773498580074636) (lf 864785691287486508) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966989007) (lf 909828289194442764) (lf 14966989007) (lf 14966989007)) (node (lf 1728691) (lf 8560226090190170095654) (lf 1728691) (lf 1728691))) (node (node (lf 1252030385236402194) (lf 116557292929096) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 105015777091751) (lf 981884782781349942) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577667223) (lf 828759098391920660) (lf 16577667223) (lf 16577667223)) (node (lf 3211529) (lf 8560226106682844512324) (lf 3211529) (lf 3211529))) (node (node (lf 8117414155484147122316) (lf 7822239228152575868956) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691389105) (lf 9150620994035402981440) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825498701855) (lf 7305703369191469744150) (lf 69825498701855) (lf 69825498701855)) (lf 3359035))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981531652230) (lf 1035933474257109032) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410282221763) (lf 7453151215494289850380) (lf 120410282221763) (lf 120410282221763)) (node (lf 7047028777) (lf 8191327234213792120864) (lf 7047028777) (lf 7047028777))) (node (node (lf 2214731789) (lf 8456044555) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 8265060173910305767468) (lf 11745452199) (lf 11745452199)) (node (lf 6510223433) (lf 8560262104693537964044) (lf 6510223433) (lf 6510223433)) (node (lf 1693419988264484952) (lf 999900284157935664) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 32437673631771) (lf 112158642372619) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653868811560468630) (lf 116553870278714) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769429) (lf 8191210134026410508308) (lf 66526963769429) (lf 66526963769429)) (lf 3211543)) (node (node (lf 14966595743) (lf 7822284264148849655836) (lf 14966595743) (lf 14966595743)) (node (lf 9445602264933595480224) (lf 1117012562409111624) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1843297) (lf 7969885235038023893014) (lf 1843297) (lf 1843297)) (lf 3522881))) (node (node (node (lf 614411) (lf 3539325) (lf 614411) (lf 614411)) (node (lf 11745468587) (lf 981901273039798312) (lf 11745468587) (lf 11745468587)) (node (lf 12249124497688531386436) (lf 5903651734897633214476) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735119) (lf 855785095276511268) (lf 8523735119) (lf 8523735119))) (node (node (lf 1204243) (lf 1008906381149601846) (lf 1204243) (lf 1204243)) (node (lf 4362477585) (lf 954863182198292534) (lf 4362477585) (lf 4362477585)) (node (lf 14698586323) (lf 828747003763834900) (lf 14698586323) (lf 14698586323)) (node (lf 1040507) (lf 972881985465417790) (lf 1040507) (lf 1040507))) (node (node (lf 981870491076804746) (lf 1117015860944044043) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 105565801250972) (lf 1008926169741606970) (lf 105565801250972) (lf 105565801250972)) (node (lf 52232909840411) (lf 8191327227616722354196) (lf 52232909840411) (lf 52232909840411)) (lf 3473693)) (node (node (lf 53330676293661) (lf 8043735265026314502172) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734412161093) (lf 981896877409255500) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890961617) (lf 882806692369694746) (lf 123709890961617) (lf 123709890961617)) (lf 3195211)))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 1204357) (lf 1204357)) (node (lf 3422904355) (lf 981879282806915112) (lf 3422904355) (lf 3422904355)) (node (lf 15503777987) (lf 1117015861346893920) (lf 15503777987) (lf 15503777987)) (node (lf 61029942616103) (lf 828753601639006240) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7527046286980775231620) (lf 1008892087766876188) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390292621) (lf 8043600165833586163756) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 828753600296828940) (lf 5436465227) (lf 5436465227)) (node (lf 1657384043480219696) (lf 936849888703545382) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 5704425477) (lf 105562176553024) (lf 5704425477) (lf 5704425477)) (node (lf 20669939732) (lf 100064014434358) (lf 20669939732) (lf 20669939732)) (node (lf 121510330671253) (lf 6494001592850987663380) (lf 121510330671253) (lf 121510330671253)) (node (lf 3219847) (lf 999917876880851032) (lf 3219847) (lf 3219847))) (node (node (lf 121506572230797) (lf 85770363011100) (lf 121506572230797) (lf 121506572230797)) (node (lf 105565935485086) (lf 9150503900445091135552) (lf 105565935485086) (lf 105565935485086)) (node (lf 14832853197) (lf 7305649325995941199894) (lf 14832853197) (lf 14832853197)) (lf 3178801))) (node (node (node (lf 303109) (lf 3359079) (lf 303109) (lf 303109)) (node (lf 56628540137507) (lf 4832313384) (lf 56628540137507) (lf 56628540137507)) (node (lf 7047094345) (lf 972891876976427088) (lf 7047094345) (lf 7047094345)) (node (lf 1108016365787996326) (lf 7969849211738563002400) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1302667) (lf 116557292929064) (lf 1302667) (lf 1302667)) (node (lf 4228259887) (lf 8486367059599694495788) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 1071957875780075532) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 7969786166841337839658) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214780949) (lf 126450682888203) (lf 2214780949) (lf 2214780949)) (node (lf 135802102669463) (lf 9150620988537844842550) (lf 135802102669463) (lf 135802102669463)) (node (lf 16577716423) (lf 8781442893991406600212) (lf 16577716423) (lf 16577716423)) (node (lf 3195149) (lf 8560226107782356140102) (lf 3195149) (lf 3195149))) (node (node (lf 2214846487) (lf 9150404801462079504412) (lf 2214846487) (lf 2214846487)) (node (lf 141300197744817) (lf 981896874993221704) (lf 141300197744817) (lf 141300197744817)) (node (lf 12913288357932669026334) (lf 882806692101259286) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3506491))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (node (lf 3288670247) (lf 116553870278696) (lf 3288670247) (lf 3288670247)) (node (lf 13893198019) (lf 8559955859918876213260) (lf 13893198019) (lf 13893198019)) (node (lf 16040681643) (lf 828753601907441700) (lf 16040681643) (lf 16040681643))) (node (node (lf 401425) (lf 94567060275244) (lf 401425) (lf 401425)) (node (lf 16040452263) (lf 8265096202707324796972) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573325) (lf 6493929535256949604372) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303956300009) (lf 7969849220534656024624) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 50031738724379) (lf 1035944471588290644) (lf 50031738724379) (lf 50031738724379)) (node (lf 136352328261814) (lf 136347495497786) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120901717) (lf 7969876226739257507860) (lf 8120901717) (lf 8120901717)) (lf 3326231)) (node (node (lf 12819095703) (lf 864776898818342940) (lf 12819095703) (lf 12819095703)) (node (lf 4765294659) (lf 123153758814280) (lf 4765294659) (lf 4765294659)) (node (lf 53332287299617) (lf 8560226081394077073430) (lf 53332287299617) (lf 53332287299617)) (lf 3227973))) (node (node (node (lf 1663115) (lf 3441023) (lf 1663115) (lf 1663115)) (node (lf 1417261) (lf 116556688949288) (lf 1417261) (lf 1417261)) (node (lf 12249124497688531337228) (lf 828747003226963980) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16040911023) (lf 999900283352629284) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 100064014286859) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 1116992771199549494) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728707) (lf 6125039689778361270292) (lf 1728707) (lf 1728707)) (node (lf 25502367852) (lf 936856486981271620) (lf 25502367852) (lf 25502367852))) (node (node (lf 18143888236557) (lf 1117019159478976523) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956091) (lf 1035951066443415610) (lf 69823350956091) (lf 69823350956091)) (node (lf 12765696388194831515674) (lf 5903651740395191353366) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3277089)) (node (node (lf 106113677910173) (lf 954848891365916700) (lf 106113677910173) (lf 106113677910173)) (node (lf 117111747289283) (lf 9150621000632472748108) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709622460577) (lf 1044936278955327514) (lf 123709622460577) (lf 123709622460577)) (lf 3391821))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 286725) (lf 286725)) (node (lf 123708011454621) (lf 8486511165991677591580) (lf 123708011454621) (lf 123708011454621)) (node (lf 13758931077) (lf 8486511196778003169364) (lf 13758931077) (lf 13758931077)) (node (lf 9445746397716005191840) (lf 7674755346455666966554) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 81000834017446539126980612) (lf 774704900767711243) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403964965) (lf 1035951066443415592) (lf 59926403964965) (lf 59926403964965)) (node (lf 112713566560397) (lf 7969687071156861091852) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449944145) (lf 8191327236412815376420) (lf 7449944145) (lf 7449944145))) (node (node (lf 12013723795) (lf 112155286781963) (lf 12013723795) (lf 12013723795)) (node (lf 105564995944592) (lf 8043645207327418089526) (lf 105564995944592) (lf 105564995944592)) (node (lf 48933972254741) (lf 7305631310497920057364) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826438225983) (lf 909835988728627270) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1279039888305635340) (lf 774704900767809564) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 69823216705583) (lf 136347898544186) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610245066955) (lf 6493974572352735019030) (lf 122610245066955) (lf 122610245066955)) (lf 3227943))) (node (node (node (lf 1597575) (lf 3211615) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 100059450884136) (lf 12013854883) (lf 12013854883)) (node (lf 4899528773) (lf 720657312494387220) (lf 4899528773) (lf 4899528773)) (node (lf 135805726957799) (lf 7969786161343779700768) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 385035) (lf 1116978478823964700) (lf 385035) (lf 385035)) (node (lf 97318390243469) (lf 94562832302124) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 7453250294686092181516) (lf 6375989323) (lf 6375989323)) (node (lf 1007667) (lf 7305793449980110340134) (lf 1007667) (lf 1007667))) (node (node (lf 116558702747794) (lf 981890277923356683) (lf 116558702747794) (lf 116558702747794)) (node (lf 65425170161687) (lf 918834387998048310) (lf 65425170161687) (lf 65425170161687)) (node (lf 14564352199) (lf 7453232284685629177876) (lf 14564352199) (lf 14564352199)) (node (lf 3416479) (lf 7969930293024530235454) (lf 3416479) (lf 3416479))) (node (node (lf 121506840682637) (lf 8264916049926136627228) (lf 121506840682637) (lf 121506840682637)) (node (lf 175926223028272) (lf 9150539929242110165056) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832804045) (lf 7305658333195195957270) (lf 14832804045) (lf 14832804045)) (lf 3473717))) (node (node (node (lf 2483200005) (lf 3375473) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912193109418018) (lf 136347495383080) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 50032947060803) (lf 6124985642184786214924) (lf 50032947060803) (lf 50032947060803)) (node (lf 8121032807) (lf 8560172043696106668064) (lf 8121032807) (lf 8121032807))) (node (node (lf 1695879) (lf 123151745089547) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 981879282807144492) (lf 4228243495) (lf 4228243495)) (node (lf 5436465229) (lf 7674737324360576057356) (lf 5436465229) (lf 5436465229)) (node (lf 16712130791) (lf 7969903260431649685546) (lf 16712130791) (lf 16712130791))) (node (node (lf 729111) (lf 954875276826345483) (lf 729111) (lf 729111)) (node (lf 135802505322663) (lf 954868679756480570) (lf 135802505322663) (lf 135802505322663)) (node (lf 999917878626533526) (lf 936849887495585812) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3162383) (lf 8560262142076933308496) (lf 3162383) (lf 3162383))) (node (node (lf 6375596059) (lf 954848888547131420) (lf 6375596059) (lf 6375596059)) (node (lf 106115288670369) (lf 981901273039798344) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025195727) (lf 7305766419586253045782) (lf 123710025195727) (lf 123710025195727)) (lf 3309887))) (node (node (node (lf 4899282961) (lf 3219847) (lf 4899282961) (lf 4899282961)) (node (lf 7046766629) (lf 8456306728) (lf 7046766629) (lf 7046766629)) (node (lf 44535388921925) (lf 6272568601973985820684) (lf 44535388921925) (lf 44535388921925)) (node (lf 15973564586) (lf 828755800930730020) (lf 15973564586) (lf 15973564586))) (node (node (lf 10805715085) (lf 94566456066059) (lf 10805715085) (lf 10805715085)) (node (lf 4362477615) (lf 9150593961442522431532) (lf 4362477615) (lf 4362477615)) (node (lf 1008921229322190992) (lf 7674521155976508391444) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303956185273) (lf 8191246178216592326704) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 87421711769747) (lf 116556688949259) (lf 87421711769747) (lf 87421711769747)) (node (lf 11585104751532957909034) (lf 1117004865827602490) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101272277) (lf 8560181044298291658772) (lf 15101272277) (lf 15101272277)) (lf 3195163)) (node (node (lf 2214846493) (lf 1035913683047874588) (lf 2214846493) (lf 2214846493)) (node (lf 13624713411) (lf 8265096220299510841420) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212113) (lf 6125039693076896153626) (lf 123710025212113) (lf 123710025212113)) (lf 3260743)))) (node (node (node (node (lf 548875) (lf 3391829) (lf 548875) (lf 548875)) (node (lf 8265006124671624773776) (lf 1035913684658733084) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 56630151028807) (lf 1117009264277127252) (lf 56630151028807) (lf 56630151028807)) (node (lf 15637979301) (lf 8781587012478017601562) (lf 15637979301) (lf 15637979301))) (node (node (lf 95118293049477) (lf 85770967253020) (lf 95118293049477) (lf 95118293049477)) (node (lf 11068532859376786292772) (lf 126452293746728) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 121509793800333) (lf 6125039685380314759180) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315726385) (lf 7674638259462424887334) (lf 7315726385) (lf 7315726385))) (node (node (lf 7748434236364146507923) (lf 119852807700491) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 417827) (lf 864791192469504054) (lf 417827) (lf 417827)) (node (lf 1531272257522401300) (lf 8560009907512451268628) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 14093884496544365527102) (lf 1044943977549987910) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88521223397517) (lf 85766739132444) (lf 88521223397517) (lf 88521223397517)) (node (lf 96114251527134608588390430) (lf 1008911876090298432) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 999920078253867210) (lf 7305631311597431685142) (lf 999920078253867210) (lf 999920078253867210)) (lf 3162411))) (node (node (node (lf 1335443) (lf 3342687) (lf 1335443) (lf 1335443)) (node (lf 3020234789) (lf 954863182198259752) (lf 3020234789) (lf 3020234789)) (node (lf 7047028807) (lf 792723702625468452) (lf 7047028807) (lf 7047028807)) (node (lf 135805324288167) (lf 891813892027105312) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 647215) (lf 100064618266664) (lf 647215) (lf 647215)) (node (lf 792728653582860428) (lf 1008900880973905964) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449862223) (lf 855785093665898508) (lf 7449862223) (lf 7449862223)) (node (lf 13651140118577370775602) (lf 7969885243834116915238) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1237015) (lf 105561572507659) (lf 1237015) (lf 1237015)) (node (lf 105015777091763) (lf 954863185017077814) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967054487) (lf 8560036929110215540756) (lf 14967054487) (lf 14967054487)) (node (lf 3547567) (lf 7969903274725300846660) (lf 3547567) (lf 3547567))) (node (node (lf 8117288054694580748428) (lf 7084369465202851627036) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691421881) (lf 981890280339488832) (lf 106115691421881) (lf 106115691421881)) (node (lf 1826911) (lf 6494019608349008805910) (lf 1826911) (lf 1826911)) (lf 3408183))) (node (node (node (lf 11074117765) (lf 3506545) (lf 11074117765) (lf 11074117765)) (node (lf 819750800901554310) (lf 954868679756480552) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175256455500754599946) (lf 7010429357724455305228) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 57731273269289) (lf 7969903254934091546656) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 7600842271574581133446) (lf 126453166161960) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702695) (lf 94566456295468) (lf 11879702695) (lf 11879702695)) (node (lf 5436448841) (lf 8781559983183671934988) (lf 5436448841) (lf 5436448841)) (node (lf 16577781943) (lf 891813893100847152) (lf 16577781943) (lf 16577781943))) (node (node (lf 729121) (lf 1117004866834595916) (lf 729121) (lf 729121)) (node (lf 9076653869361651925142) (lf 1116998268757737530) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568218308758) (lf 1071957876316946452) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3293455)) (node (node (lf 10805829787) (lf 85770363158556) (lf 10805829787) (lf 10805829787)) (node (lf 7121298999747529801888) (lf 116556688949320) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 14967070927) (lf 7969876227838769135638) (lf 14967070927) (lf 14967070927)) (lf 3440961))) (node (node (node (lf 106507) (lf 3441021) (lf 106507) (lf 106507)) (node (lf 10994466657705893576714) (lf 1035940071326973992) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 59928551710733) (lf 7453160222693544607756) (lf 59928551710733) (lf 59928551710733)) (node (lf 1957999) (lf 7674638258362913259556) (lf 1957999) (lf 1957999))) (node (node (lf 14027071633) (lf 100060390408203) (lf 14027071633) (lf 14027071633)) (node (lf 3288702993) (lf 864791188308705334) (lf 3288702993) (lf 3288702993)) (node (lf 6107603027) (lf 5903651739295679725588) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410315186360) (lf 8191327243009885143088) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 711654513434574986) (lf 119855223881739) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953559213) (lf 1035944469373550650) (lf 12953559213) (lf 12953559213)) (node (lf 136354476007636) (lf 8191291198819703324692) (lf 136354476007636) (lf 136354476007636)) (lf 3375389)) (node (node (lf 4362346525) (lf 8043699236229295472668) (lf 4362346525) (lf 4362346525)) (node (lf 14161633475) (lf 8265123241897275113548) (lf 14161633475) (lf 14161633475)) (node (lf 141302345490641) (lf 7674611231267590848538) (lf 141302345490641) (lf 141302345490641)) (lf 3457353)))) (node (node (node (node (lf 9518817198302440800260) (lf 3539285) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 2617548835) (lf 94562832187432) (lf 2617548835) (lf 2617548835)) (node (lf 1468229558850879559) (lf 9150621008329054142554) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 1605796) (lf 828752502127362080) (lf 1605796) (lf 1605796))) (node (node (lf 7526974222789667537028) (lf 981870486713761803) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11068532859376786243596) (lf 819749695013699628) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 990904631520952460) (lf 828752500785184780) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1657385143260479536) (lf 882806693175001126) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 5704491029) (lf 9060728890) (lf 5704491029) (lf 5704491029)) (node (lf 12282388627) (lf 1008906378532159542) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237829) (lf 7674584206371291693076) (lf 121510599237829) (lf 121510599237829)) (node (lf 141303889002688) (lf 972891881070067792) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 103914386186389) (lf 1008892084880736284) (lf 103914386186389) (lf 103914386186389)) (node (lf 864796144030826654) (lf 7822338327135587500096) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 999919527894007962) (lf 8560009908611962896406) (lf 999919527894007962) (lf 999919527894007962)) (lf 3391789))) (node (node (node (lf 1089541) (lf 3490145) (lf 1089541) (lf 1089541)) (node (lf 94569074278532) (lf 1116992771199516712) (lf 94569074278532) (lf 94569074278532)) (node (lf 7047028805) (lf 104465953677374) (lf 7047028805) (lf 7047028805)) (node (lf 131407143297191) (lf 999900283084193824) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302673) (lf 105557411561483) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 7527136367765052981292) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 936849886958714892) (lf 16040730831) (lf 16040730831)) (node (lf 16510501042) (lf 8191327237512327004198) (lf 16510501042) (lf 16510501042))) (node (node (lf 12282159251) (lf 119855827861576) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091735) (lf 8486511180285328752694) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967005383) (lf 7305703368091958116372) (lf 14967005383) (lf 14967005383)) (node (lf 3227913) (lf 8191327254005001420868) (lf 3227913) (lf 3227913))) (node (node (lf 8117414157133615890572) (lf 8043600157037493141532) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115691389089) (lf 1035933475868033088) (lf 106115691389089) (lf 106115691389089)) (node (lf 69825364451407) (lf 7674638250666331865110) (lf 69825364451407) (lf 69825364451407)) (lf 3391803))) (node (node (node (lf 13221798021) (lf 3375481) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 1116998268757737512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980291) (lf 7674512144379207122956) (lf 13758980291) (lf 13758980291)) (node (lf 66527500509225) (lf 8560262115688654241824) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3288473613) (lf 9329164328) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 9150503889449974857772) (lf 12819226795) (lf 12819226795)) (node (lf 53331750363153) (lf 5903633724897170210836) (lf 53331750363153) (lf 53331750363153)) (node (lf 206716307161192) (lf 1044936280431722544) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 50029859676187) (lf 981901273039798283) (lf 50029859676187) (lf 50029859676187)) (node (lf 136902151184567) (lf 119852807815226) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510288981) (lf 8560145015501272629268) (lf 6510288981) (lf 6510288981)) (lf 3227927)) (node (node (lf 10671579287) (lf 8043645193033766928412) (lf 10671579287) (lf 10671579287)) (node (lf 9445602264933327044768) (lf 119855223881800) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 53332690018385) (lf 8191246163922941165590) (lf 53332690018385) (lf 53332690018385)) (lf 3547567))) (node (node (node (lf 1155211) (lf 3359103) (lf 1155211) (lf 1155211)) (node (lf 11611234467) (lf 1008922871206674472) (lf 11611234467) (lf 11611234467)) (node (lf 12248998395249496195084) (lf 6051225687487578062860) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523735087) (lf 891813892295540772) (lf 8523735087) (lf 8523735087))) (node (node (lf 1543675923) (lf 1008906378532012043) (lf 1543675923) (lf 1543675923)) (node (lf 91880723694654925561987088) (lf 981884780365168694) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14295916739) (lf 7305604288900155785236) (lf 14295916739) (lf 14295916739)) (node (lf 1007707) (lf 1071961177267748926) (lf 1007707) (lf 1007707))) (node (node (lf 981871590588432522) (lf 123153758814219) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1564735) (lf 1035947767908483130) (lf 1564735) (lf 1564735)) (node (lf 12765696389844703002698) (lf 8560262109091584475156) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3490077)) (node (node (lf 4362346513) (lf 8265096193911231774748) (lf 4362346513) (lf 4362346513)) (node (lf 42336097181701) (lf 8486511192379956658252) (lf 42336097181701) (lf 42336097181701)) (node (lf 123709890961569) (lf 891813891624452122) (lf 123709890961569) (lf 123709890961569)) (lf 3244363)))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 1008900880973791272) (lf 11208532131) (lf 11208532131)) (node (lf 15503843527) (lf 1117019159881777254) (lf 15503843527) (lf 15503843527)) (node (lf 57731273252903) (lf 7674593220167616217120) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 139275) (lf 1035913683047514123) (lf 139275) (lf 139275)) (node (lf 103915460059301) (lf 8264961094718503436332) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465223) (lf 7010510422517748121612) (lf 5436465223) (lf 5436465223)) (node (lf 1007735) (lf 972878685722574886) (lf 1007735) (lf 1007735))) (node (node (lf 117108525670547) (lf 105562444988480) (lf 117108525670547) (lf 117108525670547)) (node (lf 169328146415636) (lf 7822338321638029361206) (lf 169328146415636) (lf 169328146415636)) (node (lf 990910679573217476) (lf 828753600833699860) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3252619) (lf 1044953873154637912) (lf 3252619) (lf 3252619))) (node (node (lf 88521223348365) (lf 774704902646890524) (lf 88521223348365) (lf 88521223348365)) (node (lf 864796144030826654) (lf 918839885556187200) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832853149) (lf 7674584207470803320854) (lf 14832853149) (lf 14832853149)) (lf 3211569))) (node (node (node (lf 565253) (lf 3424615) (lf 565253) (lf 565253)) (node (lf 10846928735012546469922) (lf 112155286781992) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 7047159881) (lf 5534689831825006821388) (lf 7047159881) (lf 7047159881)) (node (lf 1071984270166769830) (lf 7305793446681575456800) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1433739) (lf 116553870016523) (lf 1433739) (lf 1433739)) (node (lf 7449485359) (lf 9150449846254446313516) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 7453340366678639755276) (lf 14966972615) (lf 14966972615)) (node (lf 8121147447) (lf 882806693443436586) (lf 8121147447) (lf 8121147447))) (node (node (lf 188437) (lf 126453166161992) (lf 188437) (lf 188437)) (node (lf 105015642841255) (lf 1035927978309894198) (lf 105015642841255) (lf 105015642841255)) (node (lf 14966907031) (lf 855785094202769428) (lf 14966907031) (lf 14966907031)) (node (lf 3244301) (lf 8191327255104513048646) (lf 3244301) (lf 3244301))) (node (node (lf 4228128799) (lf 819740902544556060) (lf 4228128799) (lf 4228128799)) (node (lf 141300197744801) (lf 1008918473160097864) (lf 141300197744801) (lf 141300197744801)) (node (lf 105785658228184424664121374) (lf 891813891356016662) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3522875))) (node (node (node (lf 335877) (lf 3473785) (lf 335877) (lf 335877)) (node (lf 57727649128487) (lf 119852807815208) (lf 57727649128487) (lf 57727649128487)) (node (lf 14698537163) (lf 8781316788803793485836) (lf 14698537163) (lf 14698537163)) (node (lf 1949898) (lf 7305658340891777351716) (lf 1949898) (lf 1949898))) (node (node (lf 663569) (lf 954857684640038923) (lf 663569) (lf 663569)) (node (lf 16040583343) (lf 9150539918246993887276) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556881) (lf 828744804740546580) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303956299961) (lf 8560145030894435418160) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 50031738740763) (lf 1035944469373550603) (lf 50031738740763) (lf 50031738740763)) (node (lf 16644513974) (lf 8456306746) (lf 16644513974) (lf 16644513974)) (node (lf 66526963769417) (lf 7453376399873705295892) (lf 66526963769417) (lf 66526963769417)) (lf 3408153)) (node (node (lf 14966579351) (lf 918820090991411228) (lf 14966579351) (lf 14966579351)) (node (lf 5033730115) (lf 1117019159478976584) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457315920) (lf 8191327228716233981974) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3342661))) (node (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 1008926169741606952) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082885) (lf 7010456379322219577356) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407076245678) (lf 1071957877390688292) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10403094675) (lf 105557411708939) (lf 10403094675) (lf 10403094675)) (node (lf 105564995961004) (lf 100064014319670) (lf 105564995961004) (lf 105564995961004)) (node (lf 1728659) (lf 6493974571253223391252) (lf 1728659) (lf 1728659)) (node (lf 2105565) (lf 972885284000301124) (lf 2105565) (lf 2105565))) (node (node (lf 15944730714125) (lf 1117019160754192486) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956087) (lf 1117015860944044090) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610379350219) (lf 7305604289999667413014) (lf 122610379350219) (lf 122610379350219)) (lf 3195173)) (node (node (lf 123705863954589) (lf 8265123215508996046876) (lf 123705863954589) (lf 123705863954589)) (node (lf 13758931139) (lf 1117004866230616140) (lf 13758931139) (lf 13758931139)) (node (lf 141302345441441) (lf 7674701303260138422298) (lf 141302345441441) (lf 141302345441441)) (lf 3440973))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 548869) (lf 548869)) (node (lf 864779649745649808) (lf 9150593952646429409308) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14295801989) (lf 9150593983432754987092) (lf 14295801989) (lf 14295801989)) (node (lf 9445746397716005126304) (lf 7969903251635556663322) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 95118293082253) (lf 85765799510027) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055082509) (lf 1117015860944044072) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 8191048000041778364428) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449944113) (lf 828755801064947750) (lf 7449944113) (lf 7449944113))) (node (node (lf 14161207443) (lf 112159514787898) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 8265006136212335362102) (lf 1466419) (lf 1466419)) (node (lf 1531272257522516036) (lf 7674566191972782178324) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 14093884496544902529118) (lf 936857586492899398) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1279038238836817932) (lf 819740897712603164) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823216672815) (lf 918839882200711232) (lf 69823216672815) (lf 69823216672815)) (node (lf 122610245066907) (lf 828750302432985110) (lf 122610245066907) (lf 122610245066907)) (lf 3260711))) (node (node (node (lf 1204363) (lf 3244383) (lf 1204363) (lf 1204363)) (node (lf 12013887651) (lf 864791188308672552) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874311) (lf 792714906532446228) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407277777095) (lf 8560081971703559094304) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 647179) (lf 85770362912779) (lf 647179) (lf 647179)) (node (lf 103915728511117) (lf 918828887084318764) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731147) (lf 7969759128750899150860) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 7674728331454972461094) (lf 811091) (lf 811091))) (node (node (lf 116558232961156) (lf 1008911876090232843) (lf 116558232961156) (lf 116558232961156)) (node (lf 11437512784544503578662) (lf 8043735279319965663286) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564352151) (lf 7674593213570546450452) (lf 14564352151) (lf 14564352151)) (node (lf 3449251) (lf 7674737355146901635140) (lf 3449251) (lf 3449251))) (node (node (lf 103914386137229) (lf 9150359765465805717532) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926223028256) (lf 954868682575216704) (lf 175926223028256) (lf 175926223028256)) (node (lf 14832803997) (lf 7674593214670058078230) (lf 14832803997) (lf 14832803997)) (lf 3506485))) (node (node (node (lf 4630683653) (lf 3408241) (lf 4630683653) (lf 4630683653)) (node (lf 100617059360931) (lf 8456192040) (lf 100617059360931) (lf 100617059360931)) (node (lf 99739700883462732043010058) (lf 6272559594774731063308) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7047274569) (lf 7674737335355692335136) (lf 7047274569) (lf 7047274569))) (node (node (lf 1433759) (lf 123154631229480) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 1008900880974020652) (lf 7449468967) (lf 7449468967)) (node (lf 5436465225) (lf 7674755338759085572108) (lf 5436465225) (lf 5436465225)) (node (lf 2040055) (lf 8560262121186212380714) (lf 2040055) (lf 2040055))) (node (node (lf 270357) (lf 981896874993221643) (lf 270357) (lf 270357)) (node (lf 135802505322647) (lf 981890277923356730) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568621060246) (lf 972878684514615316) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3211535) (lf 8781623070961850581072) (lf 3211535) (lf 3211535))) (node (node (lf 4228112407) (lf 981870486714007580) (lf 4228112407) (lf 4228112407)) (node (lf 141300197695665) (lf 1008922871206674504) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025195679) (lf 7969849206241004863510) (lf 123710025195679) (lf 123710025195679)) (lf 3350935))) (node (node (node (lf 598057) (lf 3375485) (lf 598057) (lf 598057)) (node (lf 7046832169) (lf 954875276826345512) (lf 7046832169) (lf 7046832169)) (node (lf 44535388921869) (lf 6493929530858903093260) (lf 44535388921869) (lf 44535388921869)) (node (lf 893005) (lf 7969759141945038684196) (lf 893005) (lf 893005))) (node (node (lf 11879456909) (lf 100059450884107) (lf 11879456909) (lf 11879456909)) (node (lf 35737416605737) (lf 1008900882987483180) (lf 35737416605737) (lf 35737416605737)) (node (lf 123159329751184) (lf 7969669061156398088212) (lf 123159329751184) (lf 123159329751184)) (node (lf 141303956054201) (lf 7969903263730184568880) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 120407194837147) (lf 1008926169741606923) (lf 120407194837147) (lf 120407194837147)) (node (lf 11585104751532957909018) (lf 112158642372666) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16711885013) (lf 7674755343157132083220) (lf 16711885013) (lf 16711885013)) (lf 3244315)) (node (node (lf 53328528793629) (lf 1116978477548503068) (lf 53328528793629) (lf 53328528793629)) (node (lf 14161584323) (lf 8486457149184428113996) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212065) (lf 828750302701420570) (lf 123710025212065) (lf 123710025212065)) (lf 3293511)))) (node (node (node (node (lf 286739) (lf 3424597) (lf 286739) (lf 286739)) (node (lf 1008911880453079184) (lf 1116978477951549468) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1468216364308684866) (lf 8486511200076538052698) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1900740) (lf 8781623041275036631066) (lf 1900740) (lf 1900740))) (node (node (lf 112710479093893) (lf 918820090991050763) (lf 112710479093893) (lf 112710479093893)) (node (lf 90673421184014633310388236) (lf 136347898544168) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 990906280989769924) (lf 828750301761896460) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7315529777) (lf 7969786164642314584102) (lf 7315529777) (lf 7315529777))) (node (node (lf 1220629) (lf 126450682773515) (lf 1220629) (lf 1220629)) (node (lf 417811) (lf 918834384642572342) (lf 417811) (lf 417811)) (node (lf 119311307530437) (lf 6125057704176870785044) (lf 119311307530437) (lf 119311307530437)) (node (lf 17249018081) (lf 1071965575314260038) (lf 17249018081) (lf 17249018081))) (node (node (lf 103914654638235) (lf 918820090991149084) (lf 103914654638235) (lf 103914654638235)) (node (lf 96114251522628260181950494) (lf 1035933474257174592) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 999920078253867162) (lf 7674566193072293806102) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195179))) (node (node (node (lf 1597587) (lf 3375457) (lf 1597587) (lf 1597587)) (node (lf 10773096719422698307588) (lf 981884780365135912) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 48933703852101) (lf 101166076616740) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108608413863) (lf 909828290536620064) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9961593105864873607178) (lf 100059182333963) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 846773498580123788) (lf 1116987273641410604) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14027448523) (lf 882806691430170636) (lf 14027448523) (lf 14027448523)) (node (lf 2023635) (lf 8560181054193896308774) (lf 2023635) (lf 2023635))) (node (node (lf 3691175955) (lf 112159246352456) (lf 3691175955) (lf 3691175955)) (node (lf 101717107957927) (lf 8265123229802647207990) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577667271) (lf 828755799856988180) (lf 16577667271) (lf 16577667271)) (node (lf 3383707) (lf 7969930296323065118788) (lf 3383707) (lf 3383707))) (node (node (lf 8117414157133615939732) (lf 819740898920677404) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691421873) (lf 9150593972437638709312) (lf 106115691421873) (lf 106115691421873)) (node (lf 69825498701915) (lf 7305676347593705472022) (lf 69825498701915) (lf 69825498701915)) (lf 3424567))) (node (node (node (lf 13221601413) (lf 3539313) (lf 13221601413) (lf 13221601413)) (node (lf 1035923583015338118) (lf 981890277923356712) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416455883) (lf 7231790286609372577804) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121032777) (lf 7969930276531855818784) (lf 8121032777) (lf 8121032777))) (node (node (lf 1187857) (lf 136348502523944) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 7822338316140471222316) (lf 12819243183) (lf 12819243183)) (node (lf 6510223437) (lf 7969930265536739541004) (lf 6510223437) (lf 6510223437)) (node (lf 2023607) (lf 936849889374634032) (lf 2023607) (lf 2023607))) (node (node (lf 1261056276323024916) (lf 1117004865827602443) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 9076626847213796245654) (lf 105561572507706) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 7305766418486741418004) (lf 1777753) (lf 1777753)) (lf 3326223)) (node (node (lf 10805829783) (lf 864776895194464284) (lf 10805829783) (lf 10805829783)) (node (lf 9445602264933595545776) (lf 1008926169741606984) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 14967070879) (lf 7453376400973216923670) (lf 14967070879) (lf 14967070879)) (lf 3473729))) (node (node (node (lf 221195) (lf 3473789) (lf 221195) (lf 221195)) (node (lf 10994520702001000833034) (lf 1117004865827602472) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 44535388872717) (lf 7674521151578461880332) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735143) (lf 7969786163542802956324) (lf 8523735143) (lf 8523735143))) (node (node (lf 14027202705) (lf 100064886849590) (lf 14027202705) (lf 14027202705)) (node (lf 4362477609) (lf 100060390441014) (lf 4362477609) (lf 4362477609)) (node (lf 6107586627) (lf 6051225691885624573972) (lf 6107586627) (lf 6107586627)) (node (lf 1153058410315055288) (lf 891817192172601406) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 8043492070650799079562) (lf 1035951068658057312) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559197) (lf 1117009263874179130) (lf 12953559197) (lf 12953559197)) (node (lf 1794139) (lf 8560226080294565445652) (lf 1794139) (lf 1794139)) (lf 3391773)) (node (node (lf 6509830173) (lf 9150503880653881835548) (lf 6509830173) (lf 6509830173)) (node (lf 945866985711370435) (lf 8486484170782192386124) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 123710025113761) (lf 7674638252865355120666) (lf 123710025113761) (lf 123710025113761)) (lf 3490121)))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 1106053) (lf 1106053)) (node (lf 2885984291) (lf 918828887084204072) (lf 2885984291) (lf 2885984291)) (node (lf 1468229558850871362) (lf 1117012562812010586) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 1892455) (lf 7969732118148251156512) (lf 1892455) (lf 1892455))) (node (node (lf 7527046280383705464964) (lf 981870490002604060) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 7527091331768779194412) (lf 97318390292645) (lf 97318390292645)) (node (lf 990906280989720716) (lf 7674584201973245181964) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1657385143260282928) (lf 891813892429758502) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 696341) (lf 8456192011) (lf 696341) (lf 696341)) (node (lf 100067571941522) (lf 1035927976699035702) (lf 100067571941522) (lf 100067571941522)) (node (lf 121510599237781) (lf 7969732111551181389844) (lf 121510599237781) (lf 121510599237781)) (node (lf 3187075) (lf 999913478834339920) (lf 3187075) (lf 3187075))) (node (node (lf 121506572230805) (lf 1035913683047612444) (lf 121506572230805) (lf 121506572230805)) (node (lf 105565935550638) (lf 8043699256020504772672) (lf 105565935550638) (lf 105565935550638)) (node (lf 15101305051) (lf 6272631657866327261206) (lf 15101305051) (lf 15101305051)) (lf 3440941))) (node (node (node (lf 106501) (lf 3514795) (lf 106501) (lf 106501)) (node (lf 1368103) (lf 100064014286888) (lf 1368103) (lf 1368103)) (node (lf 57730333810761) (lf 114361558327376) (lf 57730333810761) (lf 57730333810761)) (node (lf 135805189808295) (lf 1044936279357980704) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433745) (lf 9060286504) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 7822284272944942678060) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 972878683977744396) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 8560262118987189125158) (lf 2023543) (lf 2023543))) (node (node (lf 12282224791) (lf 123154362794056) (lf 12282224791) (lf 12282224791)) (node (lf 101717107859607) (lf 9150593966940080570422) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967005335) (lf 7674638249566820237332) (lf 14967005335) (lf 14967005335)) (node (lf 3326217) (lf 7969930297422576746566) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 8264961085922410414108) (lf 1302559) (lf 1302559)) (node (lf 141300197744825) (lf 1116998269160849472) (lf 141300197744825) (lf 141300197744825)) (node (lf 69825364451359) (lf 7969786155846221561878) (lf 69825364451359) (lf 69825364451359)) (lf 3440955))) (node (node (node (lf 1237127) (lf 3408249) (lf 1237127) (lf 1237127)) (node (lf 26940786663461) (lf 105561572507688) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698520779) (lf 7969660049559096819724) (lf 14698520779) (lf 14698520779)) (node (lf 16712016103) (lf 8781623044573571514400) (lf 16712016103) (lf 16712016103))) (node (node (lf 5435957261) (lf 94561892663307) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 918828890439909420) (lf 16040452267) (lf 16040452267)) (node (lf 6510223377) (lf 6051207677487115059220) (lf 6510223377) (lf 6510223377)) (node (lf 206716307161176) (lf 1071957878195994672) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 32437539397651) (lf 1008922873824018516) (lf 32437539397651) (lf 32437539397651)) (node (lf 12886417590) (lf 123151745351738) (lf 12886417590) (lf 12886417590)) (node (lf 66526426865737) (lf 7305793440084505690132) (lf 66526426865737) (lf 66526426865737)) (lf 3277079)) (node (node (lf 12819095707) (lf 8265006121918684200988) (lf 12819095707) (lf 12819095707)) (node (lf 9445602263833815416992) (lf 1035951066443415624) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 53332690018337) (lf 8560181045397803286550) (lf 53332690018337) (lf 53332690018337)) (lf 3178821))) (node (node (node (lf 1269899) (lf 3383707) (lf 1269899) (lf 1269899)) (node (lf 11745452195) (lf 1035944469373550632) (lf 11745452195) (lf 11745452195)) (node (lf 12249124497688531386380) (lf 6125012663782550487052) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13503584176538181550126) (lf 936849888569327652) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1812111379) (lf 1035927978913873974) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783085) (lf 1008906378532044854) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916691) (lf 7969687075554907602964) (lf 14295916691) (lf 14295916691)) (node (lf 1007675) (lf 891820490707484740) (lf 1007675) (lf 1007675))) (node (node (lf 1286173) (lf 123154631475296) (lf 1286173) (lf 1286173)) (node (lf 35738356244535) (lf 1117012562409111610) (lf 35738356244535) (lf 35738356244535)) (node (lf 12765696389844703002650) (lf 8781623037976501747732) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3522845)) (node (node (lf 6510092321) (lf 8486457122796149047324) (lf 6510092321) (lf 6510092321)) (node (lf 97926090784102505085681668) (lf 9150593979034708475980) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709890896033) (lf 936849887898239002) (lf 123709890896033) (lf 123709890896033)) (lf 3342667)))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 1035922479140667432) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177349128326) (lf 666609718919331852) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61029808136231) (lf 7969741125347505913888) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 253969) (lf 1035913685531148316) (lf 253969) (lf 253969)) (node (lf 95119232770189) (lf 9150404810258172526636) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 7453232280287582666764) (lf 6376005711) (lf 6376005711)) (node (lf 974931) (lf 999900283486847014) (lf 974931) (lf 974931))) (node (node (lf 117108525670533) (lf 918839882200645643) (lf 117108525670533) (lf 117108525670533)) (node (lf 20669825044) (lf 8043699250522946633782) (lf 20669825044) (lf 20669825044)) (node (lf 990910679573217428) (lf 7010510426915794632724) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3293443) (lf 1071975470918910040) (lf 3293443) (lf 3293443))) (node (node (lf 103914654638229) (lf 7527046286976412385308) (lf 103914654638229) (lf 103914654638229)) (node (lf 105015575691422) (lf 8043735284817523802176) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101305045) (lf 7969732112650693017622) (lf 15101305045) (lf 15101305045)) (lf 3375413))) (node (node (node (lf 1409392645) (lf 3457383) (lf 1409392645) (lf 1409392645)) (node (lf 10847144907794660253730) (lf 116553870164008) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 99135754527527676485877828) (lf 5682263784414951669772) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1108013067185733798) (lf 7674728328156437577760) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 1695883) (lf 116557561364520) (lf 1695883) (lf 1695883)) (node (lf 3154468903) (lf 864785694911365164) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 7969849200743446724620) (lf 16040714439) (lf 16040714439)) (node (lf 8523800679) (lf 891813892698193962) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972877333) (lf 136348502523976) (lf 5972877333) (lf 5972877333)) (node (lf 105015642841239) (lf 1116992771602710582) (lf 105015642841239) (lf 105015642841239)) (node (lf 16577716375) (lf 882806691967041556) (lf 16577716375) (lf 16577716375)) (node (lf 3260685) (lf 7969930299621600002122) (lf 3260685) (lf 3260685))) (node (node (lf 6375612447) (lf 864776894657544220) (lf 6375612447) (lf 6375612447)) (node (lf 106115557171377) (lf 1035940071326974024) (lf 106115557171377) (lf 106115557171377)) (node (lf 12913288357932668928030) (lf 936849887629803542) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3162431))) (node (node (node (lf 598021) (lf 3506553) (lf 598021) (lf 598021)) (node (lf 7046766631) (lf 123151745351720) (lf 7046766631) (lf 7046766631)) (node (lf 14698504387) (lf 5682272791614206427148) (lf 14698504387) (lf 14698504387)) (node (lf 1949866) (lf 7674593222366639472676) (lf 1949866) (lf 1949866))) (node (node (lf 3288604689) (lf 1008900880973791243) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 954857687458938924) (lf 1450033) (lf 1450033)) (node (lf 123159329751244) (lf 7010438369321756573716) (lf 123159329751244) (lf 123159329751244)) (node (lf 136905775456473) (lf 7674728336952530599984) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85231410240267290920763402) (lf 1117009264881107028) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136352328261814) (lf 954875276826345530) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510288969) (lf 7674737328758622568468) (lf 6510288969) (lf 6510288969)) (lf 3490073)) (node (node (lf 14966841503) (lf 954848888547246108) (lf 14966841503) (lf 14966841503)) (node (lf 5033746499) (lf 126452293746760) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457315872) (lf 8560262110191096102934) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3162439))) (node (node (node (lf 42334217805837) (lf 3539327) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131661) (lf 1035947767908483112) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301387) (lf 7305604284502109274124) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449976937) (lf 7674737337554715590692) (lf 7449976937) (lf 7449976937))) (node (node (lf 12013707411) (lf 9060286522) (lf 12013707411) (lf 12013707411)) (node (lf 97318457409680) (lf 864791188845625398) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698569923) (lf 828750302298767380) (lf 14698569923) (lf 14698569923)) (node (lf 2105533) (lf 999906881764573252) (lf 2105533) (lf 2105533))) (node (node (lf 18143888187405) (lf 126452293746699) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823350956079) (lf 123153758814266) (lf 69823350956079) (lf 69823350956079)) (node (lf 122610379350171) (lf 7969687076654419230742) (lf 122610379350171) (lf 122610379350171)) (lf 3227941)) (node (node (lf 123708011454623) (lf 8486484144393913319452) (lf 123708011454623) (lf 123708011454623)) (node (lf 14295802051) (lf 8265123246295321624660) (lf 14295802051) (lf 14295802051)) (node (lf 141302345375905) (lf 7969849208440028119066) (lf 141302345375905) (lf 141302345375905)) (lf 3457357))))))
set_option maxRecDepth 524288 in
private def p41394 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x439e05c8302a1ab036c25190d4a1cb126c1ef84290821438e06d84a90c3a435286fd0df015d43862148414a1bf1d2486ec73500d11d3e3a780ae8b831c142e050db8a3215b286cc0b521af031c17f50d584ce10b438e50d38e421052868c3fd0c29433e3a280aea05f40bc11f50cd8dd20d6a865c37b144943262fd84e6a18f0144090438d836e02d40638705071a0e84181504ba096090a3e1c8410f85431605a80c70605430e13d82faa1831d543b3503f802a02bc81f87188f2720ac3c950bf8196139a3edc8530fb51fa63e387e8a17b0ecc18150bb833a3eda391c723015d42e6026829f216f087c11a50b586c64106057904102bd42ce84e83aaa093087482450b18e6a1cf2135c36304d5409602c9024a15f0b3c1cd50ad80e209aa855c37b074942a643c87b590d61ed2853c6570dd942963748360a14703ac18150a190121f1c3a147418f2620ac3a0509f859a0c0a832c07501ce0a94832509d90b21f3238fc82b0e3d426e166824ca1331b5484bc6fb10ae21ac434501189da156c808472b8e56204a812c2cd204913a627485dea12b190c849c22b0c21424635c86d4903321ac40c508f8cae1842846c6bd0daa0c9c12e83a4a1170bbc1d2485990b621623a6c74d015d2036435880c9f6b0c2c18d478d8f1a3ed417a50898aca147a7fcc3a50f673fe43d9508786160c62842c1d7073d420e188838306cd40a6072902890eb21dc43a9006a1030c2c1b387b310ee215436a507f896a033283ec4c10ba140ce02b81db206541c61859070a0f709b4057903f0f1d41e6431878ca0ef17a42a450758432187c122507390a61e1239ac8530e6941c618c8fe706cd41be43b87b2a0db03b42fd820ea0d70c64834d0010da91cee432873a8e17405c3855067a02e401a397c72f10ea3faa832c04d0125418e3c1905190ca1e3a825d0510f091e0610283d68e471d1443187388e431fa405787230e9d1c5e3c087890e2e1c8439887e7209541863a480ae8e3b02bc3a287490e2e1c7439887e32097412c034505f90a61f8a82ec78910561f9a82dc219047d416630f905787be105a82ac08105ea1cec3cec8650f39414e03d84af01991d564298754a0a3214c3a4504f815e1d24826c71d0eaa04ca825c007082140a603a819d20511d464318750a0930b6402c833304991da64208768a06f40dc3c0504790c61e023b2c8650ec91f7e43187dea08b02bc3a490438e3a1f8c20750418eca40fe43287468e3705843b2871b207b1d1c057503b87720e6a0b8c07702e140e607d81388eaf1d5c4208786a06f218c39850358e421e22819c335027140c607382fea05f1e2405787210e9905d603b8174a05b086411e4175820605d2815c2f5015e1e6c4318744a053012c0495027816a02dc1cf5025843a0932811c519024d212634a87298e522122810c6b90e12407e7b086d2a03b007c80dc03104694066384901790ea1cbc433c8670df5405603b81749ec7102c2a447b18d723d8a1ccc5690c090e5e1cc80c7072d1cb639687b09fcf3f9c3d950138ace1bba112c2250d693f3e1b785a91f9d4046284900f90261b5c395c72b10bd40360f785dea017022424b500982b6060a803c6b91fd540162d6900389a617727eccfd90f65400642b87a190d61e82393c8590e4e1f341d24fed8df617847f688689fff1b2438883550ddd3ff641a872b0fa20e9a7fdcfa100653fe639787c89fef1b043854ff583ee0e9a7f9c3a706521f243d5c8770f553fc62ee8fef901a3fb643588309fd71bcc38547a38f460e9c39387cc9fd321d47f3c8770f3d3f0618d8fa38df63e8c3d147258e4a21a47e04fe588360fba7f1c771101f216c4074817902e21dc3b64fe182121ad23afc72b0ebd3f7e40f88370f753f7643b88169fb7205c7ecc87710a93f5e102860a9fab1c9c3d783289fa71dc47e8c85b0f453f3e100808903613f361b787029f970b5413c4fc98b36115c2474fc78de61c1c349887510ee21127e2c5dd09d3216442d883289bf137c05c84e89f871b041be83269f83199c37d4fbf803600bc2044fbd843e0a7413c4fbb8a7a14d40864fb981fe04827c6c3e91f193ede07d81209f6b218c3cd4fb38d8e1bc23dfc8630f7d3ec61b687029f5f02e406482089f5b016c365841e9f571f947d4c8410ead3e9e20f862b8c561ad27d2c0bf018a00ca7d1c85b10d93e8611086b48a8b1b2c2a2805b096e107a7cfc6e90ad93e7626080cc9f3716842494f99839e0822411c863104508462d084968417084405a820a9f2f17bc7cac4b309cd3e4e07583c506053e4626c87df10c6200a7c7c2d10cf93e3603d84b708c1152e2a586af0a8917de2ff85f70e053e2e2f685e50e053e260e9820704121c4c2f387029f0f151c2a286cb1f093dfe03d83e51efd3e162588f8380b60f8c20f4f8183a617bc25985d09eff11f425784609efb1bec1d2886910d61f2a7bdc6bd0ac21b5a7bcc5a91eef0dc43814f7586de3dce2d487029ee315d437d881710ee219a7b7c22304f13db61468f6b8df61e64425886e9ed316843814f678c6a3d4a7b2c6b90de618fc32086430cda3d8e36a87091ec321547afc87710e93d7632a8f5b8aba1b627acc6bd0dad13de27a84f700653d5e33482eb0d353d5637b831106ee0d927a9c22305a609527a8c66708e53d3e175866905193d3626684d317ed) (q (ReplayFast.packedGroup 6 0x13e42cb85c30b19474e07e81cd031605b28e8c0d7008611bc04251cf82da05c4085858ca39b0bfc06584e28347068c38151cb8bea457a8e4c0ef05fd471e19f8347238518c631886b4a38b0cc48e1c5270d694706075819d0096025409585a5236546fe0d281a322bd46f62d38702a3771c3c381433b86620cec1f5c3eb0d6946e63f4840ea16b01c416090b4a06f40dc11f5175809640a40ce9175054e17dc8d9820aa36f0b3c1d991a8a36b450c20451b3879646c61e18702a35f12c420f51ad824e169c0d851ab89da15d28d4c0ef0605469e24f87f0a34b015c0ed80cc90a7214c8d1c02d024146861df8702a33f077409c519d85a20bea8cdc2d105fd1d2e02b874aa333031c10351978772465616790a2841b17bc10651938c4e19828c8c5a50e05463e399877d8efa08ba8c6c3630386057a8c5c3b3059e0c0a8c4c2cf03be44627cec1df1f39461e1ed840ea30b13048b251838642090a8c0c347067e1ad27cec2dd1f391d061418740a2ff1b1c35a517d86160d928bdc46f010545e618c87a10f960e928bbc2a90e0545d607481a90916025289cc107020a44e28b9d06f10cd45c61908358a2df0f8c204516d8fe21d3c39887e922d90ede1db8702a2db01a4003840ea2d717a4273516982ee04a28b3c1770241459616e867ca09b070407c904ca2c7008c11a51618432411c11e83210729457e2fe8702a2bb12fc7c1515b87b610428acc5f7041d455e1da8356a2ab076c81c51538fa61bea8a8c4bf0199453e16e839aa29b068c049514b81d2122404b51498f2609b23a0c041042e02043a0826c8f1b01c413e82170f191e2610b878904d9451e37d91458fa60e9a8a1c3e70d6945060e287f0a2470b741ce511b8f561e7a88ad0170e0d442e0d08702a20f21b487ac8350bb943be15c825720ab0354020828720a943a607684e0a1c7200443650d58f0e3ea409950cf8dd219621a8c6cf06950d261a486b106a1420e82e8410a10303e409950718396448a38dc0730e351e3615b878ca0ab01b482a506780da4452385c6f30e15415e35e90809f4f016c7d3502180e643527fbc2b921c53d46251910a8a8b15142a3426b80e209aa43bc0dd21e921ce03991068b8312b42e04871858a43ba437c4a520ad21ae37990668f631bcc3d8486980b6446a432c06d21d1218e37b907090b71bdc841485380a208d2425c6f32041210e3798ff68af31bd42bc45758dea15d20afc06f02bd0216036808484db01c4136416180de05820b1c06f02c502060368080889301cc224444780e6111a225c0730895020e03680829083133c7a8427180e209c2226c07308991c1e379870686cb1bdc1b2457b8dea15ea2bbc6f50aed0dae37b836a86d31bdc1b443678dee0d9a384c6f30e111c36379870c84df01c4137483d90b620f23f5c85b0fd51ebe42d87ae906f21ac43447fb90d61fea3cac86b0f291dbe435876e8eff214c3bf47f190c6433a3eac8630fe11f4e3ea87d28f7b1f543de47a98faa1ea23bbc7d50eed1d863ea8760906b20dc41a481f906e207a409c8371025200641b88008fdf20dc3f74775906e1dd241fc84b107d1ffe42587fe8fdb212c3f646ad90ee1ab241dc87710751f1e3e38842905b1f1c41648098f8e20223eec7c70fb920a642088288ef721043bd401590ca00523ecc8650fb11df6432877c8df721cc37d486d90e21bea434c8690df5214643786fa8e3321b437d46ad90a21ab200ac719002944fe1b181c305820e2a89ac1b92269426e02c909aa0271b1c8094fcb80f23f2a7dcc0511f713ef603c8fbc9f2f03b47cb446180f6118204dc0750135025e03a80969ecf01647b3424d80b2093212ac05904a9094602c8250849f0164127425380b2094a13cc07904f13dbe03c8f6e883f016c20f413980ae04e204ac0750129024e03a8092813301d404c416f80ee05ba0b6c07702d905ce03b81729ea701647a9478d8f1a09b289ec53f0d6944ee28c83ef006544e629986b4a26f073c81cc057207144d603780f702f2057a899c48909c544c63d2879990961e62897c3c90e0544b61b682aaa2571c4c7b441ad80ae073c09c41ab835a1c040d547898f121e423cec2bb01be0e8c17a478f8f3a1e3a894c71306da3da2893c0b70cf94496010802f083d448e82781330b6a1d643e0838ea05b145c095482b8ba21f1627c85928f8320ac3e247858dfa1c041e743d5858a070c1b1902d071e1e1442987c0879b0f5437f83cc8fef1f1c3fb47638e72218c3b1512180da0354143804101011e26429877f045d1c7e00a871f0f11447e02c81cf066e04e23a5c1cf019902be057874b108220a42dc511d8e9602ba88dc0ef0962033288cc0ef222f12cc06651158e460212889c9ab06fa26fa888c2d10605443e5098a1106f6288a3f1c071209d1d26057874910a61f8c870510d8fbe1cc2885c0730e424392427c84f0faa1f4c1d5510988c6138a3a3c0af0fe61d1a883c3df0899412e82580aea20b0afc816510381de43fa880c7e10fe721943f950ff80f20b2c0664745815e1d14431873100d2001481750fd81d60822869c61f21a543ee1a1839ea1f3016416680cca1ef1ccc43287d907f143d621884d8a1df070c03790eea1e702e4878c0cb05fd43be07c90ed8646413a875c0af0e92214c3f190588faf02bc3a288630fae0fe2874c0370109) (ReplayFast.packedGroup 6 0x1132962c3e709e21022961c0eb078a0bea82cc4a720b14b0630f8414a57f099c75052bd858a072c83052bb80964aea2dfc5d50b7d390e95e85d50bb6390a95ecf350bb2390295dc0e70536025a95cc6bf0e114ade07581d101994ad67bf858f0a2a17cc2b652b381d6074c06652b19dfa10c478a52af85960bfa956c4b109c54aae16582972553087c13c487590ea2152953c4ed0aed4a5e02b9296a54b119c2328c4ea5334a641af52a385d63df2950c695253f1ca442e52998d8e074494c529d98ae051461e5299841e15a43879298a5371c3c363856925330d5c377529780b6152a94ac0ed01ca3152886d10d08294a4e01b846701054a462b98446a51f0144093528d8e720202945c63504a9057e0e080f902bd4a2616782faa3e3129c16180d708ce020c39c90790faa1124225801323e20574138527d906a21b292cc07905aa033207ac0f501f230fa914c1092029487e02a80328f1f1b3435a42f5856e0bd43c790aca4370adc10b827d04d9485625586190821330e25b8cc2a4171594204430581ce025a17ec305016e0bf24bfcfd10f9925ee88583d092e30e0c7ac8f611fd525a62d48091036925762608f8e92773d7c38349298e221c0a465c59f0a39227607e816c824b04ac00d812488eb24a44ae8475242a25ec44e856912e12276465889d00de01b490b88cb113a07bc3bb88390ee2203c2a788cb113a178c49d811508621432494d21512f6159c23a48e18ede20c2465c475119625a490a897b11c2153c487c117247d23862b3895c919748544bd859d11c21c0c388892912fe232c087806f00e2243c1bd925506d147f6279851c91c301bc038837111c2243c185836b0f721e64334921e92970b5c7de48cb8b3a48544bd897f00de01c43818711129624a40da81e3121e0dec1b487b50f96232c1d44f2d8ad64a0a4a5d21512f625fc03780710e1e1c444b889291e5a2384048894b0cce47f43fc906f24f93cb690a897b0e2224a44bf86f31d8b01b4038866905d63dac1484cc387d2107a40ec777030d11d692c84748ffb1bcc428447588ea24ec914895d0ffa25c42a8806d103a48442698ccf08fa137a40ec475127648a44ae87fd12e21544039921b1296132c26f8f3e88eb24ec914895d0ffa25c4905881d0aa211d490a897b00e601c466183f312963cb476284950e060a6c3888ee71252232e17788ca9e5b24ec914895d08ea1ff44b885512416207466184d307e6252c90a897b00da3cb424b8703095e1c4449484e701da06d464981f311393cb60488481113a04646b54cc3927648a44ae87fd12e21544039806d1e5a330c2698f2f250f120426f525190a21ca434d520ba416238290dc07300da332424484d31e7d48460278485241f0f94204520b92fe1bcc03680710cd2482c428520386121ea418c47fd927648a44ae8475242a25ec38787030ffa483c40ec06f00da480c1b8921a8ffb48544bd893b24522574039806f0ffa47d44b4881d2422252a909c81310d9484636384f90b8647542a18453089e107a40ec07300da0fcc23c92510ff11ff641087bd240511d623a8971242216842cb85a31036252c4b4889d101e0fcc27681190a1511d6037807300da154440e91f5242625a444e859b1296132c1f984750ffa203c801c1190a192076039806d103a1ffc80189690b36252c26583f308e9400e40c88310aa225fc2d79002a45325fc037807300da4a0c4b492610b4a167c4a589710996490440e87ff24514a162d785dea5071664279851ea11313c4844528189f249d293fc4f30a4549f6487927b86f60da293cc6670e3149de33391fca42b485442b87b5240549d62cd86b908ae1634934d2690cb949ce2008522a4e31b3c2a6526f8d9e0d32936c4f10a4149ae3898600a42b25fc35c92150da949a633685ad0e0d499e184926586fa0ca2931c6110c1e01541f38408a4c313c428f525f8802185292ec45723a9496e2e1858ea4b3043c4879257a49a49563db8fd11f69494e355831aa4a341bc901524f8b5a163a926c06f00e24802925c20507a149262cd84570b19491e3ba886ca48b20c42ee52438d0a1c1a920c5af0af148fe037807323ea48f6276923b903648e64078508a46f1aac1b552358d721b5a919c2d5073548c62cd8702a45f2164284869f0dad48b60fb85e2a457133c914c66708ed489e18d86a10dad4896279858ca44713e42c7520380de01c49015221a13a0e9a0fec20303fa033290fc06d00e20dbc1b8892911c248761758290a4371eec44e92198eea485e08c8186a42b1944465521180de01cc2cb859f2421484e03780730b4e1674908c96923ea2572907c66911c1483637d869d0dad482e3cc8293045a232a904c867061641bc1b55207a12e1b4a902cfdd23e9480e487920186160daa8fec07300da47f28ffd0970dad47f62678476a3f701bc03681f3030947e642c86d6a3ef1c4c38151f589da15ea842c2d5210947ce3f3905f206a4184005823ea3e301cc25387f0a3df01d407280cca3db006c11a51eb8e02123a8f4c59b0b25479e0278094841b03b410651e58e761f828f1c3df085a445e208910da21a01a27d5c1d301da445a437c86f1f5604ca8f0c7510e71477e01e80db04ce10d403451dd8b4606d28edc103035947662e684f90b1918260ea810302d9180e30486fd0c05475e0ea8138a3ab))) (q (ReplayFast.packedGroup 6 0x4c149f3842900b6016402b843b00ce3abc4568dd6a7cf1b1c37653059bc223ac982805900ae008400b86c70ace24cc093811727ce3362982c05900ae008400b86c70ace4d1c49988b7024e045c9f38d2d04ce050468d83c526094f9e45b823927cd4fc608b850ca7df134c45b5179861245e29f6c7a1276f1f2c745c2ef075523ce32b93b709a623ca72ec05b00b239741308e8aa7d70bbc48d53b78cae4eda4abc96f12ad4f0606280c100b6015c9e053e984b6052c68853e58d8e25ba9f1c05900ae36a40a08e1ea7a3016402b8145029633624b7c05b00ae13c42a4495792ae15642aa893692af255c2af893291e723cc11c896ea783152427c85d09ddb46a477648bb9176378694b80c50182016c02b85d10d8e13e42a448f78e224b8245dc05711ee159c6f093b31176387486ad0d50282051c66e50d599fe04f46c348bb818a23dc29585671bc202cc9d984e71175355686a824491771ba445d8d549c3b008400b81269aab016c6aa8e511c8e4f049f24de1818a03042e885670a564f8c6f086e90dce4eb445d923100b601640128017081235547288e471c3a4f4430e93e7a76224e26aac05b00ae05046aa93d4a7c703042b3852b0166008400b820f275a22ec9f181271a894f8e02b93cd827a36fa45dc6e906aa4f3445d88b691ef159c47b53b3818202cc107836f041123de47b93ad1e2d378606280b309ce4eca47bc6c700b60164374863f11ee37849f153e5885a22da6f0c021002e049c6f08d53827a050468548f7a7c603040598021002e083c1da8355024e016c6f0813d1aa635e46b183230c3a23da6f0c05b00ae37846ea842d04be22da9f1c05900ae008400b8dab027a049c69553e18d7e4f8249dc93b105d21f643e8feaa7c3177441793df9ebe43d6337870690fb43d443e53dd86fa210c9edc3a527b31f4c43f496986e225a29ebc7a106354f5649b81f712354f4e0a0814719c94f4671f84351ca14f3e18d88339fa220ca6aacdd1085a376a45dc05b0042005c45d8127022e357c2168d6e915b0d5445686e90042005c0a0813d0646159c0938d0d076a35529e6d3b100b2015c03388eb127208e47598da704ce050474683c527814f2e06180b306054f2612f82671c314f1e2ce8702a78b0164686825f19f54f0e8d68fb4a783016470e825f1ca14efe02d80571b7a4ef60a08e2ca777096c12c8e68a77322dc9dbc8eb047224e29dac013082d4ece02b8dbf028238c29d8c05b00b218fa9d7c25b1d994eb606280b309cd4eae15c902e8e2f1c5c11f5393821203fc0d7476381ae07140be857322f61d8c9c953a98b3a06d2211c3db0846103a9d3c215274b0b1c11f53a3824e04849d0c5a70a39437626c90dd100d4e7e00f8025005600c427b8520a73b1f6c3fa539b897e107a713c62f258d3886713825b1c414e6606480b9041d43ee16c90faa72f12149cac3e508c14e4e07b817d02c1161e2c39014a72308941265081838242029c7c1c90e994e3627d86b4a71702cc05883e500a600ca9c4c2bf04894e1e0c9889ca70b071c099444f8b36113c8ec5383880e014430a5381a4421b629bfc371036247749bec0fd20294dc60fe93709123044c08b8890a6f7016412780290199205e40b8184a6f313c49bbc6cf0d694dd63898fb0a6e71a7c3509302a6e3168c303536f89f21634661854ca6db1ae4369536b836206bc02580969297198c4a5865ca6d3115c24a53678c22183c02a920ea6cb09cc32f53638cd601fc9b0c8510ffe11ea9afc6cf0a854d7637e845109254d6e08e91dca6b300cc27b851f023a081a9abc5af0ae9438e8718840a6ab0dc404882aea6a70df41d35351809e026a9a7c3cf05be1a529a6ce95084a3a5a9a5c22b26854d2636293478e221bb29a2c7a106394d0e38c8fd1063140de81b8068a68336c474483231d9117862d685e0a67f15748ff4ca3850e328a99ec4cd0d254cee1ef903ea5d302fc058807b00ea4ba299cd27d0bbd4cde2b492e0a66b425436a53338c861842998cf5f0e114cbe2d48492a65b19a441b532b99fe33cc0bd8c4aa653215c3d08fb4a64f0c6c992c7a910c21b5a991c07500f20aba990c30902260c6a98fc30906354c361b7807500ee4c32844c59f2111111667c817b1885110e2218445207d4c761c187b0903b207437d531b9f46421a98cc857262f1e8484353158d7a4c4e84b930ea6231594305530f8ca21b52986c5a3040a06c2917c55310da1c64409922ea617045c18d91ad26131554983c4ed0a114bfe03d80770b324bfa982ccfb19aa0c8c12d8d01076633f2981c50926030c6c8d6c7a91029006603a8027003201dc8d681aaa5ff13cc2c952fd803200a411a52fb86060ab297cc8510e521a4a97bc84910a14bd615780bd01620c0a8f1c4a323c54bce37b8836a5df1af49774cbf9aa205f465f4fd59faa21ea978c66710d90ca69768328a5df0ca436b92ed8e5a2182975c07b00f2198a974c4e709254b9e1858fc0a5cb16bc2bb52e380f601dc3e2511b8d7a0c4418d911b06513fce35e831106ee3fca970c6c70ddd4b7e3948850a47348e438c52dda426141a96dc70107ad4b6665b817b1c654b5e43086d4a5ab05f464952d39a8e37e40be8cb6a5a30b4c111824ea59f0b3496352cd809e025a965c2270d694b2603882b70e994b1e10e824ea203128c1ef84172202) (q (ReplayFast.packedGroup 6 0x10ac2128057286222a472081411b9922ce10c902e9153233c46194170be210ac6689431085a015c4548e550282377a454c8cf1186505c2f8842b19a2016402b88b31b6e36a4306825b1b3e394c9ff8c71050e22a2729c021002e509a459c8cf282e17c421594311166050471248b3919e505c2f8842b28624f8c2f894171ca622cc244827b1d6922ce12d88cf1dc250944594ee184b622a275ac42b08c63ad40a08c929d6b0ae412d80db085600dc042873d20e605043068e17042a50ac098823c99a317b438145f1919e230ca0b85ed00b6015c2f88cd1087205146e84cd180b63cdc21894351e5117c646788c3282e17c402d80570bde33446e981411c913a1615f905a9ca7031405984e299a310f446188cf282e17c42f7805b00ae4d1c21988c3119e505c2f885ef00b6334471e8e4f80b6015c0a08dc899a3230c46794170be217942f6860d0e063344a128dd51c9e0dc445488b385d622ca727c8cf0042005c0904dd585be096c72e4cd18e06008400b90db00b6015c9e581451b6517c62f6805b1e7a10cc21c8f2b1e725064a1986048bdb030c02d87130be233446ea85ed23523b926eac05b27963b8421c8ee299a31c4c0618429085633442f693cb1dd133467768f428be30314059805900ae036c6ea8429084a10b42158eb504b617c479a8f431bba3d2430685ff09c63a147298463091200ec0dd942b19a117c602b85f10bda393c0a08dd89d6b3ad42f68eb09bab375402d8145028250e26eac05b00ae374c6ea84390bda3742a1ccf3d0be23922a1bc875212150d6a17860b28671c0ca18c021002e067c090542f804a005c28d942d8b421022a15c2b9042a0a1ca1553ff8166005c9ff542ba0ce0214206873d20e608faa14c04120cd509e1b88120a84b008400b90daa8470efc8d4542184ae4eaaa0fc4f111955076834931ea83709e43315419804a005c243851b0811505e4678d7911854c969928fb4a82b38c42148e2ca80f38f42148e3ea2d7146470e4d798aca38726b1c6a10635354e42b8ce98f424c7a467cce91187233c4614ce999d2016c6a98d5f0872016c02b8ce31ac635842f58d75828234126a9c05b19d2358c9d6805b00ae338c2f481451ac133a606280b3085210b42158ce91aea35bc8b58d7899d3233c67493ad084a10a46a98d589187019c4614d539aa650163068d149aa701646938259118533a6215842900ae50146b98d6d19d217ec6a9540580ae50146b585eb27a6341aa02c0570bd217bc9fecce7028234229efc3070d69233e2e988cea1b70dbc0904cc5a82a1c0a097c2b90e9a40d4097823c998316242e848cf89a6220c02b93fd280e233c86d93df198a10946608edfa75a05046e54cc19106436c06280c3018202cc02c84e71c7e3a9c7c9940b0412067412c8edf074205dca0b8cc0998b031406180c10166016c02c940509ce3aac72382591f26502c104819d1dc20e840bb8cc5282f0ae482a54158242503e1b78360a80b0314059805b00ae139c0a08dd0a7bf233c44193fd0ada153c26985dd06ba20c49bc87a1060e0c72467d40f0c86134c9ef842b280a4f7c2158425281e134c44180c5016601642738eb11e5e18347418259119d4f7e4419417282a15742a8897912be25bc4c086b70d9e23e498f93df0f3d50562699414a82f134c44194150aba15444af86cb12dd505606280b300b65062a07d40709a60314059805b281e505421e8435282e50662738f36a82f220c06280b300b6436c2738f26a82b0314059805b09ce3ceaa07c4d3018a02cc212842d281e139c799540f885610b4a0384d31106031405990db09ce3d12a03c4d3018a02cca03940f085a504e2738d6ea8231e8418f540f89a60314059805b281d501e26980c50166016ca03940f89ce357aa06c5a524c1501e269842508564eb4a038d58a8170304059820ea80f016469386431106183468a8259119e50167e286d8a7fb134c06280b327fa139c6a253fd89a6501426980c50166501c02d84d3018a02cc21593fca8074eb4a0154099b760504715540789ce3c52a02c883018a02cc02d856d0a32139ca01cf072803109477d53ff834e024a9fec4e71e0d3c8e75f827f1d99380679188711c01363602d80571b1a04f468253fb89e2169493953f98d964ec29fbc6b90e0d4fce22b865ca78b024424b47218e42105a9dfc3b5041d434e1bd90069177215c3d08318915b4ca436c48839176378445693c511061ba406080b3041e10a49df48839bc24f1437488ad018202cc02c8057041e4fd4087888306920dd447f891b27aa38e63d18fb49107030445680b3041e37849e286e91176016c02c805711064f544758e2d1c36361c24e832301ba04c471491231c720b1c86953c5915a378445d8567018202cc10793f30042005c09380c10166083c9ea8933278a22da88bc013000a445a9e2c11727894fce02d8057087610a49a3cdd70282392a479c4311b9122b63888de1018a0304059805b00b2015c0108017115a1ba436f88f3069e1acc9a381270a9a17449f993f580ae43529f9c20927664f1a9a3c5671bc123ce6f08567115a22ec4799346825f04c4097903ea7df10a42188ef691e723cc9f788c2a68f378445686e900b2015c01080171b4604f40938d1ca60b1cc43ef840ea3cb479404148ad915a3abe3648355268d22b63888de11176) (ReplayFast.packedGroup 6 0x1d8e2f98d13098e1d8c0974c618e721f542244763a766015c0878429275a31ba2f9cd131aba131c0978763085a109401c85e90bf635940a3809f00ae030402c80211b16360c6ca8d9318d61ba42f9860d038a31846c28d811af6096c0b681771b5d35962168425007217a42fd805700b2051c6c58d831b2a364c63585f3095231846c2806d01a20ae481e873b0c1a36040898dd68ec7131c6898edf00ae3574097810f007210a42168ddb0ec631be9e98d8e8ec71ba402b87630c1a17f46ce8d751b6a036c02b80591b4e096406080b30e060f041038d6502ee36bc6374edf80ae10942148dca9cd713b42834e5d89d6141a727c2152841380628a87029bab1c0c6e9c3c92815373e08790889b8b49f42f14db38b1205ba6d2d0ad0f264b222f9c0c5018602cc2f94d9b82fe05e46424d8d80ae016c2a580c501824a0c2e84d7d8756178c41a87d09abb04bc09e8d5d098e015c2158dc09abb04bc08793f5098e015c2148e552799344e09e812e98d7031405991328be70bfc8d484e70be64dd2263c12f00ae016c26388f3827a36f2263c4c7025e04f402d80570296374a263c8f3025e35746ba803900b6015c72a8d8d0dd21834689813d00c636cc6cd8dd51b8a36946358dcf098e063407b8d7c9b4b015c02d8059027a369401c81131b5f085415c90551bae0e8439e907322e208f2263c05700b601646d282b91caa37446e7818d1b5e35f43b4806f0386131c88e4dcf818202cc00b82070412024c2fa93749b5f015c02d80591b4a0ae406280c3004605dc0c68d7d00de070c8c681611b5e15bc9cb82791b9e09ec24d902b074235926eac05700b601646d2860d1b36085415c86e9018202cc1da8dd5040e0c840bb823d0f061cec6eb8d6518d5375e14380809bab0ed41ad4d8d827a016c02b8dd10876375a479c12f1aba363409e88f29b3f0bac1d548f380b6015c4798dd09b1b39549d685ef252d35e610288909aeb0f149e54d65818202cca0591bf040d35760978d57021e36326abc147025d34d62cd84929a27375402d8e5d04b239aa287c5f30a1d33d600b91628ec7009400b859f2859011e0238762998b15b4461c5a50bf313c4291450f8bf21c0a180c6cb0c7d08ee77091a8825f04bc21a823b11860c042d68cf51a2617ec2878cc500ae016c0a08dbc998b17e42f9805b0042005c6628d650e063874090856b281d33162fc85f300b6015c662814119c533163748021002e3312287c05b1a0a38b42878e4a9a274eb467ac12f086a10c411d88c3060216b402d8f071abe143c79d4cd78d961532467c287010904be11d812f11860c0402d8ef71aae233c66b8e4f1c7a50c48e54cd780b63c9c24f80dd00ae372466b8141280d335e02d80591d4a015c6e480c10166083c10483b503163802467c0c50166139c02d812f0476230c02b8dc90bf6050471e423b919e10a4212812f0476233c212812f1186015c2fd8cd719c205046814cd7918635e4467c429084a04bc02b8cf519ae3b7c06080b3275a38fca1888cf225e083a67ac05b280508ee11d8d5899af4eb46ac450f8a1e433a416c82d0eb5143e02d80570d9615342888e1c847735e4461412f918603140598025002e33d409784090a3208ec214842d1ade482c270423b802e009409788c31b3e1ba4204850f060216b402d80570a9a1b3c1ae412f9186008400b9023060233d46cf88c31a2608ec66b812f085a35bc2fd81411a1933963f98448825f230c6cf830119ea344c11d8cd70392168425480591dca339469a8489090a349c69b8d6700e60f7c0974d3598aa17ec675c1411881339623185a119ae07247728ce50bf6034401b81c900b218346758067028233eca158cf899d7050467e4ce59aba34da66bc5a108c6030c02b8ce5091217ec2fc8c3d19aa1c0c0df8cd72846336a66bc05701a200dc2168ceb00b2336412d942b0c1a335a11dcd13060233d42548d9f1186016402b842d1a6a4eb46728d27039235d462a848d090a359c1ef8ee51a6e01cc097c2b904b6036c830805f20be04bc20b800f0476413a6bad3ad08c6357469b8d751dcb4f2c770c3c7234135d628a8f9e9abb034401b80591a4e096ca1594049a6b031405994129a2710a467acd9f11860c0402d8ee11dca357c269805b0876359469a86e900ae338c0e4849f01ba01646918cf51dda4184839860d1a26096410a8141047a3414190832306b60ed46a74cf580b6015c6718d750ade016c69a805719c6072424f80dd015e02cc02d801700da01cc0378c511aba33d40c68485012934d602c805b1a460ae41628d351a9e0ecc9e54eed818a016c036807318a24e5c6ae4ee5a2d6230a395c72b0db13b8e337837d25713b8646193ad22d6016c2fd80571aea338a6e6c7a9063d367e6cf8dcd1c39367e6cf88c3018a02cc27385fb27e93ad62b98cf29b9b367c46185191b9939562fd93ac9b9b0314059908909cd367e4618d9f22d635126cfc4291186016c8b58d4099a31acc358854c98e310ac2198ef6919f030405981a10411230e18088a98b5a4a5a2f8c6d520020c6a2f6c7130e060f0430245e588723c1a180c8cf1186505c2f88429084a10ac2f288a90852109421585e50bda030c0598021002e1c0c72990db06011796a178f350bca3cba454c8cf1186505c2f68cd1115250c430548a9919e230ca0b85f119a2)))) (q (q (ReplayFast.packedGroup 6 0xc62426c84d0d25540e9509090aa03169ca72c4f129c953fea2f837d27b553f608793faa9f704648eb54f98aba193c96a54f7845a52c2a7ac6bd23fd532637a94c8a9e720dc3e583aaa9e316bc87a54ef857a40aaa6dd4db0d3a1a949935411a8221b62a76c1ef030553ae2a79282a9d31dc43bb8fd10df61a9418d54e7822607b4a1e54e58ace1472a71cb3117560df460b54e189961772a6fc10f030d5376087931ea9b747fc9b6c7190d424db2506d1ff0d762832a6ccf5f10854d4e0f99352a9af01540288522a9ab0df47be47278e4e1b52a69c37d22f1402e2d4900aa45f046491754d1822e1422a67c117290953363d494c6a9971aec8ff54c989da4b72a63c6a10631531608b944aa98707cca1e54c181ca024a980d3010a1952fe11583f125151ab618486c30d5952f60fb8dc4a9771b341a754b989f24d7aa46d48d1eb152de2b48600a96b20543b0814ea967154c8ff54b186120c626e6cdcd0df511e603f8478a95f03bc17d5203a4061beaa56cf6b052552ae2a994a98232512aa53c12f11d552960268094a9470c24a4a54a183e6451aa4fc2df055552762a9944aa93712bc300544ba6e6512aa4cc54f26bd50f61be943ca92f1aac2855001a0021b4aa4ac22b0631524e3d387a910261bec351850aa9230464a47d2530a15484e909850ca28b451443f548d861222ea63fc06d00de322463f942f00de01b423a92d10c3e31daa45c6cb0d69522625784e6a90f1b143205485a8221b5aa41c1ef1b895206064839ca8ff1a7c7f551f98f6e1ae48fc547d86da24a2a3dd1d30c0951e60978940927f04bc49f5477825e246aa3ac37d278951ce0ad9200a8e3032409c546f83ae0e6a922c819248951b60878fb4a8d705449005469805e007c093546786120c72a32c1170635518e35c9010a8c313ec01950b3a1661b5a808c1172021517e360837d0e11517636586409fcf3f9c8be545b8dee4b9aa2cc37b21223f648be54579fbe47d2a2acfb5200242429c4d38910f5514e7f48708a8a3193c369544f87e2183aa26c1d5020605baa25c6d72893215c71fc7a1101a38faa23c6ab0a115116115944387e21852a20c0ed09cd50fe45d86d8a87b1e8c98f53478de64d1aa1dc8370e32215c7e88d630da950be32b942ea873046418f54358cae183aa19d2130a1550c62698dc4a1eb1afc87a542f8d8a18e2a16cfd1063d3b4e34786831ae1388e7678e230bb23b4aa08d41110ad50ae27693569fb713b49ab86b91fb5503e08c940ea84f13f435a54258a9e152aa10c1030a99506627e813524e1505e09a941389fa0432a07c1f3263e50164bf83aaa8073f4440d4fdb9fb61b529ffc5530a19454e17c82b28753454c1d453e5818e083a9e6d2011fce421a43ac8750dad4f267af93689aa7354c7ac53c5a4423d629d9c405274b08cc30a538990b242429bfc7b726db3f4418d53698cde4ae29a3c83710ae424299bc37b10c54b56379883710ae4db2964c6f30d724c4a960c2ef24a14ade1658302a55b1b2c32c488d825e223294cc54f251714348d6831ea4fb04bc499520989a61a6a8ebc1f3030523860f985e311c2060a8e5c38310b63cc685487089c8734246b585d91ae538fe92985089adb1bdc904481d82322072685c6f30d7247fa2edd0970db114162a78d6d0baa176c72185051a1535b66b68f310bae38fa6b6c5051ada175c68351a183e6371286ec0dd21b946362d1937e92e31b044b850b5838642d282bc6f720ad38869e48e208b7f127c2df486f839221ba7a8c0dd1ea1255e2a78956919f0104467517b8b364da28b8c4ab258145ae06b917aa2c703bc956514d859e4ada135c2c104d544ce25188728b83072c2e05075858641d2223c49b088d33060ec8cc09b6707646d9442f81ce10ba6c6d0891b1944be2d493c4a2470b447c950fb83b643ea88bc2db2515436e1be8842a15b077c891505b8206475a106c1d30419219606888648b0f07642c350558ace4f927b7c70f266d3b0e1698f6e9d833b0c2128ec0a047187c38b501f89823e7e16b80cc9e93133c2ee4f3d8de61bd44b64f398dee214279ac06f00e613ac279857b12cd3cae10e824c9ddb078c16f83d6909b20044264ee5859a094a76fc0e52299380610e82509bbb0fac8d74dd788c2198a120d1170481375634d929f0db1374e06d87169b6b1acc1a74daf876a4a6238bd1170e2d36762608d9b83be17426cac2192711364e0288128997f32fc6ff4d8b9b364b546f44d838c8a194453045878216161a6c0c215058a08f26bdc4f30b1d22760ec889c9aeb035c25090669acb1ae480f8706888f0f7423284469abb189c9cd458b8216162c80a4cc1897233026abc1032065344e22a865c98df03ec1988138907b1b2c31c46a98cde1c2443d87af107a0c9c35486208fb30b34127442f8536108e027809287ef10bc237804301ae12741ed84230fc2417c3ec880707ee155426c48a987b612748e890430e7917ce1049375040d131e30f93a4825f015c2638d130be610ac2148dd9275a015c2f98d13098e04bc21584291bb222a46ee85ef0ec7051c6c845f39a26357426385f30ec6355c02b80c50166009400b842918de138476f8d8f0812374c7004c6f818a02cc2738425085231bc02b8dd51b1d31be06080b300ae16a463782091b1d31be02b8e55090e362a635c5a90369) (q (ReplayFast.packedGroup 6 0x19ec31286270e2a1c0c2ce85a70b5211841f686b5060e14142e881dd0a92153ca1f92f71eca0c62282c3710e2a1c0c2d486630b3a1184017823107da1ad418b8505067e49c2282c3710e2a1c0c2d486630b3a1184017823107da1ad418b802500f6169c2ce850506e20abc043819b034a03340f0c13703c114161528303016a03ac80a928f035506a633184bb0cfa08cc11885c70cc612ec03d866d06e2030c05b80c705a20b6c16e81a90b3a117c38180330e2a1b8c28086db1aba139635a81050a9106a61b882af26aa1394331844108c2174401783ed202a246c33193551f1a0dc4157807d0c1a08ac3218441146a1b2435a83071fb6169c0d281a91d823b64426850506321e943cf87291ebe3f745cb942b2b8e29a41778698972f2d7ca4c8be68a0b2e1c5ca8b9709a613b428292458b5e491276cc6f3060e3b645cc8b6317ea421c1bd93c90f3d3b6633393429d83190c92d884d173a29c45b38bc305de134c7608ed906c637ba426c4cf0cce2134915549986f64da292dcb7f17622a245fc8bdb0dee0bbc8bcc4cd2bad45de26594e29fb71c0c371935e946b08ac38a91770b4e06940d48a3525ee3d94843831916fa2ddc5b78b650d5616bc28284cf24893d96379879f0f523f7437d866717ee2fc4a158be8946b28d4711c30726ed28d6a4c943e923708c432183170d6a1adc363935504561c541ac91770b4e069448d917925ee574451a8e231d12573c5438239183128d61778a35150e16bcac0491b8daa215c3d0908729622bdc57a8afd1fb62bca2e3c663097601ecae582310466574c7b2891b0c1e0f94230925b0d9a19ec9d885c6a4b7183c1f284bb08c257342d1925a9237198c25d95cb2ba63d9411982310cda190cae2867d0c4e246aaeec05701820e6c1a4491b86e2168c8dd807b123624fcaee845f0b8d577649f86cd00f6577423055d58cce1bea48dc07b2bbe117c2e3812f1282246caea88fe8b8f168c1b881fd0066171c0b495e1810e06c2aefc6cd00f6118401295dd87da57648c6c1fd019a021c8c645c78b4603340b385c70066576e280858eabb3172c09b854cab8b0dc42d191bb2b89575e3339250a5ef305c37a92f6abab0dec3d855d381224d5422b82d1060602d4101918cab970dc415882ab010e44427b2c3710b4646ec33184bb00f608c41198f650c1e0f9423095cd2b95573e59f8b232b9e2beaae8cb9b176e2d3433386f32635573e37b837b0cce3df2ae6c4bb00f61abc280803301864ec433e55cbab9a19ec36585a30d6a4ec418b81fd27253d9625d807b2b96117cae786af0a0200cc02c805b018604bc33e893f128223ac47f83831ec9573e22f85a3097601ecae6867b0c4a1ad418b9393004207f2ae6c5a30976496e03d867d018600cc0b4925aab9712ec230802f07da0c5c35a86250cb157263339312ab8f134c2678bbaa9c70fcc2a88f2ea5ef2ff45db8a8f0cce0bbc97b5179a9c62eac5408b3105de45e29c4d38927ed571633d8658ab87172c30155c186ba0f32adfc5a326e956f62ad85631585372e365863a9b93372c2148dc8ab7715248cf854291b704bc46d55b9816e02d41ce55b786c20d3aadac5ad21b556ce366863aab630df41d255af86ae1bb29ecd3d90e1156b63f98804a02f0df480b936889b7137426d80ccab57169c28f55a986125694a7a55a7821e54e2274c1e309d13f961fd8fe4ab4b153caca851eab47202c28455a187f6148aacfc6ab0aed21d635c8874ab3b13eca4554d98b5e5364405559ba1421362acccfdd254d369615b8da4ab2f09a47a75509a35a142a998d509019921169988844ab2b043c7e0559386125192ac8c151035d563e2b39260ab1b15542ef558b8d3e15da6e2c4cf1b8956262aa8117288f1c647e0880f288d561e08b8dccab0b20dc3e58d9eab0704f46db493b9276177aac0d0db2aff3fa4a58536da6da1c2aabec1f729e555ee0fb8d7c909f213c34d557985d63d5cabbd55d074955d67fa957392fe0c6a310c2390c41454602d9150aae3045ca9c556f899e4942ab6c5470a9212f42e8556b835e06c4ab4c04b024d559e08b928aaacb0b6c9c8556386124c2aab0c60f00aa08d27b0c6d71ec21c22aafc55f1795557639487ceaab703b4107955981921392aabc2ef1565555617582e9149d49169228574aaa70ba434a555189d6522aaa7c2eb25ed553600e802d024d552e7f88e6aaa930bbc50d5533aa66551e02781b2a037406c204554585d61a52aa1c2eb05d22942aa0c83710f21c32a9fc4f90d6954f626185ad0bb94c2608b9308aa7708b4540553986123f02a9bc55b298954d60fb83aaa01f1af48078e6a9f8b3f1436b5533835e06cc0728096aa6300740188408a41b48343d483190d4a1a848ff52e589da4b92a97cbf907e62f6aa96c669240d54ae2aa855917b154a62b08c08851b0ba414646a98d821aa2a93cb370aa22c62a92d1371f0d5486a908ba0aa470b9c1d255218aba2e22a8fcb290aae2c52a8ecadf05d229ea805c0ed2015546e35c86bd0d762cf2a5ec4cf29791a4e2678692aa334ab435a4019816202ec1078018aa2f083c0d85515835e06cc072820ea41b21849064a35946a0bbc5855513892a03a42735511899e441aa87c6b9264d543632786d8a97b157ca5e550ba4a615da378c6570de1542610083d2aa0f4f6c3845505845a) (ReplayFast.packedGroup 6 0x36367e98182918715844614d4f9fd23ed268fc3771221260677a861f1ddd25e625582152105258e220865c92bf1ed4488495b82324c7a488c30b06cd24262b0969e91f30c4419348f18b4e3f32274c4e911871b1c49f44e98d5e1b3c274812f0d6e23ac18488f111f2230c2d2810f0a3a153c99348f9825e24bc33384e90d9e1b2c357812f128223ac37995a9025e250437980c5018216642e892970a9e581a478c12f12821bcc36788eb0d5e100447895a90a2a146c6c648f18cce24ba274c93711f223c494b85ad0d6e015c01080170ac2049c36b84e92c5923e636586cf0d8e23e2478c6cb0d9e1b1c47888f992f2257c0108017024e045c47c89810186030402d805912220e7c7da83830f3e347c6a78f5f0c3e4ae2478c54f0d9e2424a6288f092131adc36589090a9e1b5c42b87a12b26256a484c3090c8a51944b1866f263a2422a32c6b70a9e1b5c42b87a128c95b0e94f86d4ad830c441bb8326ad7f016c02c95269fb7016c02c8fdaad7b194417486692a0524de0978936ad771ba494b4d818c6a57da38fc2150e3e3602b58c6c72d613b060488ec0919f035446756638b2e598aaedc59d2bb55ae6379965ca3fb16648fe444380e6110a1c6c2c9071925ee1b7897aa2c30afc8b053e984b24fa282ec61f20b2417412150838c3e420c2635405a80a3ed2b5bc2f905ee0332b5ac0531f7e048ab59c1ed1fc55ac62b486eaad5f3efcae556ad82323ed2b55c05308115aa6076907ead4f1a341d556a5a0125a8e7e98fb4a443488436a56a186165a7e08993269fc713b408a85091fc64022b4ec2d1256555ceab99636ad37351c09e8dc0ad3316bc4215153810e454ab4bc04f00a606aab4ac65f1d861902877ced11cf232dc8778e9cad27592c17f4e6780ee01d4733569186f6541ab47c07500f61252b46c07700f6164ab45ccc3235e123ab44c1352d0f1524b1e8546ad0b57f4b0646db80ee01d405880bb0db55a0e359926e821b1abc358810ca09b41343b3568187fe183ab3fcca70b252e5e2ce8b96acfb18cc35a567b86de08148ee56798b5a1812b3bc1df07352e5e5cb859323b2076406655278d9a18faa8fd51f2a4d59d691981d103ae06c2b39c2310c2159c605b93e4acdf073480a566d836a06c407e928eac7358e45db566b84b23a4ab34d5590ba1599e367938caccb0deca299086831f170cb31818f0c09598e2e192229fd716b47f5566186165952b2fc5c30c09597637a86f716f1596e1ff84f50a4559663508feaac835944578552384d245f2a8bc6cb284d3aee0e89611041d3ae637f81b49ccb0deca914ca39d72328c7324e67816202eca8b4ca780f6590264ccc991d7632ac1418e6e9933326413e8287194d326664c827f1ccd595e1be837b152159561bd8366aca70d841a55651abfa593aaedc1692bb5593e27c9376ac9b20ac2c8564b85960b4432f5649859609e2aacc0b52ab1582e308960b2c8f01543075289ac224a228b5c04322d559161109560ac87075c80a51ed805a47b2b20c3e500655876b0e8b570aae2daab0ec5532c3958b69fe8763827a1d8a1f6c3ed08c1547ea8f855d2c591e8e3d18318ac7f3b4412d8e9cac7b12f420f563b8d82499ab1ccb8506ee2cfab1bc37b074d58d622f865cac673bcc78d87051e3d58c60b3858eac5f04bc9dd88b6ac5b2c4458a8553163158ae3358a70ac5315b49af43298d720ca491a5627aba63542b12c6cd2be757f435a557faafe57cab11c37b15dd58863358294ac3f28dc523837714ad573e11693cca19757ec8658a26a777573c9dd8e5aac3b15745a9561b845a421ab0ccba506f62dbab0bc34f020e1ad2b0ac1df0a95584e53d8e6b1505584605b80b50735583e1988548ac1b1b3ca13560b8cc642dc30856099cd62b82b03d51b23fd57f618995fcabbb016406195dca297013c8a5560586621ad2b01cacb15ca154456e56018192107a8e1c533238557fe27c8b96ab9f0984ae741a98352197aafec315006557ee1be8383147157e609788b6abef0b6c12755f58ab615845e34f618d723d82af9cb4d07062c2aaf8c4cb0bc5557e74e82591cf154aea95955f180d57be76a825b1d41578e36784fd062a1ad26e1ce370282370aaefc5a709ee00cc08e851eaa53578caef9528abdb421c5b855eb81224cbaaf4d35f0d9e1acc1a54f3186f63cc41b455e78cce35b2a93d527165557962a98af2aa4354845c88ba50aa22ebaa90d5210aae154c5c655e397c230342a88c1aabbf155c2a98bdaaba704f46e355d186f60d92ae7d3bb1d11573618b9142ab97014c09355c5968a0e0c581557f86fa0dec57d5515965a2dc47aa8ba6a9c704dc938543f86f60d94854870ca7932eac2d78baea7631ebc43d51bb8b4646ea97bc66716bd496e07f81010d693f6e32b86c50c7d3d960e8839a9db3099c12f8e889d8316a424a4b978b3a163251ac4fb07dd246e843837b1fcd2136185830915ed1b6e10781aa8b8f4c648484505aafe517a0d4c1a90c2208c430780550cc60f942e384bb00f60dc4282859d2b9a1c0c38a86db0cfa030c063803302d21b1c35a80ff2a291b6e2ce86c50cf64ec435a803301fe4e4c08481b30b1e074c8f7450587ca12ec03d837108c24e5c2d4935505a20c0c05980eb006625a407e81b08353572c32185c70cc612ec220866d06e208ac30681a9286a))) (q (ReplayFast.packedGroup 6 0x5f6e3448c48afb34a54214826100765f32bebc36d05615f561d98c4aafa7428cbe8c3c518955f3e3488c48af9b037403457cb866e312abe4c4ab08290cce1998c4a916701c445957c78c3e12ac82f90730822004c26357c581c60b1c12d97c38852408abd4c61b206e5ea2be0cc3d0a7a31626abcd57189540de000800b206d5efe08185892029595e8568c4aabeb417c20a50adacae31040d681032bea30fc62481c50386316462683b51b5e42b494a97bd8d123172b2bc1b920b630faafad05b187e06e40e18c41189a03ac6d752558c3e0f6c2558416a1834954488415fa10243040af552b8c4a1ad2995c371010e06d2797c42508523cba63dd52b1707158cafa4b3d974e2d3c5d68fe313b52c2663d932a95f329ec1bd8a3e95632c245c1837716792a8e584837d06f62be2550c52f0a4a1ad2549caa115262a8c1c18abe9543595c550837715615eee29a853b0449361e71981451b0d58e6abf9638abcb55fcbdd837b2f3a0df4af257bbab8a154cbdccb0707062d2266acba71762154c5db4c67828a052c0a68cd498c7318c141827d18cd318e631827f1b315ede2a9811913ad5b6e5d2811913b1580eb6d96028a83150435a57b5abfa49babd9c1372f631b3c2a357af8226045c4d056318b3a58c2bd6c5a9091d359ebd68d6708d63152bd6c46f08ca314a094c04b025133966728804af57014c09457a9858e097c3a257a7a5a24b3c15857a586c249babd1c011081d5e8670d979f8282368aaf7c11713ed3b6676c95eea47713b491d8574af3b0dec1be8af6af375e6c0fb81ef13155e6e52881ed1329398e084816c9cb339647315799a4b6572ab11c37d2c455e5e5968b7106ee2e9abcac6c70ace1baabc9c66b05255e4637986f716b95e3e241857d2e25525e08c94971f815d661bd9758af1b07cc804578b89e2522abc4c4cf0bc55cae08c8fc09fb313b408a85089eab3d647ec8f549b17362cb9557878226536ab47c5a508025a3abc2c30b2615593605f80bb00f601dcb264e678dfa1bfc733578380ea01e437f82b0aae73f7c2bd52a38cd24a8a6f1ce29028236e2677c30b2ae511162228cee9917322c6f1817d19f1396612f826704ca396299dc4a326755e0639e905f1b6540fe0a98157207d32360be8c8c9e473c8c658577f8456480abbec6b10c7d5dee27885650a915de666191af09255dde018802f062d47a601784ff23d25c142c6533186e24cc29d2c40727495dd6158977381ce0252bb8c23124bd4f661bd93d92c6d5dbe18781110635257e1bd895f2c6d5db60e8926eaed705dc8f257698d7a41a4a585331ad6e4cc2bb3c2050c095d9615c823eaec7004c11f57618912479a8f2c0d71b66119c8f2575f8d7a4882baec11713f15d6e36683528c431b0c310549f86ee3d541d28269293d5d6637b8f7ca37b0dc48de5757a3d25d5644e858c9cff10ac73f573fae7e4982ba9c6f50e315d462d284010a395a16b428032ad3b1304b4e52ed87061af432588f925da4242748c4c109721972738c4f907d923e611c88f89cc7398c12d82591ce1398e73182611d215d3e186831aae9b0bbc50c41f98bb207e2ba5c0db056e44729c8c52727215d262cc8702ae8f16bc9fb539d87ba11249ce83f8ae8b13c4930851d2e87014c7db500f8aa6403aba0d0890b3e1594b9fc0530a395ce61c1831106c95c9e35e930e98f75ce4b938c7a8efb0a1c00980070efa1e0ab9ec0fd0202163ab9dc5a70a455aa603c82d72d515ce60bf8c7a98ef05fc0bc8c7696970b141214b09976a2d2c1c18b08a04712ac8115737878a4442b9ac0d100d15cce0de80e10e9d3fe67aa83771ff1562e2d78f5f1fba562c38357318c0203b4302572f8e1e15ac3755729ae523112b96c63f0cf95cae62b8cf702f63422b94ccf102f633ea63dcc8f02f231eab93c17d1bcd5b0eb61869aae4b19a4928572384b636a26e0c14d02823702b90c14d028236dab8fc253049e0ce4112571d806e0202b8dc0f902c15c6633d82770cbd5c5e1b781b0ae2b4b2c13c571389724e52b88c56f02dd5c3e0a681411afd5c3692d8120ae1702d406484e2ae13153c8ff570786220d9ab82c1d902d94db6379936cae0701c40378c7885eb085c13e82f4ab9b00c401795ccae0304ec62547dd8fba1d0ab7fc37123755bf64f489e30b5e2782b7dc70f0c155be64db899504722812b7bc22305a60932b7ad6cb04a6041c0638138ade747cc20896f1801a004c81756ef89e2151a9edd36905de4f6ab76d6ed176207bc4ed56ed83ee07b450456eb85a2439c7c756e9895a12842ee56e788ae47a2339c6730b621c1aa4dc2db04a517162e2949b0b195b967e99008ad631c3cb5856e3883618fab70c2690cc15b7e25c8460adbb1acc3588546adb715842ad8adaa69f0dd4423934e909719b442556d987260f32b6bc45f0b195b5627e8548ada701546535243906221e492185dca08301bc00190409ba70ae46e94fd58d823f5442156d19f5612c42a156cf8412081c2d091b2ad9b07340b641a3834a068a81dc1d120755b2e1128250ad9318bc7c156c780f20b4c0664db389460f7c20743bd820636ca1d8c3bd07621c0ab62c1c90265519607484af0902025400f8460a573051c0a08cda92bf257c3e54d7b8b3235ea94bc0db00d10de61bc83a4a1c71f6c1fc4fcd8cce438a674cce910f1) (q (ReplayFast.packedGroup 6 0xad4050839f20760e6c18a8c410766585c1a397011879440e1638c5d014212d4881515798ae4a740a68c4b18820cd48ab50ad839642b419a8c4c9aaf07240e281cb187a30fc6ab8c4cafc3088c32f57a389420b248305297989a072c0de8c59188203ac62681c7187a070c61f8103037a310405083c5041e170c80a51c9859647228cac25b252d4566968865ea24715bc2dc507f85a241fa151c2a322b1447e3368c4b1f260b2c32f47498e92072c0df8c4d18825f548ca50e1a23e312a3a4c42901ba12ac1618071223a1fc43a78fa90e621fa487087490c3e31149678ee518860c8401d80692fc230f4bd196c48e9301c416184ab01ba1d22870c0dd0e9e1fa48704a118c2e10524aec2c304d91e7630b879d188a0b3418182ff0faf0db4bd3479d8c2e187c4ae8c5c8c5b312462d868718b903d681a8d94814303d40508c550f3a314406484310876313c62d8f830c4e284207ac0a118aa03d424f8c590f3a3144bf480a118aa03d424f8c5903ba30f40e9814318810e36162824481eb448c62080f500de30fc0ea973681eb028462a80dd0fae03d462281b7071a316c12f981b0e890e363ce8c51071a31743138c4b219e18b2c0ad8151885448e0508c5501ba1f5c07a8c45036e07340e88c3f189a01bc162874504b6312c1c68c4922463172672cce509b11f5e30b879d18a2028462a81b70192606420f8cc307b20f8c6298c4f00e64a9401e87d6b03303d4c0d8c44aec701c4039981d188d307e01e8c4e8f3b03d4622879d187a076c62682c5036e075461f806f014231540e78c4101c210a424e906120be03240638c1ea84710848c34c1f882a45c430b867d18b91e7667580a118aa127407a8c45039a074461f8c4d01ba21c23cdc4a90f363142050c0a130311e6e25684a50a1f317462983e91ab90286bb18c3d039e310406c81d5187e01bc0ee8c5901ea311416280a1098606dc60f838d0c5a312c2988c5109521fc43cd850f1892096c3ce866925f1143e06480b509ce031ca11850eaec7032405a862d2de705048648c40a3930a5c8e440a18142036462080c9016a432431640a1814203d4622825f036e5d8c628861d085a5bccc0dc2c53033606c626576381ea311412f981918b202840db976318a601cc316981b189a4af483998210a6230f2c10c2c5064608f4007904eaec70fa407a8c4504be190c0648cc31f5a185cbb18c4f007a10d40348731208e3a14623865b0c755d8e06480b50485028607a8c4504be032405a981918b2129462980a1086a313c121c47d09c50286c108c5d0142606462c84a918a2090c39884a518a60fa4034862d006a00f4627847d24165562121d047015a03d462297630c2e3a141218c47304630f41918c4d03a233aac11c1dd18b21294c0ec65b18a55d8ebb18c59303307740e99818b03707440ed9819ae6e3102bb1c4a51986314a9c8cc4f1f0a314207ac0f5018e0e343168c5d18960cdc129863327214b0e317824e81eb03d4508c38d18b903d661e80c71422093419081411882312c0e681d303a230fc07a8c59189a4b0cb624a1194225cde0a08c3c942308741118c472ec602d462081cd03a230fc6268c4b06c65cdc6238c4318920ab413e8a10a5871d4c3ad90510fd26064109821d0446310c623826b04f609f49618c48b033093c6c086170c52314462d84a9085a1052bb1d763187a031c1c68c5d1896606419b8f2aaec7031cc0d8321071a05040338c5d188260640e681d3043a4b1c07a8c591b02185c62896c509525d8ac0dc0c7049a08741c6981918b958560ed9614b033310c132826118b6606462457638eb61fa420a47e590521f921c6c38d0c5b315c94e814d039e31021c6c38d303631021c6c38d18b6031c0a08c3d18965d8c622833704a60934316852704495d8ec108141187a14c462880d9036e076c62682c903aa30fc037906120e6417cc0e9171082e019cbb1581d8c3e6072c0dc1cf303630f21c6d8231882073c94e838d1895608e0a68c4b071a315ac10c4ad303e31640ee929c871b607c321866d018e0e34622981b187a0cdc12985311079607e25584ad18a214a462c438d8c36097c16381b7071a30f40e78c4101b25ea4216981d8a6231421c6c2c7036e050462081cd03a6074461f8c59189a01bc191824320961e1c06d87c3071a3122c0dc1411882312c096929d019202d40638f9318921a248648c54b03302d4063862923360c0c96897d6b02f003462384170c2e4b42c0ac60d189d604eb7b8071188d604614b82feb01f0c84126580d81ba437a120c42d04be187412050e18c2e4382c05c4b918b15f8616692cf04a65f846215809af9a09946218c4b066e4092c03c0eb0e95601624d83dd0891600e32d8c46b0031a1462a57ff886a5ff620f83e3189d09160e383231aaa41848279073001e09126aac009001635529d5c0710432096c9d557fb856a0b341678c45189a5fe610c83232fef09143ab9080afeb09a433d865e868730f41a18c4cafe70504bf8c1391879476e0e481c5037e30f461f91db18815fbe3ef83331ece3d4c62886170c5210542168c5aafdb1b3419e86b4afd7312c8248c42afd314a462b57e7885210ac62a85e918ad5f960de82bb0fe15f8e03882c120c1440e15c82bf1892440c62357e184b2312c19b8c44a43f450c90f57df8d22316abeec52d18ad) (ReplayFast.packedGroup 6 0x5c0412d83470c3e187462e8c5b2ec6018461e97010392312c079904f02824a741908323188231341da90cc868f47ccb788416821b009c3158c49021a008405080db098e0334030862d18a230f41a38daf893a606a1a3c347189a18ac624810d014246dc0378061187a07043158c4901b65ff21a3c62b068e3122315c62b18ba018461e8021004e028416887e5098e03343ecc0eb19d5131e3158c5d00c230f40e0806f0c5a3144b808499097612d43a78c5318aa1fa41ef8429081d0d1e08680db098e31140308c3d10e218b46288061187a008401380a12fb9043606d862b18ba131c622806102a2043461e81c10c5a3144b8080f301420b7416b8c4d188e0c8c1b183473032058c254849d0ade316462a907d09fa41da315c4c7188a018461e81c10c5a3144b80861f095618ac6d78c4901b61f641919413189936be315862d18a2131c622861f00c230f416597fb188d18ae3168c51098e311430f8061187a02843158daf01b615046248323189a445e88b8c4a9b5f18b462884ab098e311430f8061187a070403797010e9a1d3c81a87e91b5e312412d93b49b5f018461e84c7188a1f646258323189a18ac050911690df439462947d98c5a608c628462b8c5a314425584c7188a187c0308c3d038201bcb8080f30642413c2a0c62d18a2018461e80f30042009c05080cf01ba033462a84b3095e31644378c52898f00b431584c701b61f6462444c782a218ac263802d0a826062263c62d18a2018401684ab18ba0b6c26382548c5700b431582d906660932315c06102a20434016862b01ba036c62a8c4921360b348d48315069a0f1406c8c408c5718ac62d86291b5e18b46288c5d304712acc0cc061187a01bc0e097fd81e65c048274daf86424622315c1510c5a31440308c3d0042009c05086431b5e0b6c31597dd89321274c0d80cc8c57018431681510c8636bc16d87e5187a07040379701223a3ea431590809b5f043431c47c189623152316c7c100c230f4098862d1b5e311288bc3b3073936beb8091171b5e185c0308c3d0f820c8c62694130f820c84050839ea8270b3c16a8c49188e036c12d88b28c5b36bc3e08321005a18d4317909b0c594626b7b865ea22f1f041908061187a00b4050929d0282607c6258c4118ba445c6228323189a0b741da8394a27f313492c8c46a27b018461e8021004e028489e4daf805e36bc20f513da31203bc62690f90646311288fc689230a31726d7c7c10642018461e802d019602e412a8c45064631346258daf19d51f060308c3d2e0203cc3e08499097a12dc2588c5918a631540e4807301ba413a3e0c7c118aa018461e911f0282310494a90c8a23f018494e47c1a23e1f0462c511f81ba00bc20f861709fa018461e970101e6072424f904f00de355461f8c45021218da7ddd6c918b500160028068983f096c8ca8005800a08f23e0c0610a524a723b5c25f206e412a3abc7571b2918ae016980e8b7f5c04079802d209e15061908250881b0b6c31a840c898f0c54a09440d84aa0c8484043478ed61f043c9876720e60864191826b047a0b9c89f4061820a041c030854118a101861a3806118ba0b5c623970105a231240818c3f05ba31341b180db020a5f74037810701e610340b18769223a12a489e8c58881b0d1c0308c5d05b631141688c4904b60b5c62384c704325c0411f80db2fba040c61f806f0ade16fc399903d094612742068c5318aa46547bf8c1e8b7f0d1c0308c5d05ba040c16b8c3f189a311c1b182db2ff9131e1a3806118ba0b6c6228103187e0b7462682d7188e0d8c10c970130490186bee8347020630fc0378107020a5c042df8c4905960b346238c4530321e0c03086171d0a097c62d84c70c563142263c4ab207a036488f4061b0321e0c1a385bf18920b346228103187e0b2c62382192fba01bcb808fbb207a608c6288061098d608e1a380cb224960660818c3f068e16fc62482cf189a0b2c6238363059a5ff662282192e02608a2dfc5bf188a312c0828107005a0cdca4582508b7f096c06d85bf18b212b4bee8103187e01bcb80906120be1d3481a97fd18a2187c9dad3b5098d5ff6bee8103187e01bcb8083470196041c082802f0e8a3e9c62d8531087a315a3a2c74521be185cbe3c03d2ff916fe7dd80db2fba040c61f806f2e02418429e8c510b7e5f1abeec347019602dc0818c3f2e020084013809f038a06e40e18c59188231347ce914d05b231746248c4504b614f462890230b7f10acbee43478142041408385bf189a0d1c35a51b786420e7a1a3c347073d447e88f8c4090e746dc62545bf820630fc0379701038616fc3f29819093212fc26084bb0e9e314462c8c530fee15cc4395819820e0414a459818b04b1e0cc11d05104e1606633e85be8fcb008401380a1019e037406684b518a916fe0818c3f303231140108027014231742df80cf01ba033462a84b1096612bc6288c5918a615cc82c87e50b8116fe62e8103187e070cc0c8c4500de5c04c118fbb223a4184414905f0b7e314430f9171082e004c033902e8b7f040c61f81c3005e14f42988c5918ae1c142df91af18a9608e3659821820e607608286b49f77041408184ad095631647dd8c50b0335f2cc0c46378c6e1ad2c0dd29519d55c06af19701056a6066016824cafd321bc61e5701988a0ae462482c5189a))))) (q (q (q (ReplayFast.packedGroup 6 0x33462384c71d0a411c398917118a212ac3195171affe5f1c034410d858e4bac05080cb093204343198c5110d26002319c42d0e2d043603080a1072a04343f39035230604e2120d2eb014203d41688c55019a037424c84bf097613046288c5318b2439403987e720be40d4319873723c600ec62192cf0482311239bc25f04ca31149678c428c67028497580f518aa12ec62984bf18a243943f487370fce40d482f80730982316424c843b01ba0b441208c450c6645c4c048c3d18963e4c675517180c2000c01e803b189e310c812821d243e0c841a097e88483018405092bd0482313419097f3073a45861dc8c40a2b73124621913d85966042899c2ff04f62572893d80b18a5355624e842122b500166288c450572037424c868918ba12ec2608c5318b201cc1ef8429208a018405081c9187a36cc3f387e9206a1cdc6aa8004a22f06fc620510198ba12ec62984c118b210a41ef807301ba12641118c47056e411483fd1db068707240e583428d0b41fc25f8c5d21da1a1462d50edafc24b0a83fd07f01424dea866c5290a7a4a72864c0a121f241fe772907781d641666208fab98960cdcb9b4e558076033c0a68069188209840758c489ba70ae403080a10e6a41cc60f929d1aab0c8409c4cd787c61a4462d86891aba31723f2c42b08664e423f1cf85189d1e6e257865c8eaf311c0de97e28ea701cc62945e98c4e3e0c30a45c18272149c2999604847708ec6248c5b189617046208061014217a431287e318ae0504bf991c5187917a62f484b5224d17a625a8c5b01421d4c11d8c490572316c3ab8c4b0b82310406d84b50fc6315c37484e70cb217a430b862718b231443cd81bf068d1f8e62d8c4b047631242e0875b829a31023acd2eb01991d5e25a80a10ead170625a80a101da17043abc25b0ea73114316c2db0c524dea2e0c75918ae03b406d84b50c5a1d5c623873120f21d4c62282db0b811d6607684b521911d5e25a875700d200f401d98148eaf10cc2158c4f18a2189c7c1475380c202848239105064206b461e8323189a0b741da91608c5b03b425a80a100f20b5cb54874b1caa4a722e0c0a100b218a4b6392c7188e486c62145bf87c6357211dc4b501de0b442a0823b1895150627185a109cd131e06d8c4905a20b341658c5d188a311c30d825f1d0a1e2c3f484c718a210b48b844c781b631241668c4504be0b4462e861b0596311c742878710520b3c626839507ab018405081390a7a0c8462c87050b820f542b78132872b036462080db1892037462a80a118960f14836929c821b028406780dd18aa4bac06d8c4920fe317443480cd18a212bc08683df18a50d163ef8db28267405461f410d885a485207ac0ef20fd027e29d86b480c3018461e862d18a2043461f809f0952128c24e8c5918a631542c48f8119d5027e0308c3d0042009c050834518b2027c07a8c5d09820334c0d813320ee3102099c62d18a2131c6228429004e008407a8c5d068a3164b4e8c490266374c30b8061187a5c0404f83952ec645b40e39185189904ce07a8c5d098e31141a28c590042009c83b8c412d3a096c62440f580c230f4675809f068a316407a8c4900c230f42638c45072a5c043168c510c3e1f9207ac62d18a2131c622861f068a316404f839500c230f4b808021004e096c1a381bb18823eacbe28c54813f131c622862d18a2018461e97010a82027c2df8c5d0c3e091462682cf05aa3124623825b0d123a1462a878b0fd2416492a8c531efe313a04fc0cb098e31141a28c590c5a31440308c3d01e6027c06e80db18aa312489e82d1059604cc62e8c470eb2187c07a45bf898e31140308c3d2e0203cc16e82d7189a311c0e383230fc515062638c45068a31640868c3f00c230f4b8080f30b12314c03985410b7e317416e8c4d038e43b22dfc10d187e0d1462c858918a615bc2638c450c5a314430f91008a83032c1a28c5900c230f4079809f01ba036c62a8c49227a04cc3a987f30a81131e263810d187e042c084948a8a83043461f862d18a215bc2c4913318a5131e26382cd1892036c0308c3d05b231340e382d3188e01c42df44c7821a30fc085802f00360084013802d049a589412743958042009c05080cf01ba03342598c54868b00b41ca8c45098e0b64c078395188a131c16c8061187a07243168c51021a30fc08581092e0203cc01696c50eb61fa42a0904f001a105c30b8255068a1ad22a0c02d0a81131e1ca8c45005a131c3ab80db18920b342a0c5410c2e093a3abcc4d0eae18b462880f300c230f426396c50eb61fa43aa8395188a07240868c3f02125c04016904f2fc60034623841705a6185c93782548eaf18b462880f300c230f426396c50eb61fa43aa8395188a0724b808757209e5f8cc0b4757821a30fc08580db18920b34b8f86170a81131e1ca8c450642018431685ad021a30fc085802d19ae09421cac061187a0e5419190cd18990e562638c490c5a31441ca8c5d0c3e1d5c0308c3d03925c0407985411aaa413a866c4c7189218b4628839518ba187c3ab80a10642445a3abc061187a03cc16582cf188e313419187572d891f961228c4d18960ecc8514395898e31240308c3d03925c0407980a105a21f94bb1904f20ee0c841918c41189a0ee41ca507780c25cda315c61f04b60d1a263c0db00c230f40e4862d18a2) (q (ReplayFast.packedGroup 6 0x36c8b642d38482311410c8071093a10a408682b904b6036c8b6849d085204341208c450572096c151823d0f16411c3989195000e46e2151c1c70cc9090612082d305b6197a120c059021a036c050824118aa414c62980730686314415184a307be099c130823b1886312c62e92c720923cac19b82bd0c2e313461e81c70e410d0e1208c5500b2028425887588547090462a805901420a8c62c84b30eb10a8e1208c55021a018405082a3085a10ac11d8c5718ba0d0c1ef84a3057a036c039874f0fee0184050854118823eacbf945418bf6137c23184488547128c039824118aa016408680db054608ec62e82bd20fe1c7486f861700764b1c621434386860724bf842a3821a028497580cd096a317430c82bd1aae4082120c10d05be0904be78c5a84830434120825f8c525ef2120c24118a2043416f80a12fb6093c880937a848343b431780a1097e4dea086cc49021a316c12f82a318aa090462282cd0c5e1a12120c2a318aa312412f805b0142186c12084a10936317462982d100f60332120c61b1892097c02d80a1048231741688758858f0c8cbf84241989209041638c47057e0a8c62a80dd0c5a01c483090731b2a1d343c9874f0f8e08642a082cf0cee09c41c18c4c8c5b312c624918b252d186e1638c4704320afc62582a318aa0374624825f0196126425e84bf18b231742a090ad039230f22a0c0710e9a1e4c89942c7858e09648ad42c78546315406e8c4904be016c12080a11896186c87f8541093212f425b84bf188631646298c5d042a01cc9d382c7206a18f4817461b98960a8c62a80dd1892097c02d8241021a316c0508c4700e20afc7429073206a186c31680cd093212f43a68c590c7b42b49c78c3c8c5b01ec8c988cc8c37311c03880dd05a20b3c62e8c4d252e5e8a2a0d13d18910a8e62480a1021a097c258805b21fe08ec32f425f8c7a097c15185410c3510462a0937509cd0a8e3ce825f0c7a31443168c530486313c2128c51021a18f412f862d18a6090c62783db04763174255824108221d2482f887305460c0c6268c41059603643ab42a384be028412c82fd0546310a316cc51021a097c11d8c5d095618f412083df0c5a0364620873708221f84828830305fa0b2c13d8c47043225723a4c4ab210625e410c8c432392311a39bc42b09ce17ec62b462d80e6043412f823b18ba0b1c62884ab10e60c0c17e8c4b059609ec94b8c470e9a08648a4425f8c7a314412080a118aa1cdc629862d188e01e487f90f9188a1dac02b8c3d04be3d4416287c084bf06ec0e3825e8c5b31441208c550e6e314c87287e7206a1e6c3168c45057e36543a48f510ccb0c84b2b8c3c8c5b09a439b863d021a316c050862d0cc91e6e39b8c5318a231543cd879da13e31123cdc24121ca1f848288219057e3d448888c4b18ba4a5c4ae82cf21851cde6288c55093a10a406e863d04821cdc3b58c470606312c1678c4d252e57d4bf1476b81424f2c87f47378c7a028403d90f9188a3144120873718ba0b440668057187a600c3a4c49d01ba312c1d98c4d252e0c8cbf190731b291cde24e80dd00c20284163879b04b2310c62583c50766310462681bd227a311cbf1907320ea0c84bf9463d98a2032c31e830321e21264120810d0e6e3114be88c4101b21e7462a874918ba130425d876b18b2314c82f8073257a1f06bea8c4c8e930b1c3cd82591886312c14b83b3188e4a5c3a48f51224d1e76be88c4101b2126406580c5017e028411d9119095e440c62e8c5918a606fc03990ea8f370374be1476b847612ec4378c548e6f43c4380810d18b65e9c3148c5d0e6e1e6c62a473781963a4462c8749188e5bdcbe990588c7b032c181861b9dc2312a132c4292f99097e8b08c4c84830904622861704be444462e861f18a2330c1328c5522c63e1425885410929131ebf98c4084cb097c8888c5d0482311430f8c510c2e330c6298265189e3e0c065830284cb130c253803d0862359c9ce425f8482311430b825f23360bfc62e82cb0c3e3144661866284bf04341208c4505ee099462a827b0c2e097c628861f085231741ca8c43052e3e3c1eac4bb0cc50e5612c82150076463cbe6425f8c2e0284661825f068a12fc62e43458cda197212fc05b04be0332132c617014208ec62e861f18a212c4434825f8056107a120c617059a4b3c968824118aa46a4beb82fe8483185c9688c470142090462e82cd26f6097c62887490f3a3162120c2cd23361f5c181410da5d6043430b87370482311486492cf21c2310c01d825f18a218642168c5d00d212ec398834518a5097e16686850f81090608692eb0142186c30e8c5d18a20b448a8410d821a0164622825f1192312c0868241018642f2120c059188a097c02d8c5100ae0e54321806101423134b5f82c5253a18cc24e97f31896315462083c520d90436086825f04ca31146218c4b059a40947d58f93188104361208c5d25d6190c050910d22e2311431e82c7021a43fc0668c47098e0b3c0388e85189a1e1c839882923060f5461e929d038e0c8cc0f876aa30710f462b8529303e4af462c5171a21a09049758643014243e420e883ca21b4bac0509171188a432416692cf188643848868c5110d21a1462a50e180c203641ca90e118810896112824ea21b10b401d8499221945c61208c5d25d60284163810d21fe) (ReplayFast.packedGroup 6 0x8de0dd8071188e001461e8003303608dc3ef97df0446000c05b92d1258608ea11bc73123be316c12f92d08377001461e81c70006033c05b87f120c21cc482f8237015606ec6248c4f0262477c1308c5b1886389c963823b98a2185c6aa4237800a30f4c0d80028377001461e81c70006033c3f88731017202cc0588061098602ac62480f118960cbc19c810d188600ec13097d921be04ce628843b1f75043610e921e815741dc00140078006001461e814118824a7411b8c4d038e033c03080a10d9e21c41228353187e185c359816d202a1674003852926dd001e00180eb1892096c94a8005019e3144938842922da16243a94005800600140758c411896001c0a68c56800f018405085c0800b0014628853118ae02ac21c800718a902ae0028c510a7a31642988c57189204346228003019e374c403800718aa127c2ea84d919ae1a4495286890a1e316a003c00518a214c462b800301da1d6a002cc49021a311415c825b000e1cc43ef9047000a02ac169823f0026104a055c0070e621f7c0028c49021a311415c800304b6411c0308c5501e212742078013047a0c840d64005800e1cc4624810d188a0ae4214842b18aa315c169852d000a3162003c061014204e4624810d188a096c00180cf016602c403083210d9e001c62c85370a5a315c2158e5500d2310c01e81bb1f42487c62740078572096c00184a9015606fc62092950852099460f800723721e2a055c003019e0d1c1698c55085202aa086c06101425f2c09c40aba2da0004132400589521f7c00180cf082a105c214800d252a445c3f84003800631440998005097a355c62c40058006314411d8c4d000a14c48ab40058142000c628805b0476313492c8c47000a04cc61e81c1187e01dcbfa80cc800b08ec6268133015631540868005187a072488f8c58800b02ac62a8005000631441208c45021a036c298853d18ae316421c85d51986374c629880709b2335c952423b8266000c1218c50826704cc6238079015631540018c5100b60434050823b019a0b5cbde423b821a000c62880ab18aa12fcbde413381563154002800318a204341208c450572096c06d80711166418430b87350262313c1f1939b2f7904c601e84312f9902ae002800318a2016c0868241188a0ae412d80db014212c4055823b25d6033416b8c4700e204c483088b30e6a185c8ef87e2826302ac0018c5100b612c405092eb019a0b7415140ab80063144258805b021a0904622825b01420b1c1519259188e02ac3fa907302624412055c00318a212c40998617083e0f640558c53000a442422441338156314c0018c510962028402d82c7054649646238241188a0864002810d0572096c0308e850f0641443f9827109c6118c225856f02ba04ca163c0ab18a601cc0018c510962001402d810d0482311415c825b01b6028422688b3058e44fa226c10d0482311415c80db0156314c03980050e9e1fdc0018c510962096c3a28617083e1f941ec8c570a6230f40a0854118810b1e002810d0482311415c825b01b60184050904b06420b1a151cc4d0487071c0e597c08157000c6288cc30c2e09040018c51021a31740558c4d000a311415c825b01b6091461e85310a7a315c62c81cb0486316c21e97a8848702ac626800318a2001408680db0482311415c8245187a14e41f484b11f4e06ee03080a102720cc462540ab80063144258800500b604341208c4504b6036c0509259188e330c30b82431d0a4eac6279047007a1cc48ca843318ae14c42948c3d03923162002c005253a001461e84990156316424f96f318a902ae001852918a100160018c5100b604341208c4504b601840508139064214e4298853d18ae316424f84ad094a315462e8c5304764bac1f49053087a0b5c6239105208e1cc48ca91df006a313cafe878f1f09000e00280ab0005001603080a1089a0c84bf88003089a0a8c626810d0482311412d82b9000a315416980db0e2e02840e481bb18b2310462597e7277d04c61908061014204c4bf8444d800a315408680db0482311415c825b05a618cc11d8c5d0e2e1094627905d18a60d0e257824285a7187c1a140038006015c22684a30952314c1698c58889b001462a810d0482311415c825b01b60d1c31583438c3a08ec62e42d3800a315425980a120a60d0c21297e705a50d0e0028c55021a090462282b904b6036c8118c5d04760b5c30e8c471d0a1e2c82387e90e62104c00391948007001462a810d0482311415c825b01b630f462583430c2e113462e823b25d610b431984a918b233ac2f78003189a3e741da940a8007096c1918b4b0f0e411c7d48731270a000c8ca444d821a090462282b901b611321a1c10d0482311415c80db06863174226c4ab0c550d0e61e800518aa04341208c450572096c11d84b50c3a11d48108ff718a6316467585ef0cb6311c74290470e62477c169cc4f08fa1382002c40b021a090462282b904b6036c05097c5000a10a424e8c5d0e2e185c1698c4700f20b5c0668057187a0d0c440916c8687071c30c8c4c85a70904622810d04b60ae424e80db08521c5c30b97c518ba102c002821905a6313416e83430c3230f48d2807700f630fc62981c507be31642968dd30f221fd4138815d089918660e4918518b115fe2bf816e868709046228071093a10a408682b904b6))) (q (ReplayFast.packedGroup 6 0x585a0c7c6ff031d408636795d88f1f0c4c3c74f9f8cba198c25f8f9e9ff703948f34f2f80a23fea794c121024a014c8fe457f84fe5c721ddc1d724b1065e0ec80fd032e15fa1d7c3af077536d63578db49b3b36742158f2e9b3b367421984391e4d36766ce8f28a02f4fbc7834ff78b3e15ac387860085b30b6412943a98dee0ea2234c4ed10da532440f84690ae92336b1b909d119934d60f98d7c8333066469a4fe985de53ca7ebc66f25f121f62d7887c9f771b14a17863f1f57184416d8f2a9ca339443748e309f5319b49c446938cce1a4a7d1c1f72b193e4e12482289ed70d541694f678ad6147a7a8d2a10da93cde2d18fd69d73043cac84e118d724c3c70888609d0b59b41594e558cd24d1a713c5a32ecd38663628e138cae1baa708c7d32b61374e34183a49b8b19a438c4dc198aa232a6d7d09d2c6d36b611c8ea29b3b10c479b4d978cae3aba146c66905193656b9884e30c01361e359831302da59fa6b3c11903051e0e60b815b141d1df625a84e682230424b66401584ae0854020806d0f061df439d80152242233c187866702223f026b1c6cb0a91355e5d3811913b533ae5cb845d019a335e2e7963098cb01fc7b5829498c71b1c73886b498bb198c62dc65d18b30b5c33e4c5780e241ea3e3c7c718c6319262ac6012a4a1812629c0eb041d3146bbb83ea989f152407d95ba989b0bbc3e590aa9897014c28c8fbf024d3126185831c988f159c7ff4c45822654e2621c6671b89310635e9098982715546094c3f843e3f2a61ec4f92491307e37990169827157c5614b4b8d361ca43d249798de620dc4358d0b0f96175c1d3495d86161bcc38095a4919b158491a48c98ac2342a440cfd510f221fc3d087d311023ed2459c6c106121bcc41b8fc10f5a1f2c9338881827658da439d31924690cf616e81df073e0b740ef8881116623341b781b501fa590c46480770d9e21cc8c2964f067a5b8cb2880510c2121ce36782dd03be220445988cd06de06d407e96430b8616242c388c910e601dc8c286272a560cfc18985491276572c8bd84df01e20eee1dd87029277047c89d48c9919a0dd4336893b0c8623241b78881125124ee8c282dd0982016c02c86cb2e59233616e9676919304bc49f87b1128122ceb8b839a910316742d18d9c90e7077c16e8f9d00ee0e6cb8b930d0b3a41f2438c113022e274a437d087063e21a60898117138920a627984572eae148a3f3c0eb2d9d1f969d99650846f08ec30a917b009a0a7c11b47e38e261c3c1ad47df8c52526a3ecd00706cf21e43da88192b3e0d9a3ebc16d02e607642c647c780fa318c6cb82871b591f0603e827f19451e7605b91988f37044caf7478b81ca02621ccc7010dfe0e623c3c37707062e4a17ac0df07460d8c17a446988ca11a4883476b894a4a423adc265093a4c123acc1b1009606ba3abc0732675040608094608ea7172430187498962152a3a2d7550f891cde923900882df03f40b7471d81fa07340b7471781ca1a1602580948cef5bb41058e328ccb190431f866d0c86359231ed57f167d18e62d7893a8c67198c15884bb272d18b6018827905ae344a315c62b04c2096470c462b9c26096c708461d8dee47fa30dc1ed0226501230cc371035d12ce35c84b31825170627d841b0a91150620d863889671ae45ea85630965131e1978249098d143e2e5854a898f583490f44b38d722a0c32886d910ae1e842598c03022e358a259d089021e3ed45bc444daaee1a52225c1131f81105e08a9238882700bc00f81208807045c08989f287ab18bc66143b59b7e04f46a2434783b2405219cd69b028a052c66e4333abee197a169c71306de492a086c05902190b1e39c873110ca1334b9a42b981de3e52151cdc11b0d09c6184969e84bf13c4ba8424d823209169e1850c848719ac03f94ac848319b432f423f9fd2210a11ecfa329ed08ee22b8662846f024c0748fc8837703a404941338b4e023c20184948263127c0e587f08157049486a40a186de0f4a030c6fd1d71002e07091a68013013c653400787aa19f2002c0e705364aba001c4510cb900060028c3d19d6000400180eb18920aec62682b7188e0af462e82b9188a02b400397ef0e61001e00180eb1892001c62880010576313415c8c452fb25faa003c0010576313415b8c47057a317415c8c4506663d9a000c001000a30f4001981b000e314424f90cd18b1001e0028c3d1b5e000a000c001000a30f4625814118820ed4b0880028003001461e800304760004003826104b602ac621821d1889001e00180cf000a30f462681c7000e41848398755001231141918131001e4e12004c001001200ec621821d000602dc12640098002001461e8c4d038e000c06780070fe21cc40048c4f016e018405097f318824a5479581331885001e0008c4d000a30f400180b70166018403880730016311c62980071886087cb698c4f01560024398904702623cac6224131864608f2055c003016e096c1268c448013000c03080a102624a5426340078002001461e8c4d04c2001c6228323115d001ec098001800a30f46268003000e31140dd8237189e606c0308071188e088c0398c53000602ccb698c43001200041908005187a130c0558c4901e204cc3988751270904ce1308003019e02e403497d9026508de0028c3d000608dc11dc7d91891) (q (ReplayFast.packedGroup 6 0xf542e1888121e213e4b4684530fc92c1e08b8d509387082c092836118f6270c6fc8e3302f2351a4e1c9c313a227c44f7830b0d7244349938b5f0232270a440c3d50b86240c2b6870106e243e41ea85c3120613e41b6812504162c1c0178453219222049b34b0787aa170c2d688830e0208fc27c968d2ca208cc1b683d50b860dc41058903024a1c0487c861111031ba486a43d5847e1b3c27c87012d1a0dc4911858d0c1249c402d83e907aa4dbc9bb8b07211d0f5644084f90e02163411f837124461824938836d19ba0f541b0834899bb13e4380858d06e2488c304927107d2016cb4693770c222c1e11995fc92a347e4b3046378c6e0d4a440c23f0e02488c1b881d7064b398cb27423f847e153c481837106da0c94583888106ee0dec4de97970232512c31e8569024a082cb76835719fd22061b68371120608fc1cb870121f233740f188810ad20d6c09289509b5f30240f989fa910333741b683712dda3374583836d06e2240c11f83250e0207dc1858daf110216b491181511a3e1edc7e887af063604ecb1d4daf83da26da66ec36d06e2240c11f832506162c1c2a784f90e020e9c3e587d10f421ed441a831b12220544b31858f0b5a177c66e8119141222044db4cdd981222045944b0b9b5e48d2583c36d06e2240c11f83250a9e13e43808cdd06da0dc4481823f064a0c2c2a790e1161626b4581856902322c1c0f790e50b5a4f3c2ef50e5847e1b1c1b6870106e243e437f936f0cae56ba870c36d06e2240c11f832521ca43fc2b48bb72afe438287fc70121ca488c0a8837112060db411f8325072e43e410590ff174e276c08b96ed22035a8c6b350ff86e20db41c1812506ae2542872c371120604941b6823f064a0e5c38090f90b86082c1ab90e507062542872c20b174e045c88050e186da240c1b896db16160c2c380922302a24dfcb834cdd99ba26b4a548b0299bb1af436b932510ae21546ab87b51ebe0e0c42d90e510850c9638090f9064a2d3c57686c1168a26fc08c83090a9e0494b4f931f169a1e9c2b48b411692082c0f78cdd160333fc3748d0c864b0c945804d01939a2dc4a558b8496030e5c2a78125041621a4580835b0dd2340457e8b7f16ba5bb498f8d0d19ba1e9a680c869173a340468696232f3a33743e896a699bb20d421d85e2973b07dc0f689c89603082c1cb8cff1a7a5bb40fb979c864b0e5c2a7856906b60c945798afb129721a4a254325824a0c244348cdd1a7a0c941be9327170908fe481866706e20db438086ff160208fc5ce894b22662d7c4e18119298650f48708b629297113c27c84572dce4fcc62e894b0c12358c2f48610973b13e45a1844f08ae4924b738c5d0b9e398ca45423f96020db438083711206199c87f8b9d22920e0c5ca89d122a604642d6823f1f694526481836d0e020dc41cb90ff1602199c5ce838322a2455c2278453062213e420f91490d8e150c2a485ad025a3f528abc36d0dfe1b2c709914986b254847794b9d89f245245ce50ff86e2199c48187011602454c2d6888121fe44ca440c3770622220486d515389f2488c2c68609166b151c2a583e9096e3eb2580c36d06e2199c4818b35160213e48a4d24921ff113c27c85cf08ae5b9c32e894b18ba398ca95861096032c945808b1d136243fc5784b358e021bfc59a8b2516022c744d88af1164204642e1860503c633ba59ac70122a22bdc5838b390dfe0dec8a486c70dd6195c59a93db146145462298545a3aa170c2a25149846e49741f88b29136e547c12650ff823243fa89fc49b209d44f63048546a2672fac4f88b67164a0464184837706361e7c3d0906f0f96347c1d3815103e6598c5fc50e183c6597a824c637069d3ca61b6836092a334f4714813b1b71253636397450a910b1616282c11d0d240e37f870106e21d141b68903250643ac794820b01f6578c1ad82a292070db4333913308021bfc38083710e8a0ffc20384f92d1a153c2b28519041641242d6852b0d6a0c1c48189512dda27c4b28811306b633fa481c903129a27bc5cd965129ce2c8a481c6b910ea240cb4f89d092070dec1be89032c814126380922320920dc487c913307fe101c27c913d0a9a1ad408490e0a27b1c041b885652266146487c86ff0e8a1b3c1b6835b06e2082c86a513389f20dc438091fd0a4644f42959132a27b1c0427c852322770dc49d2970ca2674e94b9e8120a24f273c0fb89e28a8b13e491186090a89447e35885488e8b13e436394e52b1e5e542b3840707fe1d147db86570a8a58f42a44d4f9a9e434a6cac22b266d17162e185c51b29445e0bc9636863b46b418e510d86f621d2884d70b02d9440eb3185c32d9a181a880d6ed19fd43fe0f98ceea1f314b43049222a1e313a49e050edae7a3ca2875d6630b8651ea872c151249d438602d8ca70442089c30890cd9aba197a864c7d70b25430e0848172a17b0e0c42150ad8cd25512466c1f71199114e22991e8a13f01c4ba545c58b2e1712841c36f22a5063e2d1818ea0ff096c95f507b88ca60127b3c59f1ecd389e3898e26a0ef1274a1145418d96150283ac1cf20d941ce2d295a0a0bb00dcb9a50598d965b8a825c0592d8d41262cc92248e2f067438b471d83161c72823c06d2e0540d6278974082eb07540ba502f81d25d82454c6f32405108621088a8972f13e45cb5025862a) (ReplayFast.packedGroup 6 0x2bf4184890887ab1bdc18583d50c3922ce4648b4f11662c32464c397113a27344de88b38dee56a244ed4a106b630d2426c84d141e306c5db8b85167e07cc506484d909a281c5d794e7166d2136abf86f3109a27645a6830b0895213637994a1116518f61d486cf0d961adc2f0836d06e208fc426889d0c7a25e44f888c892f32764459c9cb116626ea464c6f31192154cb0348c992f2274a31ec6f30e0220dc43387cb20de23244f8870b0b5a488c0a8863d1222581c2a98b4493e31bccabf95e52c0d232637988370f96528487f957f2bca2d0a426c3a90d9e0db42f08371047e1adc365889d0de6213446489c92e562daa464c3a90d9e21341b685e106e208fc35b86cb113a1bcc464972b140e28144db92ed132923261d486cf06da17841b8823f0d6e1b2c44e8c07180a2ca49768a74913b22745048b7f1812213437b972a913b337444e86f71a01227644e89db245e2e9a44ec89d296627ea44ec1f32c0e451c2a99796875317841b68371047e0ea444e8cdd04165bb44648a09139a27ec37b9588919304940898c251b5e30242ad90e4913b0ea438084f9113a163c3e285e106da0dc411f88c92152153cbc38a09139a276c4f486f7297a115c4f850a9a506043c6d7945b16fd36be2b094da941b1bdc1bb9146919316b45078c1b176e2e140f9830b0dee4ce41eac54f2b2a4a0a1d4c70109f222742c785e106da0dc411f88c9075228346d7854f07aa13e44ae8fed8abe2d6a1ead283021e2df41ea8a069b5f1bcc38084f90b1e16b42f0836d06e208fc8b6837b0de61c2c3508daf0896281a6d7c1f72671283637985ad175e27645a68837106228342a7900c941b1bcc38c8fd128da4a0a1d4c6f30e0213e42c785e106da0dc411f87191fa20ea4481d14916990ea61b68371047e17842d686f3120628344fc961916de0ea4aa04a0d86e208fc2f085ad12061bcc41b88311f450ea60f98fed0d120ea2481c6f30e323f446038b7d2d5a281a464c8c90ac2232435c86f30e0213e444e858f0b5a08fc41b924325a9232646486b906da0dc44eb8b4906165a7c1b688c90ac62e32464c70109f222742c785ad047e21ac9a3837b1192194452148c9847e232244ec371047e054448185ad113a455c5068daf22c6342c2a792832c3936be11f915706da0dc45068903113a36bc4eb8d0b0a9e154c94189d29b5f28348ab823f0de61ae4b84836d047e0dc4481889d22ae28340a885ad0b1236bc379883710f24fdc35c928323fe19b42a98b452dc235b26d7c6f316920c2cb958d0b29d62e8266ad0d321525982506d15706e2240c44e85e1047e28345bf89cd1a024a0c2a79786941b455c1b889030b9e05b40798589113a16b430481510bc20db411f86f710ce41bc5068bb11ada24441608cd50a9e5bb499c4cd5925a2ec44ed886d0eea20dc4189283174e33546ab8d6729ea339c2ee8d69037a07c489f4a0d8dee455c1b889030b5a0db411f8a0d0a9e5bb499c97871411283637b823f06e2455c98d822b10ce41bc0a8891106ea35b4134830b1206173c731889d0c1213e42a492831b5e28244e189fb0aa618dc5064daf90da1dd41b8972b1b5e0614a79807d05be0ab28abc371120622742d681510bc20db411f9157141e306c5db8b8503e61bdc99c886d0a9e1dd49418d671819455e1b88903113a16b40a885e106da08fc8ab516386f61bcc433870b20de1a84b2a51578de6458c941854f22da0c2c8ab516d96fa2d344e581f32671458e37988370e32219c43688791fa241bc3ba916316fa2d344e594fb16dd458e8a4837b22b75964b2a5149adb63ed266eca0f170a303437b8880920713e4380858d06e218242a683e9096e151c11f89030c8645249a3854f06e208fc66e978713993376321823f19b945261b684f91f4e0dc418381510bc208fc2a7914922af1bcc433906f22ae2764b3089caa2af1bcc2255149941e306c5db8b8517c207cc37b943099bb1bdc2ed490399ba240a89eca8f05de2eda68fd1e10109240e27c83710c1215342a3836d1206031c05a816b187a2a8418b801d25963e8404a92fa8c7b347c57d863d1221347e89e885b1a3e2eda89ecb85169a4d4c4e54b439a1653d457e490389f20dc448149c386f60ddc4de45e186e217843a2c6c709f2598c2e18569227917861b68371047e270c8a486ff0e021d142f08b7106e21bfc3808745047e1bcc36384f910d24f7c7e045e18dfe1c043a2914922b617845a18b4f16921bcc8ab8b40a2c319bc34945e18dfe1c043a2914922b613e42f0886d1026525cac48b6307e62d5a2f0c11929d21bcc3528b6716fe0c6c0f991d70f4e524c0c48151106a11bc2f0858ea2b727344e489c50de656228a4c6ff0e0245225cccb9907e62e328abc83710620fcc26585512426178c0bf9360a2931d1418586f722ae5cac8a451578dee454c4f589d313ea52f44ef515386161bdc08b8fc0a2a308ac8475149a5ce1bec3e9811313f6274c4fa913386f63fd287fc1f32c6d43c64349446a1cb044c20b86ab1f8133f6686826719f943867788ec90d123bd24e1c6c709f20dc492496e70b9e240e73186b49103046497343d583da33ba192c37b27b508fe1ea85cf047e0dc4192888107aa170c2d68371047e1b3c481866709f20db438086ff0f8a43844e192e10dd6195cb278cc32c1d43863808371047e)))) (q (q (ReplayFast.packedGroup 6 0x24645bc81ed022637a4684815902aa049427888cb206a3dfc81781211c9a324c07f80d1006e105c221830d1c4a0a6407a8660861b11b418646b7872e38ea236c2b505760e6c71d4443923224545b39067056a136a20bc4a3094e392472b86311f090c36221846d061a3f021c0c1112d720dc42e581710b5a027c0ae836d0e021bfc13d81e30f3a17bc2f9839b019e0394075838116f2044c2f081550d6e42246b58cbf000234e45b88037057613b420b923b08e21d5e24d90668d6f027c08886ff0e020db41b8815d0b9617cc072838102261e7409284f1119640d40908fb701fe1adc3d488610eae3d648bf8b848eaf4de457e46b786da172c1cd85c9263e0c7c57e822b0d9e0d4cbbd96c90c2117860c187710eda3f447ee950a8703172c3ce839b0bde078cb5c81710b920e045d6815b02265a8c0c143818616078c1c08125022635ac00096a518063f04126847107e208445f9438183c613c481a90890242043c7db80ff070237fc0ad85e122fe305a1c0d089021e13c4465830b0ba60ddcb528b330d9e0d4cbbd96c92f2a305c2599326859b2534ba2838083eb5cc41038604813f0574088837106da1adc4a585ad0b96027c1ba83972c22081c0fa887513960b343ab41f582ba252c2e5837106da044435b809f2c22081c1cb85ad03ea443416690890ebe1d5e7b783352c590b364a585cb06e20db404f839b018602f41cb86cf024a104c27890352be507d61b8836d0222027c1cb895103d340d4844815fabc6048204fc11106e2252c2e581710dfe1c041b6815d0d6e027c30581e9206a42240878e530242009c07d80ff02be3ed43d487a110c21f2c91a81f513b21b1c92d41f586f60b34b1b415f937e07d471d8de902be36420fac1f5059b05046e341f587460df4b9089ab22321b3c166835283d3172c0b885ad024a25e450189c7137e2714434890303d207d427685091aa233dc91d853d102a0dfc6b087a909460c6cba79041061e1d5a501c12512a20dec4f8c1471aa125e671d8d0912f20dec438409f82220dc44a585cb02e216b4380836d02ba1adc0f185ef0be603ac04f812512f22544b1b837b0f923c9476d8f5f0d121c324bcc9c7138a21a448184ed0a1204b4a5a409f83c61c0427890352112043c0908fb701fe027c4a6977b0d9e25e41ad89ab137e0df4779409f89e2027a4bcc30b19de543c4ec494b8dfe1c041b683710222057435b889d0c025cc430281e30be6073c0e888c9024a240c4a5895193aa274c43881ea92970decae98cee920726fc4348ce71aa233dc0afc37d02bd1ade50189cd0616202c4fd84f1206a42240878121063603fc3d488610d6a1adc36386d7141d23262788f871195202e08b81ea8703151c2098121097a03fc7d3423f84d2110433141e583c659e20aec11106e209ec2b4856503ca08fc1c0815d0ebf280442689f903d6272a0aec6b90dae215c3d0886f02ba252c4e2415d8d721b5c43087d310ae1ed43d0830b06f63ed44a88b0b221a42ac1b28f61080605740fa85b5057a085c62b461d8d0642aa1c0c23f03ca15a42b2811103da044c677861d29ce0dfc1c0880b16de242c5b486b90dae543c859885710aa217c355830f0ede20647af875f0312053c06a9071209e4fdc253857490170e041bf94e7022607b4677944b26e6244c5ad8b77260e202c40a8f5f0ec21ea40a7976f00c641c48278707094e48ea30ec11303da18742f083a716ee1f2c4069306847f07942b28569022208fc46481192896240a4aec0671501240e5c296b3182d23260898b71180622ce7da81ed2dc918760f681130bc22dbcb528c008bc30e9c3e587cd0f422164913423f8ad20dc42b28111047e27ea1eac64f0bb508fe2e9823f1402271c25983a9822e4c9211fc23f1296272a11fc1eb298a21320f5d3c3260d07962b2856902220dc41b681e5116615940f594a9174d07ae2b48bb683cb0db41b8827b047e1bcc1d48bab174a21345a6815b09da3f647f19239101620540f281eb1fba41bc3bb87a90af615dc4889217189212941c2846d28510ea611f86b902264c94a258b44847f27544e9946313b104461b8836d0e021bfc11f85e10752598c2e183d5022222742a7861d1167276c4ec89bf061621c4a87461d8a9e1bfc38083d50c3a1bcc38c8fd11a16240a44ec3710e021bfcb988605039a17ca30ecba719ba156cbc34111875218742a786ff0e020f54b31815106e2044444e811310d2045c4a889fa913b18742a78111047e536a31ecfb503da3632088c3710bc21bfc38083a907aa598c30485c306da08fc27c8cdd0c7a1b3c938936f06c20442426c1132eb9044609286092092044486a463d824a0e5c1ad957f1a7a182409e8db88c3b0ea41b896630c12170c8ea84f916690f562b290eb21110ea61b683710bc208fc27c870107521adc367863d109a187437988b307aa227446495a9135523264ae8d0a913b1bcc1cb933f2c4622721eac61d06da0dc411f85e107521b3c31e884d0d6e1bcc27c870107aa56a457648b38c3a0db41b8823f0bc20ea4367863d109a1adc38086f309f20f54ad48af68c3b0db41b8823f0bc20ea4367863d109a1adc30e83d516fd18761b68371116618744ed48b38e020db41b884f9047e17841d486cf0c7a2134459861d1386273230ec3a90d9e0db41b8823f0bc21adc31e884d07aa) (q (ReplayFast.packedGroup 6 0x5b7c198938c89475ac4236c3e92199110eb5886cf09e240d4844896f2e8a151c4a684130b9257f47d34417824a40d4090440da06a057a1adc65d26ca136c10b42a79da634dc3408d3a853b055c18f41599e5201242a787010dfe05642e581370c0a5b74bb6415986e207a437f870106da0dc4024854f03ea04440b882a104f60494153811319e601bc1ad860b1a8a17cc06e961101ca03ac69e80011a66070c15d803702b2350c206829d1a5e09bc828903d093a0ce429e8d40881b34cc156865b0d1235321adc371054e044c09285ef03da33fa153c9c50ab6272a150c36d0542105c37f870106e20444024854f054e4224087903506b60c6c3cf87a920de2184221846d081a2762236c31b0f5221843d387750f3e3f7484889db175a40240ad81e30c0a16b42bb869f0be1110e5a790911699105e183830906164de4576440d97562edc0ad891102be55fa1add2eb0c861bfc380836d022201242a782a1283e422481a84f104be59cc30883ff28ee00cc14e95e318aa5c4c33142cd896617c2153d089206a13c436382cd2d610a86024854f06e20db438086ff054e1804150830d8d8e5ac4154854b2dba0fac32b91ae855318140e781f485430db41508049174a158c5c442a18092153c15387010dfe1814300811106e20db41868125113a07d40e781d10a965b74154840d0542056c08a97a506b633ca206c6c72d623dbc1f591af0c5e5d6c1ab438182b6046488043238cf61972153c04902220dc41b685ad054e2e7c186c55917150a9e1538b4513a60bd60ad8113029a1782153c2a70ab2273a153c2a7055315645a042a789da056c2bb881b1fa25ab2150c9d90aae273a133c15b0fb109560ad85e0842f3e341f68548837304645b7415d935604645794157939a04645b84155937a046459640f5975a2e9c6ab81ea815b444c04fc9c313b60e0c4d6404982220dc41b687010dfe09ec0ae8049206a42240908e53082600b401380fb01fe03f404f8d7f015a055c0a08de8815b507c81a84f10c02182c70485cb0b921e749ac91ef07364acc0678c851bfe37c415d81c7006e0564703939508c6419c6ba849d1c1e380c318841e813f01248448371206a048407f80fb004e394c0ae941f09e203d404f811106da1c0437f81550f3a055c30085ad0b961724959839b015a190cbc58f8303722534bbd866d0d9e35941ad957f1de506e630085c9211240d409080fb005a507c2788f83129a5dec367835b04aa3c547848f1f1d3a5f1476840ad86da0dc413d811102ba027c02490891ca605543ce86ff0e0203d481a812101f6055c30085c90b9647bc1cd802d0826009c9ac92b301fe507c27885d3015a06e4133825f272906e633e82171ac502b606780ad2f1619f2056c0ad199e334c3488caa815b06e405682a108ce21943a1880909b210ec33a8f4a85433c9415d8ee884cf3b9c7a086891e7d06e615081b90936099a150c1c30382371a133cdd91e8e070425381b8842f18c433e41b980de00dc83081590eaa37647928ee91e8a4204133837d2055055e7c088c882ab422481a81210e021bfc30281550a76496a0aad41f0c1640bc8449035024203ec278894d2ef61b3c1ad92d88093027c0ae811106e21c0437f827b024a05542e585c902e2055c29e811319ee358403782f50c16362c684946505420aa4153902f037235a46988d171a72356c25183df056e085c02480df207e369217ac37102e233dc02b836d0e0209ec3ce85ef0be647bc1cd8d6b019e03ac65f8001093a34e401b81c30576056483382f51ad1055e088837102aa172c0b88125013e05741b687010dfe055cb08839b2466081c16e860b1b165194330415782220dc40aa85cb02e21724092809f02ba1c0437f827b02ae182c2f980cf01ca03ac65f811319ee339c69c8d6b00020c3401b8d290646096c8408751058d0c3667b8ce71a7235ac00081c3057600dc0ac8d6905ea35d483388651aee127439e8d610eaa5eec20642f588c611bc9ca8d5a82b3119c3ab415782220dc40b881251f02362c03a946505420aa4153902f01d2055c066815905b619820acc15905ea37a409d8d7e85eb01bc0bc80f71b2238ec7268e171c4a390470f83dd008a0c8c12b871e82b3342467b8d511a2e34c469c8d2904ae0bd20abc12511224ff20aac37101ea027c0ae811106da22740928155022633da0aac7010dfe18140fa81cf2dba152c0e881b70c0204940aa815b080635446b9837b07060d8c3828b051a6235dc3678353044636020aac1131aa2339c0aa80f9168e058c1be904c82ab35cc67387050ae635dc6b4865b1f1a1154a328d312ef20b0430b86352ff234a207ac09f02ba174c088837106da1c0437f80f5113a180430281f503c606dc0e781d10a965b7408988c9024a2cf467b8d5119ce35cc0aa8b7916e215cc983944b1ad220545c28f8d08aa51943d486c72d625de498f862f06a62bf20aac37702b6420441685ba81eb027c0ae811106e20db42e5817101ea05540f68113175a056c67b8125206a048407d970e82ab03d40ae87010dfe0e04305811106e2172c0b8809f06da37a4037815b02ae054c5d681131a12049427888cb206a5d147bf902f024236447268c9301fe034420b861b08da413c19083770d6d03d60ae87010dfe0e0430581112d720dc42e58171013e0db413d8b4f122a) (ReplayFast.packedGroup 6 0x1b3caf942a18e0213c429184072cb649841b8888d06da0104105811106c25e2c86a90c30a5a14c46f38e350ae638bc03d92b52c4a50544d7426786da0dc4105856d06c238ca106c4d3234107960208371022e24dc07a810f0e02044c4db89f511361b3c2788523080e596caf9415980820dc40ac8113139105661b8836d02760564106864f03c9083608989c083cb1b6442f883503ee044c2f184d3138105661b8810f0e02153c930886881eb01041b880f503ca05642a98119139105660f280f5023204441b880411392271c0ac900e83cb1c041b6837101ea04ec020810f022627244e292610a9e07dca3a89cc83731f4cb53413b822626fa07ac36d06e2010409d80f52f6e044435e86d710ae203408c837106da27547358159a88a523209fc22b0c2903d6020811106da0dc409d86f70d7a043c38081e523fe199c07a84f102b204fa07ac32117422e7c4e981b901e90796380836d0da201042a792612a4106e6ae285af04cd056635e83112d3d050e7bf865c827f274c93989d082770c441bb813f278a04ec977413f829204fc7f94049857e0864136404182220dc402482a10a765ae40208159028606e4106854f06ee079438086ff106e0dfc0f186050b5a0bd49ee437f8d7a0ddc1bf93d8841b043c84481b9041a15d608b89fa841b043c84483770622083408c87ad0f96215c8468a7a898f12ec23041b9821e4224426414380820a840ac83770622012429d811106e206e418d879f0f5641bcb83878319de050cb1d41b980820a840ac81b90091079638086ff0f9621e41d381e521a506e61bb831122360c6c3d087cb02860e9a0acc0410dfe1c04024854f02b214ec15081b90b6e1af42638575061217c43278b5c8aeb4224278941f18aa16b41be8ce9200d131e15080410dfe1c041b880490a9e14ec1b68159037216dc0888575024a131a2dbcb85287a4c7c0f1879f0c0a3d7cada45758d7a0df4bcb8b79061213b498f85f10f4e190c409944f0a15131e29d81b906da05641cb83591a7906e615080490a76010408896b906e2043c844815706fa1b040dc84c70e121ec443c887f106e1f4c34695b0898f0df426385ad27ba1a1ca1b44c78a9e1c0437f8605098e078c8a341b98372272a263c54f0e021bfc30281e306ff19fcbaf40418a760564150804902220dc42638041021e42240ae4041854205641b88111009214ec2638afb0dfe1c042a78afd0d725ae435b860503c619840208255228e19fc3844041822205641b88049054214ec2638af50dfe1c042a78afd15f61adc2ba85b70b6a18140f1804107561f2c2dd87cc80832bec57e96b90082218437d868d2121010657e8afb06e226acb5c87770f52062418f804110ae42441318a24808301041bf827b01aa1c9483345758cc24fdc30281e30aea1f2c42b83ab0d0e42422bac66d0f42206418d86ab0ae91ade150815906e20444024853b098e2bec57a8afd0b5a19849fb871f10ae1e8492986b68e3f2bf435c930f14491ade33685ad103215d64b185748cc321e443d85bb8f42216418f90952121131e2dd837b0d6e16b43308d4f13762cc40ad84c72cc1198608790890e3e04643308b2b02f2335238fc9bb0ab626ca35bc37b0dfe1c042a796b90c0a078c677810f211219844dd82550d724f6433f91468cc30464593815b12bd16ee59989bd0b7622ca2f0c1ed030516ee087908902a9083618887a10f6a0c6cb83810f02b64224106453b82b20db494d44c78f761ef440f887f28fe15da253c5cb2f65128e0a28cde85eb1a34a1b429985de266212ac3a7213a4242106c119180507a634390aa82b3056415080490a9e04441b8836d0e021bfc10681e90532128c17a85ad04aa27ec2ad8a0e84ab07b412a855b0702305a12ac2551805128e1b8835b822e044c4fd429986e20a840ac820d03d20a64426835b0b5a0dec803887f0fa642aca1b868d10d5110e0ad840286b70dc4024854f06da1c0437f82f485330564150837106da0124106854f0e021bfc14c85ad05eb18140fa813703a25b74bd2429986f63ed43cf87a11ebe1f2c38690ab0d064db210bc37b02b640243b68f5f20de456a106c0490a9e0dc4380820d206a422422180270241083608883710dfe1c041b680490a9e0a642d681590542083410b855913d2186c0f682ef07022a0a10bcc0305ea27ea106c37102221bfc380836d0092153c14c85ad02b20a84153820d042d0a9e32b96b0842f085c53982f51321085e1bd82ef27b6186c4fb420d822e053467741598092153c1b8870102b24bac221820d138a15644e0420d8e020dc4024854f02b24bac221820d16e215645ae420d86e21bfc0ac87010092153c089836d053217241068217054d0c3632b867c854f1bfc380854f05321724b58865718b90a661868600842f044432d82990de60dc40ac87010092153c9758443024a3dbc36785cb042e128c35983070a923f0402d835b054d128e0ac8f6f042e0db42e592332d621b3c1a9865725a1085e36782ac841b1bfc0ac8f6f0d9e01242a7811106e20db438086630946129c2e48217041a0ab629b9604841b1bfc380836d06e201242a781591ede129c2e485cb25d6110c09286cf0a921acc32f8c67040e02cc1b683710f3a47bc367837106da1c04106879d0fce125c1cd867d055a131c1a944a78552152a10bc6cf042e))) (q (q (ReplayFast.packedGroup 6 0x18f45e286b780ce29ca31ec50b0276044408c81f30d6e04640f98b5519de2f52285c11100820dc438081b90ebe04ec1b6850b16e629f44fe8bff2d5a1e843e581ed1d15142e380875f0a162dec4e48b6b0232082c09281ed14862d5c2ebc7d90ab23422285c15913ea045c0f5855913c505660ad81130c7904ee0dc80f5008204441b8836d0e0204ec5a48ba913ae2ebc0ad875f17425ab408c84ed0f3e1e9c7ee8775102647d490b850b088201f41f88495173104ee09d811106da1cda09dc70106da0dc407a81b90276175c0ac8b4d02b62e945d986f51722191c269886b1ada4be4445c269048121ae3338b9b10d3100432c860e82b31c041b6837101ea06e409d85d7008204443af8b4502b621a408981ef041604940ac8cec90d31c041b6837101ea06e409d85d70ebe2d140ad8ba316061b0c43489110f6e1ebc47c8a4c90d306e409d836d0e020dc43af95c5174d175e4ec875f13a504ee2aa813a8703056c1c096ad0bae56643cf413b84f60db41b8880b02764c1c40a880d0ec220c4ab186f52612205440987770f5221b408b8fb5063e060c4df482da35a4c1a3afc4f10ace563c4a6875f082658f21b4c26906d11f663268b008ebf1b1c27885670ebd1d5e0b98171289a042c01780c9083e15322ddc3e32c1d11c62b3825e841b07640b841b9808203d41b88111037211c41b6820d169a2eac0ad85bb2db62e943ab92a71036203ca9093068eaf4f245db47558f6e1eec4078775103e4c1c6b385d7254d16ee1b680f5037208345a6847102222eac0ad8041175e1b2c5db85bb0cce2e6c89d93fa8be33f7c92045bb86da2d3437b8d6d10ce09a4120958a841b010407a81b908e208342dd8b7d0be22beca618b848be304440dc80f50b762ddc238804116fa07cc2f8820d170a1d543d388351fda4a123aac4f11c460c6a2ddc20d008203d41b88111037211c41b685bb03e61d546778c168eab1d542384751ad465e322ddc5bb182117c6106804101ea04440dc84710be22df45bb8b6f03e61d443e583ab05de29123a8c80d260e15445ad45f19f6a1e7c3d387a120de1dd43e585f102b6304487f8c168be359848eb8c1a83731b2c37f8751037211c42f8804106da1bfc3ab81130f06195cbca81eb17411e0e7da87a70eea07bc80447578be211c40dc875580820dc41b6820d0b773ed40ad879f0f4e41bc3ba96612dda4022106c11308e106e623885f100820dc41b686ff0eaa1d5c089820d0cae1bd4bca812516d6082c878930703da20540dc8d0c841b1bd40f986572f2a04941058d0d041a2d4c7ec90f103722052106c20d09a616ea3afd7450a8d1d5e09d8657211e50d4bca822b07e24a2c5a247558d961bfc3a8c54f1c2517c6088836d0be21cde5278067171517c6238811103da044c2f886b780ce29046778a828be31bfc3658657211e50d4bca86eb04560fc494c8bc488e304441b884710b6f264c03389e088e31b2c07a804106e21bfc2388a070cae423ca1a97950dd608ac1f889f50a9e559a238c6ff06da0dc402080f50e0211c42f889e706e207dc2af85b7133117c61b886ff06da010407a870108e21adc39b89df0abe26442f889de8e6f1b2c380913b2b1d1ade2aa86b710622034735872587e250d235bc5551f4616bc40589cc8be307dc2dbc2ef09a635f2238c9bf13b2275c1858471135a558c4e98357202511c698589d32b1e53940afc05302bd0a869948f5c83cb1af42f840f588e20a8418580f502223ed43cf8fdd20de07942db86b70be21a7c259871f82b6480411f857a8d6f193c23845b79f6a1ea443085b683cb03d4150847100820dc435b81e528aa282235bc0f505423ed43d4886108e216de2ae950c88e30a8407a811106e211c42db86b71f6a1e843e58ff506f627a235bcfb50f421f2c3d3877521fe5e345ea4661899e1a6a2dbc11106da0dc423882a101ea273c2db8b8a88e301041b68b8d00820a8408884710cc2056c5e7466180820dc44f1447181ea0a847da879f20de59840208bda854311c42788041054204445b986f506e203d43688b570c9e50ec3338b630802497c9fd860f1f725462238c041054203d45b5961d28950a8623880f500821984b0e8371289627140f982a08cc311c407a836d293a2d12238c0f506da19842b086b71aa62bb20c1c1ef029e060c0c485e301ba00ec84084711a3d1ade367836d06e2010433089bf01ea1b4410581ef22760d8467f466182220dc402080f50cc215844e38b9d0d6e4c9c35c89cc8d6f1a8436b885f106a4a144e6466181ea07cc2b082a185420eac85987cb0c971a849eb42a1a9b61a340f994db0db2217c41a82a08c6f588c5ae45bb8d1a34d22dbc1ef0ac21bdc80487370ee21ddc42c88390db21a2c2f1415982e6042c017815886ff1a8498741598d9e430c0b8944d01920764a7181d70c6e107a07ac0f5021e0dc41b6870102b20dfc27885232cb6101c2db94770a76044c4d645b78226222a29dd5fd26f10dfe1b6815906e221c2188c2690cc50bd635d864b0da909561bd825484cf196430841e58caa26520acc10f0da2010438081590a9e498463d415983ca07dc08981590dee099c35d90b303ee1aec36b885f106a532c150c68f0bc5099e0fb8371111a03d408786d100820444380826709e2148cb2d840705ea0a84bc588972bfa26d217ac9b9113e) (ReplayFast.packedGroup 6 0x13ac097893311d6045ca688875a35a519a35dc3a91ede0ea435d88828f9b0ea42a78de10752008400b8023046a5bfc09083a91fb604bc060854f1ffe4ee49e847818d66447a35dc5ad0d750ea61d495f88ac31c4c1b78780875324fc3e689370ac249f42ad83a90182008400b835d024e52a49fa820511191f362b083a900ae008400b85d30ada0d7409383388ac304bc1d488eb0f9a24dc7bd88570f421584a7b88da8ac304bc1d488eb0f9a24dc2b086bd018a02cc27388ff125e1004897887491ff19447bd885f106a15847a48667099e5e242d68dd504b62de243ac27111191f362cf80c10e260ea41ae8b4f166e46cc3e643a9875204bc02d805709e21b3c2a492710a9e16b447f837510ea250247fc12f0d9e23fc02b83a900b613c42a4927100b20d242d6854f025e250458088730456433c30843a9825e49f42ad88ff12821ae41d44b9980b2015c5cc82592f412e6670a8e7b0bb239da5bdcf5f21791aa611c86490d512d3e00b8023169e08d25bcc14100b2015c6d585d91b4d2d3e7d880c09667168c1b791f692af346c12c8d10926b109472344e980b24f44694439d81820d54097805b00ae24dc44184e90b5a153493e88eb09f2558c49a40c1873a2ccc85280c09187166493f47c7ab0634e217dc14b028a336a060d5f9025e0304059805705f6083c9ea87c72c5a4f8c5bc82591c2d1f1e49b88c312ad0bee9e582fb2bf20e7401087c7169e04f45cc8b7b1a72431cb7f8360973357e409793ea969f016402b97231b6d1f1e17d95f928ee0bbc0a2814d073a015c6c28b4f06c10beeafc9477018602cc02b82fb11b60b9cb9087c71b0a05147124b7babf201645bd81451cde09647474b7b80b2015c6cc82591b411f1e06080b3040e236c06182fb00ae005c0118cf516f63b7c13c8c99028a1f1a5bdc39d23760d82599c023002e2cccafc80590166030c17d82351cb12de61ce8021251e41541b04b3380b257e406180b306060e74a3b805705de0d845a78e2116664ae25a7c0c10166083cb7f8206968715bc2304b3f8b864dba0f2c30903c91b5e1b8809105651aee02d805900ae36d4938439d8dae4fd40108017024e51dc36b839d127e04bc3e684e927aa255c35d47cd80ae159415146d7967e0fc41ce893f025e51dc06080b303c6083c36b8b4311d62d3c2a7941e8daf078c097927d0ab61aee35d8b4f11d51aee02c805706920dd4097805b00b20e9c9c087cd0c862164a9386d70d7624e25a7cf5910c21f4ca4683ab04560b7c59b4b4380ae016c5bc4b3f967e2d0c02b80c10166016c1078b4f16f31b3cbbd4b4f81822cfc5a180b3041e015c02c8db500b6387419c85eb24e12d0e9fa805700420a8c5a18b498a32572a5a1c05728112cfe02b8b3f054604bc475947700ae078c19c810f263e1e843e583a706fa250259fcb3f03c60e7449f812f11d61af4a3b854f0dae21843e989412c6e23fa59fc39d127e04bc47586bd0a9e1b5c42b87a129ba4fd21ced5dd07392c2e5858e749653016c02c866d0cde521c49c439da94e030c060839d28ee03140598fdb060619f4a3c837d025e2ca259ec6c50ddd2cde02c962e9667415470e4b2980b601647648ef51dde3a4c17782e505e6408a585c61f1cf92c0602d805927f251743218fa895db0804af04a2180a6551a506c6b10d6618fcab2883c940b197433182d72e29280e26984cf16a127de200860e93c3524c18d86a50d5650ca4edc6672679275e92d85131e5d274610e86109393119c4324445888a322c0bf817918e9270e3898604937f218484844b7896e39c24dec27d192926ee02082b2863b400c08c831c93731bdc333931a935b01b40398c808b0b161425c83ec9357126c23384d9214202124bcc4f70a4525beb33968492c71ad44a8c50109fe00ca4a6cf1f0d123b424a5ca2105d6295248cd1a9019618f2154c5970e1e13e436385c30552151a48ac70f296d0c8e1918c5c9207364cbd5861491f312348f348c98de61bdc5c248b38a320492452c2750cbd228608c8dcc913f01e480f489d80de450244dc1d71cc5225e077919b096a104488840ad816a0324273409f815a027c4e6486f9f9254f4924486b82d6173c91147d989f2151a3b0c1ab275205d23afc139039e38c23a8c071056e418231ec0ef09cd186e6098ada892745149b441b98d6218ea0c1c4930846123a09dc22b210d0446333886681eb09d4114404186e21c0402080f50276060c0888a07139606e44fc861b03ee043c6778a0e8c3707dc930854f13ce13c429188a1114a272c9fd965b080e27bc29d95f1137620e41bb87d31fe906e60c180f506e2140c42680f506e2060c08889cb02763ed43d087cb053242ac5074111808203d40888183027606e45be8113116630422ebd3ed150106e607a8183037229140338b5a8373060c09d80f5022206e4540850b85de186a0dcc7510275060e09d81b900820dc41b6870104f61d7c28585d70c7a07cc37a81130ea2082c0928cff06ae0c843ec95892612155440a880d0ec21ddc3d48831030621ba3eccb6d147e2d4c2af87d91a111d4608987508c7b0dc438081b90ebe142c2eb886b00ce18f2435c9892f0a264231ec9df26160c2c4e045d78276142c088804106e21c040dc875f06da18f44ff899313c227cc105812503ee045c2eb463d8e020dc40dc875f0222)) (q (ReplayFast.packedGroup 6 0x1ac46a74aed86da2bb2154c569055115fe068857e83f3027471240e181c207e26c9cd931bc1305e3898f3688a7166c22949ad80de26b227ac4f520e524ee0d0851702491446288893a8c6718cc32f45e9862a305a25fc4bf0bd12de605f8b789c67195c7dd4c1389f2304a3adc4290eb509c635e82708f830b7c3e048298b3620a2712c0a5206d388e06f97e4801706fc00541f9837e07e2710c6f7263531fe63f90469c3f13347ab4e1d883628d2010c66d0041385635a91430a265aaa701c02f0836380a709c2eb2155383e10285a32cf603f4b8b4759816a1d62704c1692cc50c1615283049bcb28641758a4c9b7328646cf8a4c991b07bc2f14ab1828a36e2551caa3156131deb948c77191a3792703c02f1c0713ecadd4dff9672154c5964df186de07ecb0a83d29b0b36141554de982324c026f0c5cb1955376621d842d1e0d371e35c87089107220c6e0c6a30a0d36de86587089b5f165c8644dad8d7a0c2408b855b264d36ae1ff8940869b0ff43074123a4b6048a083c1070699363602680510369360e27e8d8c9aa30ffc6a848cb8c8627da1a7c9510b19008e1a7802325d613c42b290351a36232c1ff8b989aeb001c32f40238ca2008a4e8c1170ab65212011c0231a3517ae94795cb0c25008e1a786d10bd60d843898d752666190c3078055004654c411a89d106da35a2011d3330c86183c02a86d10bd60d846ba86cd069e4bac2d083fd127e274401189628bd7190c30793331aea1b341a786431b060f9c1f283e328d2450c31f834113a2435419c85970bd616324e8c64f14b62974405c80b1475008e36689d1004618fc55086310a6a17b26c1d2eb00aa24fc3218b991b0609244b74d839a0236d26bac55b0ac6296a1a7c34f1a37193c6c143b7ac56288a1a7c34f0c86184411992eb076e120e278968117310ede1a786430c2208cc30796730da24bac6d28d1a869f4bac999901d069e13c46d0805517310d3e99986cd0c860d3c31f82492ac10d3e99986d123da1b3497586430c1e582cb229367090604349bb8d750a720d3c1a983ad875a0eda6d3c3ff2f160c4c6a8c4071aa136961fe8cda9b43190c3074d999b1a04826c9c4f10aca129a6c3c1191b0d0cce9688332849f093cafb93649b231bdc5b84d8d8d9e5a226c3c99d0cd627720ebc1d7229d3616a5282ae9b03101c29d4d7f8b5e2f426becd47028e38ca6bcd6450c2135d636692eb0c864ddcaf1810d1a0256da68dc6cd0812498c2b690590a82106c68d85429ae74b2c1554d698b2e1c0a04bc01b012d0896b4182248eb307ec1b7859d02ce1d6404b971699af13e466b4d6783f60f426b2c36f2751355e27986b49aa313dc5cc41578dee055a6a7c6b30682153269dc041056134be4e081f316ad347e0a08dbe86970d241a585312ef9346e31a8d63026e0d04b27907c9a231ae42d78fc49a0314e4a934cf78b8652e2632c66b18c933d6096814e92ff421c4bf90aa99e7199cba94ced8492549a675c2bb0261339e379901899bf03ec1a74cdd8726033266dc93f12dd0ea61d48bb899ab0b7cb614cd3899e2efa346c68d0cfe53fa1b3c3832d3216bc0ad8366999f13b4a848fb4997f1594a0f4cab8b3e13c484485651b811f662e187d88e5f1cbc3cf4ca7812216a40d84c9387063d7c83788430b5a5c1c0a88d7a8f0f19e433d80cc8c6f18dc57f86370f0e2d0231bc63706ee588c58d4c8b9b8e050471d43eb87d63e9a40bc8170af5321605c80c9040d016e02d81b299034054b8b4c7585be1b5a235c37108d5275e1438a148133039c04c4017802e275a4bcc01712f1227e00b889e92c7005c4b14951802e25424b7c01712dd14ee00b853a98ab005c7974c35802e3e7a60bc0171b0d304e00b8cea8777005c1dd493b802e24ea080c01702011f9600b87e4980b005c8294009802e00225ffc0172da52eb600b97b4973b005c9984b99802e58925cbc0172d6d2de600b96d0969f005cb4e4b37802e2e5a594c017194d2c0600b96509283005caef44db802e136a49fc0172bf924e600b918c926f005c9594933802e4962497c017229924a600b91ee83fb005c0fe48ff802e3e72066c017019900ce00b803289ef005c27b48eb83da0eaa46dc1ed022638e245bd1cf0b21224600b80c92e164dc2446d7910bb5220e96e869f23fd1f3613493cc8ec70dbc2d489288d771e941168799051913a61ba92a288d7024415843a9899e2f1a1cec4072706148a18ec09b26a2013430a412f802e2544b6b8032818b0bac50a40c39b3e557485640c1977204644ee40b39ffa178a02dd66f036901662cb859b1779015e37a8f70804b03ac95b4023849256ca010d4510c9e4a7c4ed4017875204bc00b8fdb1271005e00b83a900463dbc30b8024802f005c06083a90042415409380230ad2015c27493d11af21d8a012c12f01820ea41aa93b880470ea444185ad126e008c06080c50186016402b8fdb004a4eb402d812f166e57e449c8b9907720d244a0867d11d62ca46d6405b8752220c2d696ba804b1844011c3a900b6008c82a839c80470ea47ed812f1272005c01180c10752016c11a96ff01661c445a785a1012a167c70e889100020314012859708c204bc1aa87cd0456016445b88eb111a24cc497830904720c742358d2480b71aec3e6822b0752016c02b8f6f20aa1b1c44185ad0a9a) (ReplayFast.packedGroup 6 0x4e941ff900904ea00cc1ff8f450b321512619c275114a198c33c8460938b185430886d1138a13e461995311f7e0c5ca8c4c33851601044e286d10c2a184497593a507fe5d248048275006630cc38a4b099dde10a477849c58da20d6430a828b201e3efc0b9804120c60c5cb5a863304d20fc430892eb2666196436c8d030d96215c02786b5101a0acc27580250a0e2c244e2500f8c2a0a2c02090630da2184497593a507fe00cc7a2cc3309e2196438a91192f161c0c08285151ac530ce84492ad24b530c638082b28517184488f8c3105160ede22b93f30c4a13e4502428b8c223d7417e86d106b218541f8933305163d149dd90bd18661a741db4f458c2a18441458f5d05fa1b441ac83f126664eec36c8857101a42f47a2428b8c223d7417e86d106b24eec1454545ae92151438a428b9862166430a83ff266642f4145900f0a9e1512145c6d1266642f463b83590516137c7bd8c370bb50a2e30a828b080e0ffc905428b8da20d641454c318c223d74368835905fa4ccc30a83f1228a497c9dd915b186245c42ab8a1922ae28b28b8ca1522db3954532515b8db2215c42c880d211a44fc80186691431455e3348c40a29b45049a351458c2218547ae86d106b20bf499983f127761b4485e8c77268e0bf45388a23133645142669362a2935d4c541513f932639ac4c84c338da21b5442b87a1101a30cc9a38c771b0f155c53d43b7a68e0eda619cc330aae361ca47500f8da231dc9a3855d15113d164418f44986728643358a669863403c617c5572f2130866198c2f184230c489f8c36a28b1bd461995551435450686b86690cce155c5604183896a060a70fc50721ae4b5470f513f850e0e526e0cdc1106d447e3088c398da21962420c8410d260d16220834485170e5c30a9351266630e473c8cb71de62a4c14585daa23709d40d451198c4e3e3432e50a5810e02343c390a4a22f16b42be8345271144567498ef11ce617941ca5007a00e18da889c8610fa6215c3da8a37148e527c52b4e1f974e2b7c5f58e1f17990cce9688d74848f4b4419982471ae9212e425865ea223158c2ad8bcca21b1c4c6b45105947e28ec52091018aae39aa1dbca37076e3102878d66b1ce543ae32f865d04f2032c9ca50d38cd2199c553506384ea18ca4a5d0d3129502f603c8075016202f497d4049a20a418c02450d385de434a147c2e9051d431e33490c6860b013418250d78cd2199c56750d385d22af2867c6d3240e215c37b86a3101a141c51f50cd8dea1bdc55550c785d23d42861c6690cce2b5285ec6690cce285a859c6692a9d3e6e26d8f9aa153101430a4f5585ba42a2080c033020203ec2a34265807609924e2c9b3138a3d544e950a9a8de59dc2c750a58cbe01e4b1a8032a143130462e507389a64e721bbc3772f3a5ee2059c1f701653ff67fe907303ee281a84ece6b15a1423638c8883201d42062ae8ad2a0e73ff44ec4935a80e10c449a422984523a3a227c44f08ae3172838c3fd0065416633693f29b1305340a28d88a0ab07f48ee50539986457432e504fa29617dc8ee504981923382820d489092940fe20c8c5ca06f170c097502b819652025bfc4fb22fd18b63168fa886ef2dfc5d883771671408e05b80b90cf9407e3799114a02f19a456f500f8de61bd46015009aeea0aaa803d6390aae3d86bcb95c506f60df457942d78cc60b5c32e4f4d9e9a3d82558cab11de53ff60f781ed175d3fd638786ee9fe700bc2cc845f21913fb6314865e9fc71bd437b8b7688a7114c2cd964d00653f7e13c8d749fb7053471b4fd99816155460c4fc988ba476222cccd708b22cda7e2d51b0da93eee0338a689f5311543314fa3a5d6340a6e8cdd1161d3e1eb1e841f1d533e1c2a34e839d063aa27cfc5192d693e760ec854a9f2f01fcb1047498e923722682caa10c7d340ea8b959d0065338e661939b0cb933869ca8c5c8e9304f43a48d03084a34123a4c147028233842128ce289c73e5c3a484e29f0f032481c4f8183a641f27bdc4d3099a29aa7b8c5630abe2a1a7b0cbc1099e2f6263bca63268e2992222c44504b231da7aed6f70fbe197a6e8c4cf1629116622c80cc9b9337446e44b3d8e222cf277ac59f26e93ac674e81451b4531c66388ef49d4f603486f80d119693a3e30a8b290cc53a0e21c84331d4d3a0674b84291d3539be075969285af0b5c13c4e619cc2096412d8e6e9cc33a3c1308e609b533a0c2148e808f8f36a412d87c69b5334a409e8da89d533aa42188eb09eb3396c64d82831d0d3aae21584391d553ab675684291d613d5e76684251d953d2e75484251d593d2605b80c704113d1696a8a7a9e8312c431e4f3fa1ae08226e8c431084a3742794c0ef239937666ec8f289e6f405c9f794008bcb10ac2f24f2f8802137a794cf1908523c3277acef51df93c9632b93489deb10947844ee99f5e5102773c407023e230a390cbb919e62f121f0c3e10e413b7eb3091171f693b6e9a38b2d0aae2c6a149c22b05253b4e587855d164139f61c193689cf701e403a92f49cef08ac92f4979a4be1004bb8823312f139d632c96729ce31a0c9a34e5984d25ce272bc11304c20c7a729d4f7149939364b48e478dae00942354e418aca3c7271dc25b1d9138e68978b292bd5378603f8de09c4b598c2b64de1899a11ea448c0c711212de60658b789a9f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ccc28a4203a68e2b9a0f3c6110c2a101c1ff8f5d25d6079c17e964b06060dc488d8203010e4d6c019400586b218447ae86150a2a0dc432c8fbf2a620c5c9dd81a92c960094002830323ba38549c586250cb914563088f5d08f70bf40f343e190ba1ca442b87fb10810e5608c937328921b4a145c6a30bb505563348667152d026608c950912b501f65f18b5f28e627aa01dc099007601f4368951f26661b6442b880d0c2a0fc41ca86670bb6220c37b8af28077185403e809907e200ec999828b06da4434b5c81550cce2c745878557072b2c744d8824d15e10a2e0ab91411db5055e36c8857101a0a2c1ca40998da2184432c861500fa3efca988099062e2e0c35e93330daa185442f883510ae20343da87a107e20f8435e86d510ae1e8498f9099268e055a1f0c667263e0f84aa8850687c32f945f58b5f13d62ee442d84d302f2178a150c4a907c10266999861500fa0fc401d809906da443431982692d721af436a8857054242643da87a10cce09c44ad855713b90a86b5c86bd0daa215c84c880d0f6a1e84333827112b639ac4f6427197d65ce45af4099a6661af4368861100fa1854a988f5d04e2450404c81e721324d1c6c3979084e34ccc35e86d510ae203403e861507e20a2c35e86d5072a215a0f3c35d2775026616f8f510cda592432f407f8cce198203ec07f138a00ec999807d01323b4c1b6866704e21574267979103cd09c633393471671079e42892510ffe09c204cc07d00fe00ec4e293330d7a1b5442b87b501320db430a8407201209a423d855d115d026603f80990cce4ccc35e86d510ae1fec01d836d03ce1334bc8931280fb01fc01d836d0c2a101c80496f7138a137c04c93330db2215c42f87a1106a01f428a8b21161e26c42698af105422234843451580fa01fc01d836d0c2a101c80496f7138a026428a85449213134c6ea826104b6397a28ad3330db2215c3da836d0c2a101c80482690a2a22be5a897391785145699986d910ae1e84a58885d0fda18541f884df09a610fc205826104b23a6c75685151d1922362f1817f04c2096465097731d19151603e93330db2215c3da807f00760db430a84072012271423dc26916c65ce45fc407da6661b6442b87fb00fe00ec1b689c50a8a11ec333888d0db2217439488570ff6132c03e82df0d3511ee58a84cd08f5151633385452f2253d22a2d3330db2215c33387a101321af4a5884cd04c25b0a23dc6671baa09c616f807c83cf335403ec2b300fa11ea04cc07f013209ec4e2803b07424ccc2a2855d1ef61b64138885d10be28ac45789870e5220d433395f129c21a4c34d81e703e212b4a774545af2229643338de084e34ccc35e86d510ba1ca404c827105be1514484920914b1242699986bd0daa217439486608a8b1af41848667121109c699986bd0daa0c244e2807f013200ec1b682b3055601f413482710a8a2426484898e8a8b4ccc35e86d510ae1fec4468f7b08f718541f8847a84e3217c41a88570f6a1e84184931f0cce29644c784d30bc628f40bc836a813327149998a3114d61af436a88571486199c979407f938a09c42a282df266601fc2ae979101322c3c6e895d681331574bc8822f188101fe4e284df195a09c42a280992666269454e8b21136e2c5411684cd00fe325a4d2c54f0d7a1b5442b87a129ee3bbc6164271938a4ccc7788271153a2a5c26f8667186e3dc2138d333138a09c47788cad09be26947d84271a6661af436988570f424c7c08785450da209c487986150c22592c9418659272a198c32e862509e25c52778ccad0cd23bc2794c6bd200253da28ac5151dc1151665689c526663ca47a28fb10a8a30b2736d06929ed30b6616855d2f22310454a4c2d953a1af4a0e8c41021e1bd49418ae08a8b271426f933305d208b46168e6d0a8a15746208dd08a8b30b42a28c411629151661684cd0a893ec626f8ef11ee33dc444684d31876176a7b8ca9d158e2b4ca7a84cd18753d164e2822f195a18447ae8e611e53271426f8cad2666153c1388ef1134b269461bc54f111a134c2a786d10bb60d7461b49a58a9e2714bc389a49de308b490642718a9e09c2777c6670cd22b4a6f0c5db188228c42ae8a28995b4ccc4e290bd0da20d746568f712f2231045144cada17a137c2ed888d1ef630da63bc6cb2e1927ee2fd8e36938b167c01d87131f6227142a7859f00761c4c4fd8f292362182a4fdc6d106ba271499986111eba1b449dd90bd0ac631da4e2c59f00761c4c77a89c51cde3ca498849c5a66600ec77a86d10c2209c47ae835d27764d1c2ed899f8dee291a3bfc66715e105569a38155287515166208b20872b20343fd883725aa1a8cbc8850715be27ec6f08bea8517435c33386692006267a138c6670cd2267c1388a96845f199c33490811581027e9f889fa80771b4430a8611051609ec2a2846308020d647ae89c5013e0e5c8038e731d2643c410a803b045e1dfc39e8865195a40bc778843907292716020925d0e2a48c204fc6d1051615141ac86150c2201047ae93b308020fc497593330c66418c1cb8269223e340c18386d910ae027c3da880d21e20d94882409f8c2a215c406854508020fc47b09003013d22de22b93f30b36317426080c9116d151630a86d1138a15141ac83972d6a401c0a58d3c8a8b0a2c02089c50a9e185430892eb0da2) (q (ReplayFast.packedGroup 6 0x1964366815500763b84159808d03cd00ee366836d0c2a3efc30886fd0b3a18cc88c803b07660f1414d86610ec23e7480a403b86da1854159808d034600ea0aac0050c221b4404f86590d9a0db430a80210ada055477082b3009e079e20491b502af0f9c2dd4155813e185401080050c221b4432c86cd1f7e572c2b683f126661bf42d586d902aa0f1417c91e702ae4ddc19892eb0a8e358c2be85cf1869055e42b880d0b5613ac2c185071b1627d41f089ea82ab0db40aa409f8c2a3efc00295cb2a62447c366809f02ae0dbc38183c9036a4b3402780b708123a3c1f3971482af18541f8933302ad027e002911f0c22185401086d1013e1674004409f8d9a18542b685ab2c9e13e41988a052f1e151a010c615000a05cc04f854f16661c4c30a92eb0c22001499981e700420db40f0910d05f218cc61c9119222209c42fb90910bca21642ad872084e31b3438983d106520e4c499864121f61d4a0f3c0050da2027c2a7861525d6184499986590d9a09c41b6937503ce44341e282f922320ca432e86412f1e0cdca124329912e570c3c34271a29a444204fc615013e00140b9c40725d60ffc29d409f800a0084368809f0c2a1c4c59981e105f20db48868633085e4bac9ba86112d6a19647df86cd223205cc138839307721e1c32090fb015509c638983d103fe17d42f387871a8e4b4cb19857483c30db41598ffb07ad027e0028b3300420db430a910d0c6609a41f8861126661b4432c86cd03ce10bc1d983c505f2027c36c88570f6a2034882913f061622b4221836a813f18547df81730c221b4432c91192d720fc4975800526661b642ed88570f6a203404f832f26ee13ac283807d8cce01f204fc6cd024a19042228787013e19942d681e083cf0db4599871302ab0acc7fd804f00770f4c19691b480432ccc38986150c221b440108701001218547df96632212440a010d10d0da2184430a80098cb254c487586790cf64e54a0d40058076001499980090c2a00840aa91bd07e24bac36887150652079c42b847b0dee20dc3338b21161e134c2ae8d110c362c7a0f3caf715de079c7ad415582aa09c437b9097065111ee59c83e116490ca684886d91672157458d427195ee2bf4a7c8aee83cf2bc41f08af6804300ec00280090da2079c6e79333146e51545124005a666002430a83f1000a0ca4b5c827121221ae442b880d00422c7458f8b210aa639aa194c00500761b442ce847b06521c547bb43298012001430a83f126660ca223dc03b0012001430a83f125d64ccc30d832982aa4d1c138cdff16722c941f086d8800b1854004803b26661b44599832904e20dc4319800504d211ea194c03b166609c40d4826900124ccc194847b944e2894a2c8a36865311ec138d33300760024368851502aa4d1c51b40218cce4262004d3330d7a1b5430a83f10012008442b87b504e208bc54483e114e109c652183e114790026194803b06e209c42d180210d7a4ccc36893750daa00242a245fda74a36aa2a2c8551ebe0e5c30a861104f60d647ae91132bf636dc336865d1f1a3dfc88a4009a6660ca401d85a326ea06a4139911b0c2a4bac01086bd0daa21547af83710b46444cafd8db7286e19b42d6865d2bb604bc22e800900a64152194d3330652008435e86d510b242f49a39148865300ec138854f031e4ccc01086bd00762ccc36886d510ae18543d0931f021e09c42a792830c223d7485e82fd06b221843e985a3209e54cc19481e3031a36e42ab8c2118810ca62a785c30c0509c6138803b06e24ccc35e86d30b4600845998f7706120e5c3688359222657ec77983290bfa05047144271a6661af436988570f424c7c087908926661af430a83f1004242f4867422fa63a080e44597388043080c35e803b26661b4430886151eba0fc432c81e7261e215c42c87a129ee151488c8271004208bc420855d07c22b02420d75315c1008601083e115a22b5c560861989a63442010c6cb158e2b4c01086408a8b1b4401d82030c22185432c840707fe4bac2d384f30a8a153c28f8941023a522c11386cb0cbe16fcadd45458da200ec10181e725d615148de861b0e29151635e930f10ae1e84a7b885504061854368803b03ce137c30883f11eba4ccc2a283e115ae2b044848c9321a515165738c93155909c630886d10c2a196420383ff25d6169c1b891bd18661c54019854527265e2a0f3cb3303cd080e30c820300760dc436886150c6609a400288410d7a4c3c42b87b52d725874b9c93130cce09c42a98bf890834ccc35e86d310ae20343da86190da200ec101800506e21854319826907e22104b9c86bd2d724c4c3338bf31cd609c2420c857101a21041f08b611cd62d7a420cb731cd62daa330c37103560a6c1e940058b46001230dccd70c35186601d82030c223d7499986bd06e24f1c36a847b10ae1e842ce86d10e2a151433094dd0c311986bc181670c37420c2ce83711f92304c5cb8273055515161e583c9277511ee01d859d0da200169ba800484071b443088f5d08f61b4401d85150c2a0fc435e93330406151473690cd0c36154c777931284070dbc1f886bd0b3a1b5442b87a10f6a2034a7b820307e22b3c5698aa715ae4ffc087885b02a254ca101c6bd0daa215c3d094f707c23bbc10145458d7a1b4c7948857101a15141f0909d159d1516b048ada8a2b) (ReplayFast.packedGroup 6 0x1b247fa4d179962109465744ab895a12ac7854cdf8826048449f8cde99ef12d433e4cdb8dfa4b6a66bce9709523a7a66ac0230f6132b61ad866f0f3532862f78208993348cc85782ae992f07cc2f14c8189f628d42a68c398972174210cc219057e315a61bc3711d0930d61fe840519b527164e283d0986759cc01982330c2130b62038614844708c41114c21846218525f9d3a509ed2e76209939e96e716bc7f8930696c7166ca3e4b25964a4a1259fc1cd18a52ce633786bf0b5a3f1a592cfef260d2c763679024820f041c35a4afd88ae582a57bc315282d2bc62b2825e866f191c19b489789f2225a56bc59b08ae43222f3c119247a179a3bec77d0a752ab62698aac959f19a4324866f159d2b4e3348acfa5be554a55ac5af27c12ab632388ac952f13cc2cc8d570a8a0e7449f4a278c1e184402a896e944b3b0c7f64a2187fa101449f49f59fa606224f6cc0b0232282a4edcadd0232269a4e2d0fd079d26de407930893630e44818499f8de6267a4d5d04109bd0896364822506910e4e1c98137069124460ad8910934b137c6b54183817211440c1865c92b704dc0e9968324e113d620984f49267169c08f8a212e7511561b783931acd0fbe20d845507f60fba484c55927e1240e22a8ec0908b211485648af8de63642456c6f31fad225e22b8a04911b492422b8720910709d4097422382aa0c4c11180f49097344c01948418b4a3ea41fd84550fb30a7c24a478d8d6625ba3bec3fb08aa5eb23b0c7a10f6a19823acc27508d51d563c380028e974054b4b4721a142197224bc45500650c0e04883710b52391c23586d712d206c41398275235203f4181932f2716125a097c59d2bb604ba369c4510cba114425a97ac8cef115470e4665a0461df2330cfb51d7224422f4c17925c9179e0ad92e48bcb056c82b45bba0b2517a2c1cb6912b6271a2c0c6f30dea2a0a217c565085d15d642b88610f421ed43e98ede885f170c217455b8ade3e3222cc6f30e3100ee8ea8cc3007500ae01584588a8b13cc7f94515805e360a288c6672a21129e08e8510858f00dc163412f80fa04ba23dc0cb064511b608c8754888705dc201442f8b3243b494143e786120c2c51243b38d7a2cb21d4c6a1108e1e84a8243378cde276a145c55d29c101f603b807b0b2100261b793c6800b0014004911f051601f49d2861507fe02f449f978a82874e941ff83371866354203ed11f05161854a988fbf001202f4308800526661b4403e854f075244641b095cb222231ec2178143272a1974336862927121ec42d683752bd10ea62a780bd0c22185436686d109f2572c63d91d52cc633dc3ec84a708da182413983e680fb0024368911f051618547df80bd0c2200141b095cb0766446403e842f0da2137c2b68f151e1210a4a9b83a8885f0dc488c8fbf0b46016c0469211010e4b1432e90210f0d01f6145804126660a2c1d986d910ae20343da885900f90f9e2ce8371214a06d485182b28767447c14586151f7e572ca988009017a1b4402083b30b3a06a49e38cd71f9209cc38a90a520a90ece14586151f7e572c368800906c2184400283b32c960c0c05a80eb02da38946be43b389f2010499986d10566484432e8daf219212fc2b69629222e19da1d7c371278d0a2e002911f05164bac6d38614866f4bfc2798b98863b12eca2e428ba6660a2cade8e5522210a2e004861507e24ccc18e86d910ae217440687290516387a18ec3f121ae42f436c88570f421ed440685070d5654148698337063a0d4e3338ad6869f2ca41a7433981ae26aa19bc6690cce2ad2196d2eb00421852194c80d1b810c76ae8837b04d2212a0a1cc850b92180c25a814284e304644e7407d8c2a0fc4319908d27e209a403e403b8d9e165c01d90f919ed079e124835283c3496c481415586263e4a078cd0300661acc20d854c81c7422481a84f10aca104c6cc409f840a168c7078c808077165c59f4009800a4bac30a800900430ffc6c040098da2008463d8008806b24fc831896e8013008430a92eb0c22001436895311f7e00ec004827b06da196426f809f02ee420c071964b0c3618cc14d80f1079607ec8d983b903222e743c3856d09323a4432e8b29006a32dc78a8f1f1de637e478d80d701020b2444e873881e33efcae5876121a9038e841836d0c2a4bac15992110cba1e1c0fd96d8813f001430886d100121964366861500760084975809f05f25ad4368856d2c9635f47d7874b0671027e30a80210da200141b682b303c2479c02792110dfa02d420491b50cba0f9c1f185e920fa58a2004c6151f7e54c430886d1013e038cb258e6f05fe00240738d652c924e2c33140e38c221b4430a80090da200842b6809f06de184401d86d10cb21d642ce81770c2a3efca9892eb0742572ca9980e3040206343c3865f1d8643ba071c36f0c2a06d41e6804f1f963a3a04fc03b0c2a54c40108611000a1b44b5a831d223e137c04f800901c639bc1d796490cbe18a41a490f91af9038e2b68611074203c47a482790cbe326431497af2c7e34e46b58d171a62038c3c640f1a5d65b641e680f11f961e1c32f409f8c2a5ad401d95310042001436886fd0e0216ac04f8e6f2c920f4433185812302435204fc6110c2a54c43c28fcb0cc6197cbc785810b7e58a201dc6151f7e008430880050da215b4ae5809f06da))) (q (ReplayFast.packedGroup 6 0x8ec13a9275080a2542330c6c9286a2884a9f4511822e044c4ef433b822626420fec93f06a103f61b881fd12d2329c07e866083fb1444330925b067607f42d483710e061b1c38a46618cc24ecc9758e5f0eb200ca330c3fd120514460fe866106e216a40fe87030676144438a41fda5d616a41b88703067602442fb81a926ba09cc0fe451186e216a404881b325d61444085810922fd198604885a9006200bc00f83fd1c72402c4d545118676397c723433b8b5202441b8870325d614444fb8611067659b48d9820103f64d5413980cd08a24d7467b865c8a234ecc97583710a2225a465380fd0cc211ac30a827520e11986975860d1206397a288c5a9236608040fd86d726aa18341398ec1180a44ba19dd2eb012216a41b889f70c2259b48d9820103f64d5419d87552096372a11fd6ad0f3e3f7483791f5047e4802144d64b1b0904ee09d8b80850b1bdc3338111228e1bec83781e30cc104ee60e851117660dec14282df0512421c48d88630f521e847e8826902a21f2c09d8c190f9a2fec43793550fc90a261428511176621bc14487e585d62ba2144c51117660dec144917d050a41bc11582df0dee1b5c0888bfa851308ac14282df04d209f4574886f06e20aaa142c51117660dec1d287d30a222ecc1bd86f7074a25fc3e5822b0f6a45f413486fb050a2ba443e846b10dd04ee2888bb30dee42ac87f8a0b0df604ec48d828915d20dc43f2887d8cce2fea09dc511176642ac16f826905022ba41b882ab027614445d9837b0dee1e7c3d487a120de1f2c8be90ab04d21bec14081a915d11f3633397530f9921be2888bb306f6236c50547e5ac6e42ac0f182df194e1b5c0a88d948cc31ea433047cdacc630523bec5a512f114462888b808a4707bc76945118dee144459d8c1d0d820e0c29190190df619b43de8e590cbd148e60e877d1416148c1b685111676199c5fd88b7182a0d9c8958c188efb307437b851116761b041c1877d18162ccc60c8bdd09a6157c43e8c1519261f94433477d8a461df460a851116760e0c36086f712fa1f345fd86670e1640642d6866d2bb6186cb1a8e5e8f9b115caf593f308f633da3bec51116760e0c3be8c192d3221e43da88192e7208fca15477dab7e148a35dc113264207bc4fa452395d2148c5fd866b0a222cec60e86f30e323f44a7b8a8a8a472ba433485111676307437987191fa2564ca9c94fd181514462888c0b0f9a2e0437b830b1f6a1e9c40988350a461c4c60c8fd9261253449f88fc1182a13ac1f8866710de2fea291c7cd17023ed43d388130a22302c35d836f0a46306498493c71829148e59986ba8a232e0437b87cd1f6a3f4438c86bb0a222ccc60c45118a22157c5ee45118d761f345c08523023e3ed43d388350d7630744be87e5182a16bc28885dd17f6130c3be47e58cce113c5fd45238d76169c4be84f10042148a3e6cc1d021e045c60586bb0b4e49842a784f10a461f3460c87e5182a16bc288840117f514465c086f70a211f9608781171816230c4be80208f9b043c08b908918151aee35d8bfb0cce2e041858a0b0dee112a35dca0b170225f435d95e30fca185411b822b1cbe30547d4815b0f991f964be83f108020ff460589ed0fca333c60a46bb94162a2c5c08ae92c361e7c7ee822d0c5a25f435d82690cc608ec2208c1502b631242bd8c0b09d60e762d2839d0a751aee5458b810d76586a738c22d0519321637994d48f3b335484888610fa639c41d2433ba5d61e1a186c70f25c20c34387860306765ac2186c30d0c065ac43708f86861b1c3c30085a30c063ffc3648c850f3a0c343754f878a86152c27e81ac8677357497086c7005e13ec2a381cf067604e27b8ca6f045a2b52781c5892dbd3ab600e91a29d573aac756433d91fe01d419e4415a30e1054781861f1d293d6e86880049ea3168cb3646f18d8a1bc27a2c6692aa53ca637d94cd21313c7e11594fd28213c6e7f38fb49de3497c4fb822b0c86171a6c7c5a323aa170c0c78d8f0c01270e2b489c29ddf1b148534ee1841633fa76dc6c1064e4ec44214ed38aaa2c9273fc4f10ace1b1ca8095ab07fe3e1c627478382261e0a1d4c669218e0ea4aa94da98ca25da2357cda9087239fa0f3c6b30d5e079a75cce8b018a0eaa1b9c19f06e53a463e987a90f7a3b7a747d08716b93a363d088190632421c3558b5716aa4d5c5ae4e859f1659a2736cbe117220dec5ad4e5f846608c40194e3d86ae1b241b04c298de60d6c6144e25960204e210ac2db2e3e59f4314832f1419005610a801504ae5d92050c7110141387e82d81aa93e305344f84e0f8a6a3e9a6c1c4351b0537fe5698df991163db26f0c2ef12fd3756331847b255137462d7815b0e0e21e43da88192b3e0daa624c11902b63124a0191f49b833d7ca784db9845638824e1c5c30b2e270a223c49b2b5a111a6aac46f1f22355206ac0d50ea136de92f80049b5f58dc51d4dab870628ea6d3d72b14b5366692d928e9b23155452d449b8936119443b4d8f88fe1c0a6c5d39920464f9433e4d8982964fa40a28cd898cf319cb164c8b9b12322a6c3d0cb2c3d360e2168e3c9b03032c87344a3ac4e052c2514b3f836a2cfc0d94d7d98a6031c8514d67a71a1182290d39928810fb61f68c5c89ef13dc2904d659492030c50a4d519a0e04f46c74d47a24e07bc0f68b8c9a63) (q (ReplayFast.packedGroup 6 0x2be00686b10d6602dc13d827f04dd00f60578e9505c63a6c1638e97007a14b474e83f704da326a01ec0af1d2a0b8c74d82c71d2e41dc3f0873b007a0f6c3ad80b9016a02dcbd08929193611bc46740af85c63a6c057849d1d2e0b1e294853d1d6109beb8a8e86815f02bc74e852d1b46003409e8d1d01fe2d22057c0af001a153c0a68eb10296386c19f91371a3902be05c80b701623a4c1368c9b015e386c49b8e89057609bc74e82c7038637ac0a591d31a390b1e01b8e8900da246c067897d21bd09be74980b1017202dc0578e1b126e3a2415d826d193600dc036800d1236033c294852d1d2e368c0e3874f21be04f43f493bb1a3a36cc11080ff17fe3a62136c0e51c3602be297826c801b02bc74e800d193603940a68e1a801b02bc74e800d05c63a6c1378e951d620fdc59d426f84de02c405c800d016e126c70d8937015e3a741718e9b1d62052c68e80fb0a7e14f429b914318aa099474b426f816202e400680b70936386c49b8e8905c63a6c5fd8463001a0b8c74d84671d3211bc74a83e51e0637acb8985852f1e02c405c80b70936386c49b8e891236196c74382b704fe14ac137879120f21cd41638969182914ae1b18e9307623d5224dc0af04db053474e416f82de37aa057c5bd19360b8c74d849b1d2e003405c80b7016214bc70d89371d1214ac1368265015e386c1718e9b12360f6c338905d119e1d4439e48cf816202e405b89371d120ba44324751a0be41da338c03721ed09967448e5b04ca42c4467452b88c600342de8c9b05c63a6c2338e990b0a14ac35a45bd801a03944f6452f8a5a5e7a24dc529001b0b8c74d80b91d3e00342ec85d51c363a740758e8900263a5c13683eb8a5e14941f5426d85c63a6c06ac6911d41004e1718e9b1d3e133c0098e99016a02dc05c82e31d36176470d8929193603ac74480d504fe2a2a06ac0b5016e02e41718e9b0bb2386c4948c9b01d63a2448d88650e7a417c39a8c1504ca41dc057c60d1d29004e1718e9b0bb2386c0758e89016a02dc05c89291936127c48d83df00265e044e4401385c63a6c233891b08921fd439a82e920b9003674f80af1d2e003464d84651c3603ac00583391d31002e0758e8900160b8c74d849f1236033c00984d9100a1cec5748864802703ac744806d05c63a6c24f891b019e02e405a80b108c611bc32d8e951d0e0f949ca82b700261e4482887930e6a40f49c78265038a368c02a8deb02063892009c27f056e09b490d82130026396c5ff904301aa07140e48deb0206368a232c1bf05c63a6c24f891b019e02e42328807104e1364231846708de3a6474a9123272911960f182e31d36417c0a697a1028e3a7468e80fb20ee10565a48e9480170b8c74d849f1236033c0058e9907be119c672400b9d462f7474480eb00162f7474480eb1c3606fc1718e9b093e246c06780b90ce219d46aa8e95082a201c41384d90b7a118c2b79394882b246c82f97c88017386c0df806d05c63a6c24f891b019e002c830880320be053426c81471d3a118c68e841500a61464907400d815e3a5c74f800d1d320f7c1718e9b1d3e246c23287511d29119601e849b08ca438c40347519d320f7c0728e1b037e039c74482e31d36127c48d80cf17663a1c821875097673a6407382e31d362ecc132829f0c1a582a132d3bb04ca396a5d9c3df05c63a6c24f891b26092a2e3448a8a9703196c751400d81ca386c0df80e71d120b8c74d849f019e1a443448ea11d46196c74382b70ea2003482f8bb2801b039c74480cf001a0f6c81e8e9520a22e025d9c91b05c63a6c24f840e95172a2c75140af815e3a240758e1b029a2eca60ad07f20b92ecebd0889d8a623a72057c2e31d361a243488ea31d42189c811406985c63a6c74f849f1236033c03680691b460724057406985c63a6c74f849f1236033c05c80b701622ecc70d98071d1200dc19c8e9907d201a444e8deb182a43742378e950d121a4475185bf1d41305605893bb0206416c36785310a723a7462a873182963472034c03712360b8c74d80cf0e62200c03484d90d1241fc2378ea30b7e3a5219cc0371d120b8c74d849f123602dc233833921ba09ec13f93bb25523a1a5d9ce9f037e01b41718e9b093e246c06780af8fe202bc401856f09b2118c2338bb292370b8c74d891b08723a72605c5bf1d122fee3448ea292370b8c74d891b08763a825d9cf8d1d31246e5d982e301722fec313891a97f72ecc2988bfb1d1203acbd04bfb9d462f7617186891d352ece1718e809703196c743860d2436396a59dc53d1d2d2ba613f8a8b8cb63a1a299c65b1d310b8e0748c9b006e01b40768e1b01de3a2405a814d2f42051c4818e9d1a3a03ec298852d0a4e14cc74b8cd71d3e06fc54582e30e62388c8e38e92951703b470d814d1d3a5e840a38d1d141714c407d89f596924d32171c0ef019e02c403493bb18aa0f64171904493db14b4bd04415af4214c420a8e9692fb41fc4b4c60d2775246e74d8e8108623e0c74a49039c365e840a390391a39066622b93f30e4231742c884b503321c0a441c7cb1cc921f6361837d0cde541a437c3c9035d218e22b8dd486d306cc134946a84ab0dc4848825506f6215c43081e30f6a1f4c65383a505be05441b493548fcb54c461047cd86e20acc155808d11051d6604682b28eab08ac63a46d7846e) (ReplayFast.packedGroup 6 0xac0bb8c9b00223a5401b8e8901ae01543068c150e661cec2bf8075010101a601581771936004474a80371d12035c0068e1b027a3474029819f00d23a8476c843b2f9a1ccc39d91210afe020472d80759d0e09ec85b40699816130c74080479d12326c3068e5b27760acc4eb402b80223a547448c9b09861a243488ea31d4216fc74b8e810056011c6d1813d1a3a3e7c231860d04c9011e0068e1b0016073c10480431a3a1594288404381f62d22015ce9d1d62052cba18d1c802310c464d846f07e2130c0068e1b0022010c8cb802a8087003470d800f08de465c021827b23a21d0c40488770ba635f41e583c3008e43f40e78da31d6204f468e893b0e05011e17b800d1c360f0c1e5827b23a21ce4749800f03f62e5c03482c91d461c0c4bd8b4f0976064468e8e9f1d32011c6f540699d26035c036800d1c36002c3f88131038e070c74f8da31bd612e40818b372cdd010e0068e1b232e3a4c00780d700da002c021817722d61ce43ea82ff21b20ad43f88131038e070c74f907b1b4637acbdf8e988087003470d91971d26003c23780d700da002c021880510061fcc17f82b50fe204c40e381c31d3e41ec6d18deb077a3a62021c8770ba63cfa015ce9300ee01e403d8deb1d0e12441b189068023326c744802b0fb63a2464d8011005711bc39e87f510ca1a2413f8ea31d0e196cc028e9880233a24237804320be1cd460a90771d2e1a247518d5d07b20fe2007c4a1093e3a8c5a78e9e801b078c0a68e9d001a470cbd0400d83c6053474e89ed1d3e06fc0a38d1d2f4203ec06c800b0d661ac40068c9b00da00dc008833f06263a4c5a48e95141614c474b8cd700d2003c6f5807702ea18240ea95ff02ee00ac602801318aa3a6c7ac8420801f3a7c0df80d902f6003a034c2b520c200f682f9186802701b413c865b04f63a8c04082c90e4500460068c9b03c6053474e89ed1d3e06fc0a38d1d2f4203ec06c890322aa416c29880c71bd63a5c66b817b13ea003e20a8e93006e01b400591870fc2417c39d906101020aec13d82ff1d11003635881e3029a3a744f68e9f037e051c68e97a101f60364005804b001a076c0ea8deb0a62003c04a8fb924be048a007ccd71d2e01bc74980c9018e012c03a86b3001605dc007822700660f64008840f20be418415d82c91d123a8c95d829b233a1d8c169865b0ada3f9433e40119d024d34244970a801f3a5c0378e87058a42d4bf1874d0022003c82f879304d6103c13d8e8122964d32006c04b00ea27b4bd080fb12060cfc18981fd0a623a4c9c38121024e0f6474b8cd71bd61464253806f269a103c82f97e320c23a1c1648b80801702c405a800d0d62002c70d8013193600f40bb8147120634740258cde807b00340098c9b01ce3a241718e9b007a3a7c24f800b1c3606fc034877b213e3a1c113826d020a02dc0a38d1d009609e4043812080d3004c64d826d01ce3a2401e8e9f0016386c1718e9b001a02d407083a31d260cfc4814013807a3a7c0058e1b05c63a6c2ec849f1236033c00984d9100a1cec0348037010501a60428d1d0016386c03480b502ee05ec0b7401385c63a6c23780131d2902161718e9b007a3a7c0058e1b0bb2127c48d80cf007e05fc2328e950026566c041401380d20b8c74d80b908c6119c9ca8e988017003405c80b5016e24a40758c9b1d12002c13d827f1d0e089c13c400b80161cf405a80b7017224a464d803700d20b8c74d80cf23a227240428e951d32118c9ca400b8152347405a80b7017224a464d803d1d3e246c82f813d0296368c74e85311d2e004c6d9800a815302d405b80b91252326c01b80eb00d200f474f800d0d621acc48d82e31d3602c407f871d1bd6071405480af044231541ec81291db208d4306827b1d2a11bc8e887dd07f104a600680af044202d405b80b91252326c036803701d63a241718e9b007a3a7c24f891b20ba3a9c39982bd056e1cec7518e8704f2196c13d89c91d3102be05a80b7017224a464d806d006e03ac74482e31d3600f474f849f12364eec72d905d1d4e0a1c39982bd056e1cec7518e87139214ca054c0eb1d1202d405b80b91252326c48d82e31d36014402993bb1cb63a5482e828721624742034c03d001a1acc1718e9b0ade01a40548deb0b1e1c042cd80af193605ec0be8e1b1a3a03ac744812900a2014c9dd8e5b05663a54143846f142d04a6006856f00d202a46f580af193605f468e80ff007a35ec8b440af807a00342b780a91af637ac034817701ca386c0bc8d1d01fe04a2054c06902ee003405a8e6280d30b8c74d803d1d3e127c48d80cf04de326c03682c71c3603ac744803700d217540098e9d1d2e02a42988da305c25c6c6f580af039202047498ceb0e710b8601b806d0ece1da439a873f223a417417080808393003444d818b027a3472054c03d00263a5c74f82e31d36175474e81c90a62368a034c2c71c3603ac1378c9b007a3a7c24d80a900d20ce474b800b80163a6224dc0cf05c63a6c48d803d1d3e127c1378c9b058e386c0758e890b7200dc41388250e6a1cec82e82e901011196237959b22d50b1e01e8e9f05c63a6c2ec81e304de326cbd0814d1d3a14c42328e9684df0b8c74d803d1d3e127c00680b501ce03947448e1b0bb206fc136826f1d260e8c0708779104616e2137c105067e04e2136c0e52f41)))) (q (q (ReplayFast.packedGroup 6 0x22a47e184ad037e393a101c38304061c2215bc15b2ae649ea143c6c30cde0a1a159c6570d8a197c761863a850f0df4422426f8dea3712136cf4f111642b2135cc5527f5099627988c322f620a40c996e68487032c230421b8dea1bec3de91632caa49ec2da821b18ad08fe0488bf716fa08ac4dc420f8cd221b2103c151218107fe17482eb14ad07f62fd8520818b031452441d5869a30ca0e4cd450dd235aa0e3c22b1b6d0716521806716ad070e08b887527e106de33786452a0506962cc83ac8343392c2128e44833b46442d2913b12f106665cc835683230bbcbac417f87e24fc20bec199116d05ee2d7910682df1bec92887d309860eac0f196fa82c34be4445824282bb152cb6e86271bb904c674886fa82572b744ed89e08253057418f412782322782091c33106b9040e028885281f330042ac8bd281ef406c079d6470c2103ae075901d235d03ae7c2861481c31afca8340dd8b42036e020870281af19ac38c40d5a03a42dc6eb40d182b608fa067caaf15d60dec55e40b18d9e594a057c259161502a62b38fb2810b32fc81a84f107f62e6407140758472002a034cd1904b234aa027c5a906e202441b4846a804b008c012404b8e1e3da2023c25b1dad00fe4248f38807b199c26688ac807329d40338bc6806f50d48478e3300aa45ba01ac15b10b5004e6038013174230240118b6b06f61e72012ccd5212221843e98dd280272dac0098adb06da301c0118959004a199c5f280fd2766302484885c710aa08ac7af86151eb61b5c01a401380262daa015c669045a37fa012c023268e3022009c6691c4208b453a401186fa541a007cd9114bd0036020872109724e542e78b97019a09cc6c2400b8016003470d800f1d36004474e8eb10296073c68e91370d9e004c1078fff18f613c45bc94408027003470d800f1d3600447588e9d0296347407d8417033e17da008c00d1c36002c0078e9b0bf6004405682088023003470d800f1d3617ec0088c9b006e0344005817709ce137c24c84b1095e118c74b8e9901060f7c6304011801e3a6c00984811d32003470d8011031a37ac0ce8d1d01ee06940bb813d0296368c74e9075008e14b41d891b31d3e3a4c74484a50ae60aec06d871a8027004c00784df1d35004e0068e1b002600460078e9b001a386c0058011041217ec74e8eb1029600ac68e4011801e3a6c8178e95001a386c0db81cd03a607440e78deb1d3e3a4c6d1806f027a34748ba87171d12118c24080db05763a641ee84a50e8e1daa007c011004a003c0068e1b001600e410485f50b423a74342873080730044012800f001a386c0e881cf007a368c105813d0f0a470468e4011801600940068e1b007200f40088206807b003470d81cf1b460094758813d1a3a159409240118072174c01280111d2e127400784c3001a386c74080dd007e1e2ca608463009e136474a803d100d00fe005800d1c36009401c81ff0be500e60088e97001a386c00580250412073c6d181cd1bd601bc0e88e93036e3ebc1058f49093a003c2618e8101ba04f468e91c11d121a2415d8ea320c219f482f8a10804b004474b849d001e130c0068e1b001605dc0ce818d034a34746f580f71d02037409e814b0072368c74e81cf004a083c023803f1d2a0f6c2968e9f00963a4c207806f0fc2417c3b290612f46058415a8ea30ae624a425d8e98809706941d84047838a14b474f403f80de0ec48d98e931d120aecc0689691db10096007800d1c36004e0ce8d1d029646fc74e4011801e130c0068e1b0022004c68e819d009600ac758802518ee330a015c04b21750096025819d0e2e40b42474011801e003470d800b00223474009c13d029622746d140118e2e0674814848d0be6073c4598eb0801f326c0068e1b007e07346f580131b46004474a8eb1027a347428c80f903a23a4c01580bb001e035c092817703f642d40128e86807f004c758802b0026368c0068e1b001604f468e803f040e314c0cf81a122bd00fe0068e1b00223a5401580131b4604f468e91970a32014c01f82d3025500fe015800d1c360f2c0098da3001604f468e919712f60822009c00d1c36073c02390391a3a004c298814b1d39004e64d800d1c36073c02390391a3a00fc82d8deb02fa00ac09c8027001e035c2618e9700263a6474091e48027003470d81cf2072347401f905b1bd605f409c80f3005a01a474981c3216a3a1c165801280d3073c09c8027077240ac49740479936004474a802b008e01a40bb8d1d007e035c03684c3001a386c0a58e9d0a62149c2968e971d023a7c66b91e51d3201ec1f28075232e3a4c0fe81cb058a01543f88f59251901d60bb8c9b1a3a00fc367800d1c360b2c965903b1d26072c00940699a3a003470d81cf21fa3dbc844884d00463a8430687e70009011e58e800d1c3600ac0088e951936014c0348075008e01dc03c807b1bd63a1c74c9167006e035c261929323e21cf4751905f0b7e3a5c7408db280eb00dc02984c307ca0f8c74c8e971d025dac7db406980223a5458e802b1936003470d8ea125d6008c02383e507c63a6474b80432b96119c2138fb307f62f02023c053232e07f2015ce8901aa003470d802b00223a540348e9d029634740cf8439008d01a626180691b4601d42988e8080eb00ac0bb8c9b006e3a2403a8e5b2776448485897cc80eb) (q (ReplayFast.packedGroup 6 0xe9c17982bc8773563c37e90128763168c7bb4399aa02008473f41a19b0606821c5c82d263d0ace2cb82b286d31f7c7d54115822a148a1a7c4f107dd07460e8895a867319ac23c4335ad1e1df2001c679000503c636580f0828710040a142b3a5c640da156c0ed09c5085e05d8890841b08343ab407d80fa0d3a103c6692439069608994ec818b13e438785690b2e0aa46c785c4815319a41ea400f815229240078a6506f628ea054c0c5001e0dd405482030e220dbc7b58c4714be28ec52d830b2616085a062ca2914ca36ac007c0c514be080c054800f034a296c2d3856709e2147c623810f149255d41858a3a834b031452f80a9022e15540d28a5d0b3a081c2d68a6514763ed49b9872e834b1554405400f818a297c0548a29001e29940d28a5b022e0acc52e859d040f488c1038a3a834b031452f8a290612080c36380a90b4e159c2788547025a416c7ea92230715003e514800f14b6045c2d68a6519d2210a007c2ad001e28a418480c514be080c36380a90b4e53942b384f10a3e043c627957507c658f45248b3d034a366a156c00f03be032c1cf400f9452080c0078567055a296a159d4d926110ab60628a5f0612045caba8a490152080c388836f2ac6085e9e38a5c801f003c0548ab11916128c1ab83c90782442a007c0c504061b1c05485370a7a313cad58a5b001e2c1a062c0a904060314524817f86de46ea062c3a104063dbc0548a650ad20d5c0bf83711476085c19a9289055a043c67780c52e410ab6101856914ca42246338a5b03c607d210bc0a902fe28ec1d082031ede0d5c2b48a65042e3dbc2b486c7033e0e641568c8a842f42244f88a5b03eb045c677417f840646ec054ca65015229244c6817f14be07cc089836882ff05fc52d859f040615ac054898d149207b43878a65055242246c98a5d021e07d42d68217147505fe054898d022a29240f6836914c902a610180a90ad226340bf8a5b023202a42a78a6504065e4452f852314ba43941598b630cce2962159c669142905fe0548567040502a61018fff14520c24388898d2f224c847e880a914be0ce450a836d1dea296cb9586671ed22962054c2031ffe28a44c693210f4e204c7e8811306125e442e98fc104061c4405497911b8a199c50a8a5906da464430a8a5b001e05fa054c0a9131a080c53282b314520d54524811303da0da66778a3a856708aca58879f1ebe0c841b483b114b6299410182b314c23b8c87a8a490b5a1c441b68cab2e92297c1c5c5af14b90da61d88a5b0456080cbc88a1506d228a4a588fd101ae11c452c43698762296c054822b131a080c1aa8a4906d207b42008da107150ec653280a9131a08ac1d88119063e1e843e5820306aa29240f68dae815326341159791077202a452d88a10cce29644c68203117228ec0688a5d077b198445b40a9840602a480986fd0c1a53921dcc22b14ca0ec651494b10f3e3d7c10182b314c239f451d43a3ab1e1bf4bca438b949228546b28eb90cda1f2c3ca95970cbd0da650a898d14b25e440628c6486c7199c794420384aa298c002822b1476421c3cf8f5f20de0d8c0118a290d7a080c53243638b8e299212aca6304aa0d8c1b4836d117203f44c6912b14be52ac52d877d021e2994a2a8a3a86d30db407e8da1131a100452d94ab2256297a1b1ca632f22285433483630c86008c514977f0c210d8e8b68a6286735e446e2425594ca09544c68a6314925e4419c8023145236841f384010d1a369a19cca6314ca42445248255131a15d451d425594ca03f45248a1514c60314334825500463214514425584aa28ea15dc6bd29a60df411582ba84ab292484888610fa6095406290aa8567195c3088a2914ca08ac19c86c50cae19b431d8f2b26ca0aca19cc6570d8a141452487112f2a1bac52d854f022e519c3d388130e4a1432170c6690cce2b2c07e8bc085a719a456642c797c22f6c4f494ab17990aee999872683972c6c163864305a62c3c0e58b19000a424442b87a105c1072e33386430cae2c5c0e58b15099e22b20e5ca29039626bc33385a30cae2c5c35f866f0c8622b480f84c30b5a24520e5c6670c8623b4bc892c9106e1c6458c884710f23f4432b8b170cde22b49b490f50d2a1a4c26184d1098a0aec2d681cb05de2c5488e8ff70f862c44b56838a85a7190c5148363135e0da432b8b170cde0e8c54a833905a62bfa1d1d79115a50ce6388836d23222c4408c833886d30d8c4d786431632424442b88590f4220341b4822b0c2a36dc1f8949116210da64d788ef2f220c7c087811916221df46e28a9486c728a432180fd152a0b2e174979100550b1e58d8a29058e2c641ae86b90ca24c3c42b87a105960014170c22b210e2bba165c2cb01fa27dc54a8b11045a2742165c9af0226352c4fb8124858f2c6c5149791058e0b2c1708763135e044c19c82e315290ce65b1836d162646447b48b110a462c52171cdc5045a50b2170ca2905962c6c57f83571dde2c5c169d62327b50b2e3888aff163618441158de115dd0b1e5149791161e199c16387110e1e2bfc58a81f71fd10b1e58786672f220b1c4d781130e323f44164d093063d0b1e58d8b0f14520b1c54a822d05d25ac454a86672f222c5426787fd1eda1ca413482410d2d0b1e1d78b13237a5bfc6798b11136e2c52162c02321210af6184945f21b6) (ReplayFast.packedGroup 6 0x1a600784630ba6137c8bb400d81420032017d57113bd006e1c186a8801b025c3888fff0d8e1bac017810f09420034306926d0f36144400d82391d06126c62891ae8037044c08b89b2801b00340348041017203b400680690e221b1c47b80411ffe006c1e998212065006e02080e5035a3e6400d804b012901a600684a1021e3ffc0348e6101aa024c0a4862a8127530400d81ac80d3039c2118614801b043c47b8093078a319c0498fff001a1b1c03486c71ffe4364a138138801b024c25086c71ffe003403480f50c2a05fc35a801b080a13e4824813881eb128407a417f8d8e3ffc975861520a657340dd8032801b34ec17c92eb001a05fc11380f482ff1b1c30a8fff25d6414cae68466801b18547ff801d0036101418b83cb001a152a049c09301db128408780d4812712843638fff021e01a4a1381ad02fe18aa034c6b3020a5ddc25195ba805f025c47b8fff005e0944129802d00623ab405b80c7019604e420f854b0412319a017c6c7012e3ffc076802f00d20cac04984e52b75024e02690651ffe23dc363844709fa0e7c1e0836d012602d412d439f9ffe23dc388839f035a40cc1e9439f9ffe23dc36384470a96319c0728208865701a47ff86c7088e120447b83bf01731c44073870311f21852034cfff11ee1b1c22380b906560f141cf82f9037656ec12d84f909e203242088069088a51347ce406998ce077403486032dfa5be41e48e42873f3ffc47b86c7088e02e41e290d90376096a195cfff11ee4bac1e286c7088e381c0dd8e5f21b2096e09c8c66837713f427240b99ffe1b1c22384810172096c195854b0a861acc0dd432b8d8e3ffc223832b23da467c633432b8e223ffc02082af07a60b540ef839e84b71b1c47b8fff1f0e08261e08f8883771b1c3888fff11ee1ad427e8139035a40cc06383d3017f3ef46ba40b9888e02d412d9821027100be36380971ffe00bc04dc413024a107cb1e84f11d5100be04b80bf0d8e3ffc936832b0a7214f4017804101363ffc01780b920b6330c2ca981d0e223ffc09c81ad0192104438184910c0616aa017c02f02720324628841e805f00bc8f6841f21e6120205cc0b50172449409c409b9ffe23dc25e8539017e330c38886c704121184049809b0376039c8f583f6897b006c00f84a3ac0204e2230cfff11ee082429c87110d8e01041fb82f7053635d21fbc3d3303a40ca104c3c5039e06b407284810412006c8f6912901290cae07688f718ce0f1412dc25b05f502fe38886c70dd623dc7ff8f8307c602fc06484bd06560fdc09c860d09020f1463343f789fa60742a3432b9d5a014c08040ed8d8e025c07683c311ee1c4436386eb1a52053467d83c50c1a1202076c6c7012e3ffc19584471a520fdc0a6814519f633640e78f8701da3282223c46b02490fde36388f71ffe34846948d271a4605341fb8cfb00020f047c380e51f110cae661832b235e107cb1e80c9088e049481c96ee888f34846948d271a4a34ac0a285d519b2111c82d857319e10cae01784131a5205340a28cfb035a33620fdc3c917ae15545e440978142025a0bfce610292120206acd891cc1025e04b8fff0e2239fc3b1836f02fe03541f693c703f6045c19543ed89a6334a195c55500ce2f7c5b98bd083f7019c5e4417f86de081460b87631c4e17244e18e8481ab019c5eb40a18e22386204bc6171ffe1b1c73f83ed065608b406a8763012e51a462784a32c7a40e42a340978e220dbc9e3817f1ffe185c36396cb03f6025c2a485472c7a0f8c80e8614812f23dc7ff905b0356025c050903323da120423081491cc1025e86c80e7012d07ee7ff86171cfe07ec26281391f7e47b430a44c583f61b1cab640d587da0352251c7110192436420f8df081ab185c38886c706de3dcc27c84fd0d663ffc73f83cb098a134425191b50c2a319ca3880d489a30dbc3888f7309f213ec3638fff1f0e5b7c39044a389a21854251969689a3013470f8c66898b1b1c6cc8e150c290fb67ff861711ee1c443638e7f01fa1f941d784c5078a0bdc6ba84d107da4aac27d84fd01923e943a58614898b185c36380fd1ffe39fc3f2836f26461314268c6b52eee0c5c67181052da9131627d84fd1cbe1d64019432b80ce3ffc30b87110d8e1bac73f86432f222b0c54a8239098a1e7c3d3832b10261a9c5998ac70aaa5342262c117095f3ed4552432b86121b0c3d5883b0d5a0cac31184eb025a3d8a253c6f3159d025e82d90390272025c0d544a586de3ffc2d18205035e128e82d8c6689431c4436386eb1ffe1f7c7a9865e893b1bcc6738837269d126e7a5843308563a9224cc2e91f2d12367da81c485f70bec3e3448192ae098412d8d0e88f3003c174955688df08e4590446b89e2313a233d6d500651196aa18a1c88c3385c0a58cf884af0c24ac0837d27ba095c76d4427962a019c5184421822e278220bd08703890a2632f8d7520460a220abc60f2bc61b3c5138157006505f657e865702f910568318032881f03f436b43f98bd24c1a1f7c0230da90f7e35e8fd110b24cd4a5843dd9fa2528a1c0c3810bcd0dfe7e8885906fe0c621edc22d1c4108f6334823c87b33df471086fb05be08ac3de952305550f561b6919087972dfc67143c98abe156401c433b822e0cea1e1c0532e190bce7f58604857b1bcc41b88790f961c643d7837d190a))) (q (ReplayFast.packedGroup 6 0x159c006418d8c5257da0b6c88f16c622120a2c3710b3a1f346c6812e823f34cc09e8db081cb0e4466e40d59dda55ba02fc05f00ba003a003c11f01ca051400385a70082047c0d9809109e256acb9d81af211201dc03c816d2cb6137c8d9978b01aa04140c68f4d07690636002829f0c1a28342949223029105b603b818c828b01dc03c835d028a001c2d38041023e06cc04884f12b5606bc844807700f2137c32c96732366094476c800f1ef6376429883b4828b039408fc19300f2047c03b84f1274204740b692eb0d960514ae680170c35064e08f807709e24e8497581ac828b01e402084f10d965e2c0a2831682db05b431b80671b0d05b61cb835f1de62ac40a691371c51047e9758519023a01dc2788041000e24cc03c8c210c1e00cc18b959d0cb1035603c804109e21b2cbc58317044235ca03bd5010b4e563c03c84f10d8e159c62783e3023a003406d870f1cce31548478398800f01e4278807720b605b408f811d0326001c2b386c72a0215241f1803318aa03520d6ce750bf9063603c835c800f01e40c6835d000d06360b6811d00ee047c0c5807920b6159465f8753031a09d418b8033035a0accace8ce0831b01e482d856502da062c3a980770082064c27882af0cc6592c59a85cb0411001e0b6811d00ee047c02085a70e06064c03c905b09e21c540c682af0cc634ec32f82f71982001c3658fa101e1063602085a70e061c540b6811d00ee047c0c58079210a09d41e6831700660a5cace826682db13c4b9d83ff01ca13c4b9d95ab0b4e563c844807920b601dc07e816d09be06341188e5f0c1a04241ae978b154209446ec8ed9001d063602089bb0556063484295c083774f4c6a8416d8b4e563c03c835d23664352072c5a72b1e03920a2cfa120c503ae35782591d5500a66df81451e29009e1ae8f18803300a4013801881ab4b2c69d40798d9e13c49bc8313062a0354087816d00f201ec5948033197e117c1f493a30a9e0cb411580eb03c606ec2a681d3190106ee183812d029e4d143ae40eb865a05b49bc8313062a01e459480d500f600cc1f481212a0246f42d384f108be03d465f804103620a7c15280870cbe083407585ad03763342106c6cf23020cf42a640eba6f20cb4278807902da0c4c18a807b00660fa422f80f501aa048402085a703620a945949501237a32fc07581bb86620f3438a40eba6f20cb4278807902da0c4c18a807b00660fa422f80f501aa048402085a7036206b45948cbf08b6021c27093a30a9e54040878307053e197c336822b1b4203ac7a6823f0bba4d1441840eb81d624d40a08dc880f3198c03c8021037508262e18938837705b49bc8313062a198c03c8033146a106420d8c5a835b05fc33180790066104c1fd8ec082ff01ec24b416da70603569d280d48293197c263866281ab035419640f5862a0d1ca71901481db04dc19f833113890356975937906260c5407681490456422436780410066210407a85ad0a8a008427b854f0ace14a42968a350972183c6408e8503a6435419786430cb25174336874901d603520a4c04109e2169cb9d8149036503d60769379062a0c4c02084f11af603d42d3973b00b60526594829f0cc503d69bc8313062a00cc27880f50a9e2e741f1935e81eb00849bc80f506620ee418983150066210484480ed1af608ac27b8531146a1104307864309be3cdc06a86d91d1a215a07ad37906260c5401986cf09e2153407883e9207d03b69bc831506261b3c2788077006603b40ec813729c603c41f188c32e760832076d37906260c5403b803302da169cb2d40eb8db24e2442b87a11d1d039684480410e2a1c0a00cc0330032048206acbd316b62f643c189e681731bec7e087a906160c7c522822d155d02868e1926e813730042aa8c10812b1b2c7014093824a4a3c7bc91ec80d302dc85f403d8abe026a006c00d0e223ffc36386eb00d200f4049940d0676195c04a8a77145a4c7c3cf8f5f14f639f451f409b89a6323204ac7110d8e1bac0078657007a3ffc049940d0676025404d85a10b3615640508a2f14fa4c7c26987a7106a3232050c38b146e0454518409b801e15647ff947d07ce37a421884251ad603ac6b04095930e265c98f879f1ebe266c73e8988812711c4092403d807a174c38886c70dd6195c00784df0abe134c61d80930129025e04d8446812b049419d8d6a8127157c7ff8093217a199ca3e898f145629c4536859903de1b04337863914d1024e0498aad146e31144cd4093932e3114519403d8e221b1c37586430126195c0078095012e299c53b803d14f5025e3638cbf0786422204ac7110d8e1bac00786571ffe26542138a6b150a044c98f87a50e520cdc54440939ffe024c2818125022e3ffc0078559012a28ac1c5874514d102562ac8503099a0fcc6b58d5b2e163efc09c82ad18cd024e4ca8a3114d64c843d38813001e0fcc4844069801a01a43b180931ffe2ccc5188a6b0cce2a24379957081273ffc3888093007228b45338205094a199c4e185812b4d024e36386eb0cae39fa034c5d30e221b1c3758643001a3ffc00780690ec6195c73f8a771ef6299c33388ad14f501a61b7800d0e223dcc0348fff14560dbc38893c72ac629a2034c1170a06003c2af85d30e221b1c37586431ffe118c26583f327e220443f6843f0816381c03496ab1349) (q (ReplayFast.packedGroup 6 0x1bcc097891e814f01bc03880a5014e47ec3b6906f24f63d7c3b987ff011a0004035807300da48ac48285bb077a239a053c001014a221c04e87b50f9644ca052c08d000205b4037806d014a222449388fd249a1eec3ba92171242537c79640a5811a00040b680a505520712052c06f00e249ec3da87cb06f60234000816d0552422c462409d800205b40378071110e49ec444408d82da24ac489924d0f6a260c62688d0810f07b40c24001811a1e64000808711c6260c379866910a10236000808711c605b40be892a810f00044898087249a41bc37b8110810f03f44a7400182da03140004077822e00e2029c06f00e2014c472400180ee0004037808d013a235c043895e811b000446c88fd00de01c4046409d80ee01bc038809d038a49ec3da88831189027604e87cb05d654d204ec06d012301c43ca8206811b4f3411688b4810f237c0fb88d880ef0004472891700de01c4029d5cf11a50006052808700a626b4036807300e232940008cbd2c220eea000c07300a601b40438077199a03f4000808d1996308c382897512a60994088407781fa0294000808700a626b40ba808d00e601b466581d7197a1b1c03b809d0a9a13f480a966f2ab2324466385d9012225d204ec07300da26b40ba8c6d00e2329462c809d014e01cc03686170c6a0e3464f40a58002021c02989ad01924054085922922fd014e0298087011a411c00080fd0335014e36380010cb6014c91980a52452162c35a40a5811a0004043806f00e601b46438c8918fa1c1403b80a480a7023432d808706e201bc036813d0b5259d40a28c87191206cc63e8705021e014a0a2c3711a262294043806b039a0594635803300a20c0a09ec08d00023e340cd808718fd0236043806f00da02340ec81d303ba31cc0a08c5e811b00040438c390d8e26b491485870d69014e92b8916800303f42ce808706e201bc0368071031e023400081b118f259d463e82ab135a01bc03684cf08ba43a4641400180e60514043806d027a32448e9800100a502360378071129225d40e286670de6023209ec1e3010e04f40a2ccc100a504f627c859d0b1a01cc0368c9100e601b40a08c6d0a5a053466440018b1201b4043859d1eee0004039806d029633243738cb280a705a403b859d010e01ac0298c1304e60832029d5ff0b3a3f2427c8371010e059c64c8f7702d201dc036820d04ea196c63180532656000459f955b062e04f41988ca9196a1a2465d413daf621b9c09e8c6880a716747e495ff18c6117c0358169006613e405b8f7702ce01b48e9805100a6051418b80ef0436185c0fc97b10dce323c0a08c6883f301b46378341001632d46578c9504b210c40fc421b80da091c10d8c6f1972002c65a8c8f192a09642ec88c484375ec43738224841b0dc415882af251e2cfa097c25b24ed029648b896d12ca47d441087bd2499028e92688fc812301bc0398071124e259c0e2803928ae49ea043c09104f6027405180a500de021c097821b124e08344a4421b80de01cc036807104ca1fe49158293123d04be037807312ea25b44a9927700ee1fe49028964810f021c2ce812f043602440378071031e0a941568ded1bfa0a7c14d82d52cee1f32156c4d3099e24c2152c091054a133c155c95306f62412152c37100de01cc0388e051bda0a6c32d93c71bde38343438df70dca382a10dd2870f89063e0378071123e579c47e412f8122252433389750de6249c0378071038a02368b9927a810f063c10d8167010e023432e866304ea227c097421b812209ec037807300da01c410d82650ff248ac48f8953052724144a385f124f50996037807120de0994492896d24f62432132d06f1fba01bc0398071248215ec91b89168437027405180a500de249c4a48975041b259c0e286670435063e0c78cc1011a0244106812f08ba0884631420d812233040cdc1751f1a1b1c668854d1ace03242c5418f831e01ac046809103521854308827507ca1b8c4a08408831f066c7bb40c5adfe05b42b480c5237505f60368071040d03160be811724ae24042ac923f018a24320bec06d00e2063c49088dd02fa242a0c7c18f0b461c3cac78cbf06e6069c0ca860b1efe26b20bed24d0f721e64103416d82da05f40d6c569001905f60be88a3041a238c037806d00e2244c92687b90f761e643ff8775242e25840d686150cd20a4a106c17d02da1c4c1b68ef512c235a4451806f00e601b44b58209a3ea20843bb921682fb2ccc0b6c16d02fa08244c1816d02fa08244b5806f00e6490441087bd04190826104826500e601bc1529241001a159c4b242a5801a20843de924d05490996039806f23ea26dc40d4209801a159c4aa811724ae24320bec16d12e6259c006854f0ace243c01c416d84120034388816d122e1bcc0be8265054b159c485426580de01b440e8009110d05f6334866711ae2d8c482416d8e2205f4004806f00da01c492687b90f761ffc3ba9217113249dc6b6866902d905f6006817d047f159c01c417d801a49343dc87ff24ee159c38889450b362d8c0be42098412228c0378071047e03f44a795e7122508fe471823f11a1096e40092f0847f01bc038822d279a244a104c25b12c2082411f87f884b701bc03692170eda08fe837820da49a244a104c97300e601b4915894f080209920d6c3f100e60ce4200894e8327) (ReplayFast.packedGroup 6 0x2adcb3980fd03aa340c4e984fd168a04241b396e7173d09768c4863a84b71e84b0d4259949a185c5d2865905ea215c3d090930631095633483da848b00e44e98871079207bc01e81250416342467f88310dd21e841644225962e27945e48bd7281e2e3a10dc039038a045c122420fa1520012106c6d1045a02a412a417980e621547af8179156e2e9c5cc86d709d605d45cf417990ae1e847da88610fa61ed442a8e8b1dbe05e49008b9904d213ac11d817518050826334835283ff01cc42b8023106e4d1cb2e407383fe01e401190911b6e08ac10480731599082601185630db101ce1f7869d00e63712103d5e31cbd07fe01186d9212244420fcc23327660012039cfd110b201ca099c02307520dfc3368797026507a6794869d0d4a41aa000c0010579077600082a083b30004b9941d38002393a0e6c001223906ce000903c834b00043f8419b83fe2afc1778a22831f203441b85070cd22682099c1330cbd061e4f481131f6a2d720c2ce8f0b8e2a920c0cd171e6e3ef4a578181084a3c8a0c0cf37295e4aa47ab827f1d7905f68118cf7096a0d0c191406f8cce133c0374175a0de3f7438f416d8e320f7403641678ca6134c0b34169845a12620b3c2e92e4905968098567001a0d5a0a2cad9134652ac08c82cc82231b5442b87a1210e271c0888b68827b01b4608413384d239c2097c3df0e3104b6aaa95491571042e0858bd482230464a55831f096641a2085c0671505036e269957a818b045c71f40a78cd207ccac240a599461f041418e6880f70fa403d80a5002e1842052c47d2d55021e2988f0680e31b048e5406f9c424bcc97c884704c61a5a036c4cf0cce185430883f10c863f341a292f880d736e492f405385d637e4859404f821e013a000c00100da215c02980230db20b14037807100d60014115810a80a701b442b8001010e014c47386bd261e22c2029c06d10ae1eb4000805300e223ec35e96c11ff21b5412e88d2810f01b442b8001010e4244037807100a6000435c8f3100da1f2c0f4408780da215c000805311ce424443c945f0f961a1cad84073a98e0fba036c7b50f2a014c0368071249a01cc10388d680e701cc0438e7708c61ed492685030f420c7c087811080e71ed492680870f42241403988d7014e52c403c88e680e71e5400081c700e5028e3318133216d02462428614810f1ed4051808701221ed405280fd01890296926890481231ed406d806d0122014a043c463014a08ac3da87a1010e52c492688e6810f000401187a106321a941b1407380da01c4bc9406b8a9e000412f89430aae2592029c00100d6021c02980010d72245a029c06f00e249343dd881f279a08ac00086b900a601bc0398db712da47d44b240538002014c09686bd0d7223ea096c00100d6021e98786d50c9e003a029c00100d60b1401180870da2245c36c925700a6153c087836d25064434a94410ba79a245a062c7b50ede01bc036924d0215028e926890a80d7021c03580c510ae1fec3da924d0146215c3da924d0f421dbc000806f00da239c44394b1242e08ac6db890a8223241419a890a8217485c44340c590ae1ed406280dba49a235a062c66910ae1ed43ca806d00e2493414882e91161029e11580a5800a000204ec837185e0ca2035c08710ae1ed492689170f6a49343ca88b100d6235c334822d013901ae052866f08ea1b343da924d10321fec3b7806b00de01cc03680a3110e485c4858ef5152e0714920890c814b1ed492688b100021fec3b7806f00da5af446b80a3110e485c03c890a814703f4599890524ee071204ec06d00e20a3a043c08710ae1ed405140878002021c162892c810f23a400083df0f6e028a000c00102260004037806d030e05b404e892d0de61dd40b68087013a083c46c409d813a0004043806f00da07b408981810eea1f4474588aa813b0004036807105d6081c3cc87cf11d502363d990aa8003000445386f3000205b444480871d8a2212043c0a5000201bc039806d010e25b4453808d04122592046c08d014e021c4ba870f0189021e05380a5011a05b40378073013a036c4938967021600e404387710eda1ebc7ee85790af63cd42d6869f0d561b1c2b380790a8e23d40969264810f029c06d809d02da249c037806d010d042e4b3806f00e601b410440db813a02940b6806f00e601b408589250412036a085c08d013a029479e806f00e601b4038812f021604441bd927b056e1eec3da84eb0eea1f2c0c3810f1ece422c45e4111811a1c3c02087030b3e242a085c12f00de01cc8fa88211fba1ddc0208111021504be05288c1025e2554052890d0232495a097c0a5011a1c3c2b58e19121a0c9423a410b80de01b490b808d0e1e1c0c025859f1289036e046870f02da0314490409d8002029c44c809d011a1c3c0528001112a01bc03991f5112603162cf80da814f0294000806f00e6029c45388952482027641087bd0139029e0b680a500de01cc03680a712da24b40f9881709da259403c86bb11f5029e052816d014e47ec132876c814f02940b6806f00e6249492088210eee0692052c0a5122e029400088a7014a023405380c512ea3cb40879256818b0294037806d12ca493490c87ba814f029405391fb0eda41bc92640a782da24b2052c08d000202942cd84570d8e13e43e28fe115ad0296053816d014a))))) (q (q (q (ReplayFast.packedGroup 6 0x142c4f4402f846e00bc333800f007e012c07e8b87064a2d42025c237005e003c01f866700b2010402540598c2e01bc02c93da80df01ac5c38b41139e22dc5c580d108e22e2202cc5d30c2e0dec6978b511d1622dc3e48dc116a9012e035805927b60dec0e2804b16a101660358b8d00962e1a01fc03f00d608dca3e802f0cce01bc02c80c122523bd44ee8bbb16a203445dc40c1977a09c40e289e30b4a034401c406f807e08dc1b6806b28fa1c44017800f0cce185c2e9806f16c65d241448b51018209a4968801b1e36072c1ba827f06aa03b41a4406f8ba600fc11b836d00d651f4388800f0c2e01bc2d2823f16aa006c10181cb0f3e0d541238f5f07264da41ba89c4847f01ac006854f0cde1afc2d7863921ea21e43d0880d1032080c5a983f91381080e2888fb480df00fc035800d0a9e08dc1b6802f0cce19bc35f86170512277411f8bbb04d2374201fc06b001a153c3888237005e199c00483b111e21d8c5de823f17765e145dc402f846e01ac101800f0c9200341b687110cde1afcbc8803f0ffa1bec24e87290f520d5437486952f2a072c72b802e807f01ac101800f001a153c388803f0cde5e4400488f10ec608fca2d806f022e2ee211fcb5514062ad2101c66f0d7e339c01f82372f2218dc03c820306f656245a9420380d62d048a98264807f080c337823700d6003c324803f2dfe093c03c823e849f003c31b86a9039508febc88837108e1a54177887128b62d0201fc00f0c92080c3378b8d05de00fc0e2420380d60034101823f00d600342a78711049e00245e781c509da0a82127d79113c622040e2420380d608dc007864906da1c44006866f0d7e185c8948ef52dfe1f942888125049e080c24e8355039509c65de859b179d08de11b827105d65e440078649005509c611b8acd001e4f6c1bd8aa4846f09c4035800d001e159c035864905962b3411b83550396006c552423780d600342a787112f222b0c08b8f6f158e0a349f8930707e22b14004899d03de310c11b8ac0851b045c40a87a9095d09c65598b93094e003a101c23900ea1ba4696418585d65a420bcd4991d2221fa0b4c1c72ed101ae035816902f201cc0c2885683cb3d14445828c830b5e449964133845a04ca0bcc06b02d24bac0bc8acd0d7206141158db7041e3d6c5618b0120222b120c2c06b02f205a403988570f42008c0c2417980d605a403988570f4205e4747822b000a36dc07e8bcd16ba5ab44f4417982d201ac0b6c1f900e621547af88570f424bac02095e302da08ac11882ae82db07e49758615000a3d6c207841482d301ac0b481cb02da4ccc35e86d510c21f4c1d086372116080a0b6c22b1b52003a0b4c20300d6072c328972702d205b4559976903ca08ac08780051b6e3934138817882db01acbb4822b000a18546db816d1b5a2b0a0b6c3f100d636dc42a8f5f10ae20343da92eb06da44a407e82c70dae18cc13497392c3a27048018b5282d319a4bc893148003307c000406b82d2279c170806b17225e440b6837116b639b41ec416d959605b40b489e705c238845ad416d845a080a0b4c06b17225e445ad8be11d2257545e08b5b17c201ac5c88e6d001e3784845822b0f96497c3d096ad179501ae16689e702da2b2c0358bcb023219a4a2d8b5a80d72d6c0b68acb0cd201ac5ad816d15960b344f38bc1001e586c898816882db2d6c0b68bd9059a279cbc88ef517965ab47e8927922522f020b6c16d17c10b163338db900d905b616689e702da2f2c08c8b5b0702516c5e982c90cce13e42e79249178105b65ad80791632174c16689e72f220d9c5e9816d058a16649d28bc110d65dc422942cd96b6003c59982cd17b20b847109791045603f40368bc0859b095456542c596b6279c16282c989f2199c5e096e71cc6522c22742c586165e4422542bda64220cc01e42b7a2fa0712157c319060e25ba155c5dd055646aa148c07310ae1e84011800504560a440f442ad845609b2137cb2704de2a62155c4c920e50a9608c95a285431bdc710944525b905b6333816c853b3dec00740a5994602944de8ca885370c048b7860e852742dc0a441b583624df40da420186de08047e7808926fa31aa148d08721a50a3e33381e8850701cc7e2427f80f2593c2d5425fa10e0a7212dc55d0aa230020e9d45f21b612b41be83090fa61ea439683a5074e52c47e180df037e074a06ac0d51885091612f8265174a01cc42b87a102f200141159087168905e612d80fd13a6097c1228ba304ca2e9413d8a4d2766008c4918ba7168a171c0bc822b1eb5099612d82451746097c49182650cce2e549d98657286a59cc6d24265848a2e8c5a291511c41096e55b825b14990916122866f174d096e12a8b44848b29345a28265174a096c1858ba70de60914b7f887106362e243d28729066e01040258b94848b00e40378b9501fa09145c4425b956e2d1452686491e8a096c4234265968a2e9c12f80230b8e08ac30b911e84c7137c759425f84be2e8c5d38b03168a006c526425996060c2412f8ba30da2096212fcba704be2e9458186bd1712193c36a88551ebe248c131976903ca08ac08780051c9a103c5a28f6113a617945cf4263956e097c5d28b030d7a2e2432786d510ae1e84729425f974e1bcc52686570d8a2e2458189230c1e03cc12e83690c7e5ac48b7803902ce) (q (ReplayFast.packedGroup 6 0x20c401e409b988e01aa02ec05d16ee3f8c0378a0102263ed43d495d522522fc202ecb7706163f8c037827b140201ac085807918025cac02e8a8080fb22940bf405d98025ab43d388350eea1e7c7af86670232304404d94ed191a07bc9b9900d02a6127c26b868103121c2402e838520cd01be0858a8115c619a422c8fd12c362dda035c06b00de2cc403e8ae30cd22a04a7b8fd108b2042a03ec10b00d601bc03e8bf10cce2cc41848a010de611647e880f50232300418c822b1dea04f207ac06b00de01f45f886670de654e4598407d80d601bc5988a0101ea042c360807c81eb043c08c8335180101f6035806f16620c245bb838300fa09a432f866d28a60c6a03ec3831e3501be03e806f06da042c06086b901ea08ac08840f5a122215c3da87a10c2a18cc00082690ac603d4b9c858281eb26d41ca8b2680fb01bc08586b90de6030403e968f0b4a0cd4200977117e6043c28e854f01db04fca4240c18c9e000203ec005045642643339769163d01be03e866900de042c35c86f3106e215c000864f28a2155c6208b2680fb01bca9b8ad880df042c03780010d721bcc3278169165e2a6c2ae952c80df0004327806f02d226d2037c10b00fa2a6c57886690c9e1bcc002806f163d01f6327816880df08ac266816080d700342b48001001a153c2b3810b00de27f459780390886564c18487a50f4e37a441f881307e214243538a7d286a194c0358c0e80df00342b3800100ce264c000800d0a9e00f415e8831018a2c9a035c66f0c4101661c18326808b3dbc53e402f938e23344fe40118d721ec4a2a85c70e4e19d4022827d0f11003e5f489ef049a2d92000c06b000206b40088059005e2e3c007837b16b1003e0178b8f001e2f2402c800100d601bc58b811700fa27942d18b5921823c6c6778fb502a2078c3d087cb074a516c14085690a2a2b241b8956a80fb00bc46d8b5880df00bc5c7805900de539c4f2406f80b21b04017800f179201ac000870f0b462d6408b959319de1e7c0f18f5f0ad20bca007c06b0d8e01ac000870f0ad65cbc321859f005e24f4bc8800f05de0b2c0b78ac90cce06745df4059800200bc03596b10cae2f7a008c001054e01aa000c011000200bc035805900de311c5c7406f80b2004403580011b2e423c32b9435123a01542414059805e01bc5ac80592f22003c177957d002201ac32b89f7286a0004333866925d6050c560406f801e01bc1158011000200bc035822d211e01e4564406f801e421c3d087cb00b20bbca9a405980d600bc5eb8011286a423c200822b177a199c71081c480230044017805917922f440fd811703d62d6202cc00100d6423c02c806f23da01ac8478d970d92195ca1a800f05fa4bf4b22810d1db101be035908f0002365c02c95e3251e3bbc37f86fd286a015432b8011046239ec5138da5127e1acc8b7829b0a82353c07a83411f0206bc055405980d6016470c86ff0dfa0004007908f286a015432b8d970d92578c947806f291646d4974810d03aa340423c82fd05f501be1898d791cf6055a02cc06b211e0004a1a80550cae365c36480591af20cbc020829b1cf6288202cc0551a0a09247d1401180de004402c806b00021674b269435211e195c33080f680230164000806b002201bc1b893c70dca01aca1a80fd01e645bc931942f042a549a037c05900d60004008800f06aa5e44092820b0a22351c84786570456343467e8dcd0d162464683405980d60004008800f06aa00bc5eb8bc9171e07ec0fb80c5276d0046000802f00d65e4402c87111b2e00245e48b59001e279418582552e562b24333801080b301ac00086c92f220164a1a908f0cae3bbc37883f100aa1bf42a7964d0cc2137ca98916f1f7e498c9b391b5046a549c03e90c90cc60d042d68297053e30dcb5781e304360ed408f868f267101660178bd717922e3c007805913ca045c017979105c62b2407e8bbf0cce562202cc02f17be04640f98cef16b100465b18bbe800301ac00887110002423c32b979501e650d4719916f04560fc40e5800f001a153cbc8823d03862b0c5b1979100d6004438880010cae5e540e5800f047a03cca1a8e3322de00e45e28ac301fa2d4c3c189de802300445c68059139e2bfc5c9800100d61b14847822b16820d9c5c584f929163e845a083171c42042433396e7170d01660088aff000201acbc8908f0456480c3348667156603f45c34011802200045ed805913d201bc0088b1b0612000403597912696423a037c66705a603f45e1405996360c241d0806b03e6423c11586370f4500460e58001001e1b0403586c505de0044336804b8cae097201fc5050d06534a000c06b005e2c5c5ef803f0e222e3c025806b0e2200bc5ef8b17171e0df4bc892a3159200043338bbf01fa003c1778224807f01ac0178bd7162e5e4401f800d0ace003c5e48309047a2b2402c930b17a101661b6802f00d600342a7979116c64f1c1f68bbf13ca199ca41403f80d600bc58b8bdf171e00fc025c471177e199c000403f805e2f7c58b8b8f06fa2f5cbc892a31592003c177822504ae0ebc6bf402f805e08dc0358b5d007e1c440258bc301fa0f545b189e9179a0344085404b80d65e4433382c528b62f6c77a96ff06b500fe017823700d62d74bc88b93007e2f0c33382c50df62f6c3d496ff030d00fe5ae800f01fa) (ReplayFast.packedGroup 6 0x1a6413095ec81eb22dc11d93f304ea1894019895112c60424b7340ed8b36004a06ac0131cd6584c51680d51aa5038e000835d18e2040c66240db8ac6000206ac5af12e216bcb4c97471a224a141458389070e5ba426a81d9039a1fdc3b49135248215dc277844880eb1b24376406f86d2462202ecd871bc5011600084df22de3762009c00100ba036c037800d0ace004c000804507e61ada022c06f001a159c00984630a9e0114000803700ce29cc53f93f110221ca419b810a80cf019c000401380de00342b4806f00261d8c03a409f9e6e000203acb610dee00045f6806f001a027cae384df008a2c7c534865302ce2b443f2803704a22fbc03a82390dd23aca04fc19300dd0116009806f01c60dbc3888f7301da01bc04f80e31d5e190c0008667099a011204fc01300de038c757864306aa1c4422a800d0a9e0dbc7b9865717de2dd433386f701aa303c2b08f6b013e5bfc4d840ed9f760002071c05d0e6d036e0338a4e81af191c00040818abe000203fc37b07b1017603f800100ba019c50d405d80ba01bcb7f801280bb01fc02e8001002603f40408bed02161bcc53e82ef0ca645e2040c013000e004c07e810b2b8e000437981f70abe48b46218831018a2f8a02ec00115c20e84096805c80ff01fc000866905d6042c04086530de61bec3e9953514f9020608586f309d2020408582eb0de609ec1d082fd01ae3b72040c10b0de601bc32186570002020406bc37b038a059c52040818cd20bacabc844d09a619bc607407f80de042c379800100fe190c32b806714fe19bc859407fad6201ba008c37b00225162037c07f00de020406b8a2f149e1af41ef887b02160aec771945f03a61a1c96b40d780de020403f80d7160a5c9c42b87a100fe01bc00994f7157203f4002822b01b5035e08582ef00de1944040909110c21f4c8558af505de3844037408181ae020206dc07f210e2d1a06bc06f00e6215c3d0801301fa001411580d7210e290206bc01301fa01bc002822b00e6215c3d08319210e1a9435095c916c10206037807310c21f4c42b87a100fe04b497580811572286c74583a506ea036c06b822b0c2a18441338a210d9a2894b2940db80de01cc43087d300fe2ae474588570f42001411580d7828e0c7a040c06f00e6217439488570f2a008c06b8081055a0012040c06f00e621843e9807f025a035c1d283750101035e03f806f0266293a040d2eb00e6217439488570f2a008c13690ad045619b430a82670cbe28843668ec32ca501fe040807f155601bc000810b0c9e3952042c1492552090c6ea408180262ccc03f806f02160204321933301e608ac80e90b710e605247788b8281034bac03f806f02161bcc84885c710ae08ac40680051b6e1854308820f0c5a00041f886590ac602141068a9b15b239745cc407f80de004c07e8005045609ec08586b902ee2ccc06b909110ae217442a885f0ff61ca47af883501b6171c5b081c50cce1a4c267807f07c219cc336867505e21974220800108ee0a2c1fa80810b661cec0d940db80de042c2e38a4081af004c03780fd000a08ac3288a6913722902042d09110ae1ed4117406f810a2fc43338a8116ee3f8c0378013010a2fc41628c112b7e2eac0c8810a810b2ddc06b860f0c8618541158001002603f4571808506de44ac60884d30cd22a041748b4b210d021600980fd01ae18541158ae3010a042a06bc001002603f4571810b07e210045bb80d701b62ccca9d808481b7300433486f31822134c12d886d155a50c496e92f924a2441c3f781bf0cea0bb40ee843e81af194c540408597560bac4bf406b899a0002022c8ad021500f6379885710aa218441b8f5f0fa6374c6e3402f81820a3a009c00101ea00f4009802f175607b408980450456175c18f4045807a00bc07a8113008a497c5f8866728b62dda017c0f5022601142b1802f0ba612cc0e39484808b03d401785d3008a0fc403584b30ac6042c91a96a110ae20348018b6880d701141f880f5088600f40098bab01f230040f69301018a09348018309061e1d7440a814f0eee17840e0904d02c5011601e895d0ac603d4221802f0ba612cc076403d805e3dbc022806b13fe004c4ea803d06ae264c07182ef024a100c4f9810b0ab219bc69c96eb1aed01ae01e802f0e1e3862022c02f008a1c3c035840d02c901ae0179089008b0494089803d005e1c3c0338a730ab230ac87286690cce286c06e8a68807b15a4017c0130e6e011401e89c702160dec0178a01132637849ed822b211e27fa017c045007a00bc085405d8abe036a01ec10b007a290400082ef09a6157c69a4045802607145d489fd021600f61bd88da802701ac022805d00e6042c42c86f3007a004c0428dc515c10216009804500ba042c379806b00e621640118085000a08ac2e38b6101ae2aaa042c06b25d60214009804500ba01ac01181ff0cd22aac18581448027011402e801322520014115810b0d7201ac0118ef50221004e01e806b008a017403988570f42042c379885913fa49e45f681c5091a5ab40878335002503de97584f1073900f6022805d02161bcc03580010aba02a401e80f7295605b44d140f7821605b456c403d80d6011402e807310be20d403c803d1345026e0628830808b01ac1aa809b001a153c02285b681eb019c4c940458002019c5398045018a))) (q (ReplayFast.packedGroup 6 0xeb41cd40a980fa578c975860d01520c4c49f817f1c3902a697585a100fa1834af181450d9a1ad4681821f2e32197c31380a9029f470c6da81e701cf0eb41b040a981ea136c09b961503cd01f62d095e30d9a4bac30780f3069a07546d28a211732582c1248ced1a0a340423e85351b6a49ac1b04023a5d60274000807310ae2064af186cd00460c8430b807d0c22183c07980210ac602a41a681d51b4a28845cc8b012c1642dc10982491a0a13ac68080130882377c7638eb70af60afcbfb40a98d9a01148da832f053501f604e807d000a02a41198290815301f4002809d01ce055c054829281cf001411592eb000201cc42f883510ae1e84af186d100f208c472f84170ac61e3420d90052c5101f604e95e301ce07e403e86270446578c9758033186a05fc51a407d80fa19720a2c6290492212a073c145013a054c0738a250002158c00886d10ada4ac4306955e81cf051404e800102a6158caf1807310ae1b3400886d106c215b444b8a252d72053c35a84eb02c2185473083f12b9639bcb2583c721b20bfc0738f75202a11140c741618d9a1ad4512860d01ea189c29c865f187e5d6a0a7c6cd112e054c975856d0d66288409187812ada1854313865f018e4aa20a2c09d0002054c2b180032bc60044368863d09ce03a40a2814f144a15b4730414f813a054caf180030c7a139c074814510c6053c05684c3002608ac000856300e6215c3d086d106c2080420b8d1104bd055e80e8f5a82a70d3c07b414f813a578c001863d09ce03a40a286d1000200442b18a250ada58fa0a2d2eb1376397c306867682272734a558b7081534bf480e8b00806b407429d402f80f200f2008c02f015200d408980110d720cec99240118022266ca558a7a822700444c494ab147d02a60548010806b004401a80a98aba000201ac035133e03f400880010c9e02a436c8a2310aa18647af9281002500d6002822b002200bc01a8553147e26e45334035800a08ac01a8023241a199ca468a2a806b1b6442b87a1210e28f452386671a1500be01a8005045600f403988570f42421c0178a3c806b004420088cb000218542ae8f1e804b30f40094011802200d403988570f4200944ca8113091900960088035004a01e4578842f217a07fa012c025006a01cc42b87a1101a0c7c7da822b147e050ea21948e804b0cec008c1431666009407e803500e621640118145002633cc5388a4b002228f20a2c025028603f40028233046238241594025933e00d403988590e3219a45098a23221e00920a1ca890de600d403988570f420714843822b000a000407e8563041a287201ac3e7000200d4327822b06325da43d489bf146d04f608b8de48013002400941338b1a004a097cd7b002504b61728378823f007400f8279029104761f980008223516c5b7408d811a5982086c2a90025042e77f8ef90ae637ca07cd25b169103d66ce8000809f421c7da822b009d038e1858b8481b71b3cb0786b4813b00042b180010c9e00f401a822b0db2215c3d09087013a5234579409d8db2215c08b864b290900f60008563000200d4327803d04561b6442b87a1291a4834843877e807b00f401a86d10802183c32c809d274a31dc19a409d8006100427a91ed013a2bc407140a3846a1964110948a807b00f401a86d10002001c0518b3309be03d430680db043e08841ae960b0cbe376466184b70c6103d601e80a31666137c2d380350da200042fc856306ba03e2051c007007a169c01a86d100020d7c05184df01ea17e42b180f9823a3cdc9588aa104420c5a07ac4df06be00041ff860d01b6087c110960b0cbe05246ab8dd909763eb206dc4070469028e0038035197e101c11a80350c1a1b441af821f043a0bf4060865f1db23b543368d870f62066a01ec6d106ba00d457884010da603f446585a7000247b443180a3203a004c04e8f37015a510494381b506de00f204ed68f1f5a13c4135403d85fa00d411580011e6e31c47ab84c309ce4a1c2a7819b1a2202dc0c09769153900d604e8013000a18541f88db7006a03f4999800101aa036c42c803d01ea2a64334845881eb00f49998db7000218541f8809d0026035406d88551ebe215c3d0803501ea158c30c803881eb1ae40028db70c2a16a49998b3304b2517c1be90db0cda48842d6865d03c611f4242860729ba018201ed3331b6e000430a83f1013a004c06a8005006a03f401e9017025e2cb206dd09107661b5206ac5570e56440204ec0050c2208ec22b803501fa0b5c11384f927e654ac446403d8df21a7436a8857013a22ba01ac00526664bac30a86111b6e083c1f883fd006a1bcc37a86f90d3a004c36a93f301ea215c42e866d013a1ca4a8e8694806b4ccc6db861507e200f406d86d910ae21643da880d01aa004c735826f0d7a54b401a8ade81ab184400283b7116d00d64d08035155100f600085630da2099c99980011b6e1b6430a83f1000a4bac308820f07fa03d442e87ed00de176c06a865f04d200f4340843f0816517206acdb7266600149758611041e18541fe80f50db2215c40683f1002639ac368866d0b7e00f406a82690072198c894847d06b20e5c7b08b08807b4ccc36c8857101a004c73587b5000a035401c912904b23d8401e951481ab1b6442b880d002639ac42f883510aa3d7c42e872910321e8426980d50c32) (q (ReplayFast.packedGroup 6 0x15c07180b10616039c0b3837b038206a4134917d287e1ed4088405780fe168c10086f501c609f402b827f0301015e10085a30dea038c03f827d00ae03540e2827f845211a206ac6f506f60b1406a40578dea1bec3e9870100ae0e94072814905ce0f64089427d8b4e038c100808f048a03041bd805680ff080437a86fb0fa6219c83785a90162059c0738e2106161c04ae890ab00fe09f40b440578dea219c7af870b0d3e015a071c5a304021bd407185af0b5205940e2866710ce41bc0c0837b0e020adc7be83d91c4209f409440e38b52039c33385a30402038c07585a901ce1bd49a1822b02921844141827e80af015c1a2870c82f71bd4114817a851f0894035869a851b08d4094428b8d963172144c2090426087a141c4cf01a90a060b382ef007909be26f81c304de3c4213fc643258107ee0fd937484f719a4089427784ba3502138cdcf166606b40c9426f9e2e15cc6fb426d91e20d7a132d3630251062eadc902b09cd057e06b82251465040603d92eb02be093478484b107c63e0c7d6908909e2040415180fb18aa18420afc22f00f504062789035211217bc2ff8cab0f1e040203dc59f04da099478e82591fb6052c78685ef0bfe352c25883e31f5a32ac790851302be01ec0c58f13026615cc6fd426584ca27ea136cf1904663902135c25b1e31099628c81471a9500b610a80ed05ae087c099802d2e09097e0fc8132800310fc000425d884a000212dc42900010966215800084af10c4000406380c60002032c0650001093e21d8000849b10b400042438866000211fc437000108f63268000847710d400042378ab2000211ac4d3000108ce21c8000845f10f400042298aa20002112c6530001088e2b785d082e315bc0b842218ade4052009c5910025087e2c98012843b1654009421588ae004a109c45f002505ae0b58012842315f4009420f8b9a004a106c5cf0025082627f80128407140400942018b3a004a0ffc599002507ee2cb801283f313e400941e98d9617020f3c1251851041e18a810680fb16b403e41e580fe01ca0a9c0c102a60e0c04741df9c5a1ba472441a1834200020ecc125067634fa0e9c4cb000107360b080e702da0d9c05841118f961872001c0030221038e00180e2801f000c00740b9800602e20e5c0031ff904ae001812a819f000c067413b800604ea0e3c0031ee1070e0018f4c8383000c86141b7800623220dac003129506ce0018298833b000c89e4193800621320c7c0032c71063600196da8313000cb0c418780062d320c0c003175d05be0018be882db000c591416980062b520b3c003173505960018bf682c7000c4cc4161800627ba0aec003140d055e00189a682a7000c595414f80062a1a0a4c003151d05160018adc8253000c572411f80062af2089c00315d503ae0018bb681cf000c5fe40e580062e1206ac003183503060018c0c8163000c5b240a980062aba04ec00315f5023e0018b6e8113000c54f408580062762039c0031395016e0018a44809f000c507403d800629ba01dc00314a900be0018a788047000c4fc40118e32219c7e8906f009d0016aed80128007000c017803a8007016ca9b8023007603f4002822b0006004406085c716da01cc0e28b3325ee00f4122407380b6000c060828310ba1ca4a9b8023007603f4002822b0b8e2d7c8b08b6c80b754dc01d802301fa001411580030022194414188570f42001caf6404d85de2c3201ec2ef036d00ee001803b223e08ac0088d1b0506215c42e87950f421ca40f2804c807700ec011800325d6447c1238dd5052216a4316886308a247b401e836f1eea4a3c02d808f011242e449f80e51aea031c80a886f06a100f600186d1007a1964079403d8006447c148862d048e4bac368893f216e197c6ba82dd016100ee01180030da200ec00f8db71dce21a4042403ba5d600d46db4023807600f403c80228077027400880010caa000c368865900e6183c01d83f100260354054407380e6001411580030152030414188570f42421c0e281130aa61ae4a6740a9800601cc002822b0022194414181e910ae4c5c97b407380061b4432c80110002195401180030c1e18444fb83f1045622dc141801310ae03543d095ed02da01ca03ec5af004901cea58908702510136a5890871521008e01180110ca2000c141885d0e52215c3d087950da2447c434822b03ca5ebc18f402380461ae437980110ca2000c141885d0e52215c3ca80050456171c0f295c9154d008e0088651009a008c0028209045607a2026c0110ca2000c141885d0e52215c3d08795223e08ac0f289a928722b7a011c0030da221a200ec2e905de2aea001d2eb013a1b34af18003000a0074bc596670d6a593c72f92630292446485b814f023d007604e8003060e01cc42b87a1292a0012001c09d00461b44054801d080a07e4107804d045608440018307117601ca001c07d0006168436692eb0d6a051407583eb2d2a06346da80e72eb5053e33d824b28b9051626e86cd026e14e43c3969481d7137497586cd01d65d6c125862f0a1e136a075d2eb1f96197c47f815c81531b4404e802300fa000c2d092eb2bc600440a280a90c2a3d6c5108b99006608a413b814f01d612fc29c8e0f0cba36d40f3847d0bda3d9430140eba5d609dc2d0800102a604dc26d80ea82a736d40f3854b03be) (ReplayFast.packedGroup 6 0x35433682692916070c18385dd106220bc3da8f5f06d61c1c0a89373043e080400f4017807e4bac9d98017010a03b410a865d0cc602d407b80330406042409986b509820a2a042c03f01fa00b40428089011e04445b980e4811300fc07e802d011202443db87bb103e038c2d78099101e3f4401f80fd00460234735409982b611b40604091807e005c07e93b3012205fc04c80231222578c0a94099807e00b4042808901fa13b4922804f02ea0a92048c02d010a022401f80fd0cc609a4900815b004613b4922804e8113021401f80fd005a1104331826901121eec3d3920102b615cc011954b011b0fc430a822b00910226220866304d202140168813106a17742d785730ae248043db8fd1007e03f4024822b0c2a0fc428380c0810b08d40164049a10e044418f40178082005a01fc02d0ba619a4b01866901520c2c024826704560c643cf8f5f027600b40e0827b1baa1afc337803f21ea08542ec8638809319a40a281c1005a174c13d9603051a012410a82d70cc601e61138078809316bc27692452a9611041f88dd50c2900fe03e93e0805b19a40168177007e04a45998669023e02a413d80490f6a1f2c0da90aa809319a4067827b023e02a48be8269048201240da94fe809309ec13482410cd2033c08f81c101524bac0448049027606d44bf822b0c2a05542028a211a050126134866308a2197c33486170d7e124c9ed80e122ca091cb3280df00920b9411587410122327201fc66701fa028c07380d52b7e059c0d4837b04d245f40b387b5010900b601f802d06da4bac046912b01f600e2046c03f005a199c0b780a302c207ec06880b0805b19a4016403f8cd200fc016c1c1028a055c05480d103f200b201fd2eb0132023401f80fb82ba02ee0e2809d8176034407640998cce039c0b780d502c2059cb5687a1010b1f2c14090aa807f4bac045808d0b4200fc0398085009e026430a83f10326333a04cc22b036625fa00bcc21046209d400b403fa7664bac05d80e5030e02647d48663007e00cc72f8c21242234ea01fc03f288a03ea04cd2eb017613b49d98275020205fc01f822b0c2a0fc404c403f807e0272080c27525d602ec9d980f7006603ec1f887d90c2903ee276809981320276af1809c81ef0ff43ec90d0811716849d9821508f619743318275016a022c3eb82090065022e2d0820302d604cc7cd808b113d02ee9d996ad01a21e7c10a906f0cc609a413a920102a202d6144821f040600ca046c0c1048a008c0478189061600bc177908b011a1f2c0ad87b5042a0c44ae8403b84aa00ea051c66702c9025e12d88f31a8102567858df50ae63c12043c24d04d501ee13b8d3e80f307e4a45402b844a00aa028d4451b9900d6012821524d1007e0b7811902c1005e15884850cc5001e00b801f06ba001a013cd6b045e35ba010cd6f003309346af4007802e0064003908927f6070c26f8f191a8a0ed40a5824d010e3c5200cc017003e0d7400b80070032498484493fb0386137c00f8d45076a470c0a381050ebd006600b800721124fec0e184df003e0064306926d06ba0ed4298827c8033008400c86148043001c84493fb002e05940ff85a7003e073200cc0350c86006401083f1002e001c0ff86f521124fec0e18667004e060492882df1861009e01381fe806b005c00381ff0b4e42249fd816102ba009e37a806c8043185400387010b4e1bf49fd801f080e3fec8f39773204e0f4a00cc017000e169c84493fb0386137c00f8094800f00644fb8079000e3ee400b84f12a31001e00c801700f20144278800704fd00660108da1002e008465f81c309be13c400c807900a200d40518f188043008400b8079003e183428c807b004e3cbc08087e304d9009e013835d045e3c5203dc017003e130c0e18c1706be0e5c0c7807b047e3bca010c0790206006600b807900a2006400f84f1000e01047dc802106ba522c09d865901ae183c28c807b017501e692f8078812b0d7c10581cb1c6101e604b8017003e13c403c8cbf206a04841ae80ff291604ec32c809480f3005c03c80350176146430a409780f2005c00f925f0c2a146404b8b3309be070c05a4097802e025a05dc4df038600a205ac35d0051025e00f839706be063c558409581ae01ea03cd25f002e0254bc5812300f2007c07d86150a32025436586ff002e025c0ca9039233e11ac10b812f0ab609ba04bcc2d18ee025600b826680f3006430a8401080e008600f913701f6416c81c8121016a008201ac01f002e0d72010c00726d5006628d86150032014407d85170a3613c49d14019802e145c28d860f0c2a16940ff859f09e219643658d6303d2151c92d8c550ab610740cb80bb044607fc4154017802e1b1c2b3801f09e2006404b846b27423e0c1ff80c920725a1a00cc567001a007c1ab83b8802f1b1c2b3800d003e386432b80950dfe1c3c1d193830c1e184400c8016803f007c2b380210cae14540b9950124da4e0c0904021803e159c00686cf09e25ac437583a30dfa1bfcb4094e52e7e0064010401f806a101c00f86cf00f213c407b832d0c1e2814a6b865903fe28945a1855b063909fe05189f684fb09f477d403580f24bac01a832c84fb09747834265846a32320c0c26502c904460398119011d038e8d5857902b6008a06ac667016101fe01c82c502dd015e02b86670b52)))) (q (q (ReplayFast.packedGroup 6 0x1bc01e80370e220dbc7b980490c9208e41314009800200dc006871100120dbc7b98013006a001c02480390a9e299c53b8a7b099e2ad201ec001006a001c008835500ce28b201bc067000200d40038049007200441aa800d0a9e0cec5168991263e1e9c41a8264806b045c0008011001a1ba42a78611297e183a009c00100220d5400380368023000402c8035007a001c092800d0a9e1c4436385690dda00e4033899103de33fc7d7801300220722009c03d000e0494009804080b300f40038067067500d60338001007a001c0928013001a153c19d8035132e15a454280c503de20c467f85e31f5e010612b80411f06076201ac001001a153c0628059000200342a780c510f200f4003833b26e6079c2b494470cd242f450e8a23130a045401a4059800221e4418803d000e0cec006854f06da15a402c8a8904ca266a02cc001007a001c09280130e2219bc9b48d4d06ea0f3c1e88faf1f1d015e7b7800080230044000800d0bf600f4774401180023dbc00084df002211f402b8f2518b9015e000803d09be0044243947d0305004600880139e4a0002008c01109623d046618cdb00590046000801100261c444d580b701de0f5c05f8614802302b426f803d08fe03b466d817105720042009c0ad09be00f4245928701d200b47ca84b1239e0044009403d800200f40f1805b00ae0164379800d0a9e310c3b1800700ce299a02dc00100ae001c01e81e3001a153c388805b16e2031441897891eea2d9a02dc00100ae00f40f1836f001a153c38886f71ee6019c6218a7080af00f410281c5007a0814000871100ad0166000800d0a9e1c4408b8b250011015e0048001001a153c003807703d600e2027c22109fa508201ec00106de1c441eb804f007a0c1402c84df000200f41b7871107ae013c182805700b30dbc0038f5080af013c01e8067053a38c40a08dbf0002003438893e70c1a014201ec001009e0dbc38883d1000e003401e8fbf189643540ed91c7027100f600080572b7e1c449f38643001a013c26f809f0a62019c14e803c80af0004388836f07a20f5c02782cf000e3c9430a95311f9635d2028c531013d013e3b18000809306b4000404184b6350201fd25b0bd500f60008e511a3e1ba40a08dda807716bc0fc4033846a4f82017c0010d8e16b42d7854d0402330c099402daa26137a015c25d1e750046008810a803f021c00f8f0c804b39cc1308ec88047021c786401f849e3c1a008c25d0129003e1218eca800b01ac96040039dfa09747844001800e00140018111000a000c0008073011e049c0db8050800b000c000819328b5000e001801f000600140db800f2b7e03f408b807e8007003c00295bf0002516c0e28003036e1554a234005802200940078271000a007e08b808e800b007c0db800104aa38840a2812904560b1430a81c72c060fc4a648004803f06dc000802f029e016c710822b00da071c002823502f500460db80010171003e008800f031a0004a2d8186801f0044000800f036e1bec3d48048801f0004008801f0456008c30a83f1024e003c0954023802200040db8023009e01040f24023800206dc37d87a9003e046443688130285005e37d87a9210e480c00b401f811e1bdc06082450022008c000813080230044000801f004b044c07282550291007e0ce80e528b6043c075837100ae06dc37d87d30756078c0d781511ada09a40d44011803e1bcc00080110152051418586fb1f8238843e987bd02360092008c011000200ac047811d084100ae02b8371002200ac1bd8284802300ac00f801100ae05bc058816906f60dc40fa81e30ec21f2c845803c805700041229153030d007e00f803b030d007e00086f300220bac7be837b01621bcc00082eb1efa0dec41b8847051e016a008c01f00024bcc3e591530021009608f812d2ba206443c440118022007c06082451c260512008c01f0002004200fc0fd030e02a417581b70056016a00bc1bd10a21e646e68f6d052a046c16080d301060e3c3df873880231bdc008400f845a058a002c215004a198c16b80790e41000601680010ba631ea000c02d0ba6199c00b816f01ce00042d7800507e2070caa540058cce039c2d78615045602c433381eb210e046c3cf87a71fba204c41a82ab1cd50006333801701ce05bc01f802d0ba619a497580330002185411580d50616421c3cf87a70f5620d40e185dd0bc616c42d9800f1cbe0014af181610112007c0b681f104324dcc02c400f842628d432e86630836106462c4001802e00cc01685d3000201940e1800e80cb07e433380e7005a174c1f283e3043a58a406a815100e205b2007c3f10066005c01f92eb0cce019472f8005001d01960008017007e00cc01685d30c22019406a81f90cce039c32e8133043a16fc10081510c1201c4938816c80cb010426f92110562196c2b68f4680030fc4333801703f200cc073816f005a174c33a866f0cfe1a04120813b04d20354a45803d09be0c1c04285b30e0a0d943db87eb101e0004283806503b902162b68f42806716b400b803f005a174c97586670082083c10680330422084c78187030e2a2e5c042826904e603540668aed01ce022600f800f1e360fc41c18615040e05b2042c0e7225a08ac72f95e301aa421c0b68b7b0f3d00ce0fc85ad0cce005c073816f005a174c32e86630e42) (q (ReplayFast.packedGroup 6 0xb407a80028013038c02b800f0c1a4eec00b80090de603fc01484891376002c0108ed11cf232dc07b801500fa00ca010c00700ae016a00bc0e304b608cc78485bf1299003e02b80d50052039406d80ec8013002402b801701aa024a004c0db006e002401082ef1da209640078ecc801300d400480cb016e00dcb1f823300520264273403580120b6c8ac4009866600dcb1f800919ee0132004c0372c7e002c11c804702060024007c04d1f0a003a004c0370012023c06980350dfa1a24014802d9f0a00b2081c00b008e187c9d740ff853a137c014402d8962330c01640f98466095c77e40f584b2090c77b40ed8466095c12d8efd1f063c2204cc0990151024e11a80288123003408b8004809b08cc014403f809a086a015c099235e040a006c0910052003401f8055012600fc014805501da00ac08440ed805201c401f8055001a1494309928f01fe4dda01fc03f012203e201fc00d007e03b407a800728d2338a076c02901da00340039798807f00a400680550052001c076803e805708ec01541099e66093479340939896024c3084103ac7a1802048c00d000e00a404880a3007d013611b80388013002402640758012062a00ec00900390176004805c800301d400041018012075a07dc0091bc903e670c800081ef002423240f1801207f2077c30d000103b60048e3c81d7002475d40e780121482072c0091b01038e7d9800081c300246c540df8012361a06ec0092189036e378800081ab002448c40d39a620002068ceef000102f600480bc819f002436d40cd80120dda061c009154503060048a92817f0024bcd40b98012399a05ac009273102cea1a80008163002483640a9a5c20002053c009229d028e372800081331c3c00040958dc20002048c6dd0001023e3648000811b1b1c000408b80120912044c0091495021e004898a810b00241cd408180120e5a03fc009041501e600482fc80df002452840658012294a02ac6e9000100d63778000804f0024509402180122ed200cc6e30001004e0048a38801b002400c80131ade0084006860d1a2a009c1308d811a6d009e00080131ade001c0e48037046e0012010c0010026195c6b740198002004c6b781c904863562009c643003200840098d368043008400490951a2a08ec6ac805507c64bac321802922ba009c292819880431a1c6b840138002004c36280210c7618fc16880270a62002485181ba8043002400992eb05fa009c01096730a5203cc84d85312bc603c2009c0091ade008411d8d591b023e0a006c0010392090c12c8d591f06357a002c001006a003401c870f0de600142d186691eee019c50c40058012000403680130e1e0914002866913d603744d040358002003401c856900120004006803900de00d40148e3d0b461c3c70c86eb0c0229dc3218b38806b0024122800900020bbc2d18029044a00d403981e305fa0194b7d406f80120914379806f00d901ceb7f800080e300241ab406f844a4b02036c013132100360048081048a07dc059922d10721f4c745800c80cb1ba47754059ad620002028c6570001012e5a480010dbe496a014c00100a238c402c83b5005224ec0038f6f0096067c032800100b20ed436380291e3208ec07c8efa80cb1b8c38140598002001c7b780591e2a016e11b80810071016600080090a6209f40218d45003e014471881cf1ede59c49cc892918a63b3c00380670c1a26ec09e4051829a051c68f8f151a8a010c028404b8012082c0928e31028e351201ec0010a9e068437481df04ba38aa01bc0370012016c02c803d1512295c46a804b14e20274523405b800200243638059023205dc2818a57007a2a24511819b05fa029c0f08c2680b3266c4cf803d1512016407e8a47058a29c202cc03d1512288c3349588809708a408e81d320063fbc64b403d806e00f4538811d008201ac3338049088211cc400899f10d90126000870f1c32197423d872119ee0c32020c569000100f600085690012000438785a114ae386454680d70082288c0cd82fd0c5a338c01e81e32e425bec30284c32af2361c698853701b500f600480010082288c334819b0e1e386454680d714ae168442783ab0186130c3e5866d0c0200f440c865d0b5a10042208215235629ea020c0090002235452b96ff1336022c0ac8a46807b16842478cc301e900de0038a7a806b0bbc112884e803700e403b82372601005e003801b02ee00e401a803707e254bc08e80fd15ce005c37b81c4802f00245d882eb0df64a8c3e98d9f027e005a01bc01b006a108401c40358cd2199c57380fd17f1006e50480070026006c4bb86690cce2b9c05d8bf880370464a2d81c4800b089433380048027019c00480010026091445f8a2d067607b400d870f14f615a470c8a77001a124a00dc0090002049412281ed003600e41058235010230944708d071a1234d4053815109be1ba4ba68af703a9006e00080091ede3b82009ca7b00120004122801300721c3c2b48e1914ee05e451f4013801209141be832103e64d4c24987c91ebe517c33680010d8e00040258a7680230004004810c801b002457c82448013000401b871106de3dcc009803d006a001c004800d17ce2fac00d8b5e801b000401b800d00221ba43888035000e012401c861104560dbc7b980130cce133c7108b6d0002003400886e906aa) (ReplayFast.packedGroup 5 0x5600a80090016000c0108001003e1bf437f80192fda14c4a5d8315037203ac08080072ad500660108019003d0086028800a80331494001401580d202b4042400f8006153c003812503ce08d401c8077288e1a046a6400b80ce002c001800f235e001ca34853101e24352007c00b000600a412b80150a523bfc2988007006e003c01f4015800600a4127800b0a623e0c05a802e8017017c00180070012008412e825b049a00a403180250282051c0118dbb002a01ec296813500320494aa695691dfe002c25484df037e05dc2318f7901061ce40d282b51fbd008e01180030012137c244847d090e00bc2968137026a010c016825f1a863524b888eb4805f000c86a804b1b8500b6004808f000614b409b804304be013c0d540258046000c004808f007a38dc26f847d090e012c71790d50a5a04dc71a825f0ae6013c6f34021800600842968dbd004a008c9de4025800600a400f809f0096025a010c0092832008478780250cca027a012c00301c238b45a481471a81008600494191e16000c00384ab00422d246a08cad019e03fc00480031692350451091c311e50086003809f1dee008426f8025001655a40a3807a804b000c11d8f0d003206fc06c8007028e09dc092954d02ee118c7bc80830e72069415a82c304f23afa011c00300120744058400b995e097465840098016000c0208009015a44e409c40098016000c298808d003e027c02880430c1a5bd48e181050272031c06481db039e19f400480df1a7a051c71440218006027c073803c803b02cc0038044803720c4a9a868f2459003e00e807f0155002e02b800f0016019c51880ff06120144010860f07e2006a007c057046a00a4073807500ce0172005c057001e002a00ec03b005d002e26f80290066002c16c8ee5293600d2007c057003a003c0118a31150a035c01b806f0cde0a1c43e85050eaa2872007c057003a000c01182350052035403a802500d2094c67b800b005a00647bc80df1302003c764402d80ae0354001802d01e2370a016c01d01ae057c07e800f268100962d4802c804700742d48057000602040238f531dca094c700825126aa02dc06580250062139c20f80c3018208f405280230032068c38181a721a9011e2d480fd0016020403c8e3b1db24eec060901d0c1a5a2c1748ecd04ba3b2a01ac029046a0334870403380d603fc11a846f17e90076003801c80130204004402180a227da00ec06700ae005e092807f067602fc67f40159e02093477b400f803a287c17580648013002c87880af0185000e07180031eba036c004833300050026001824b048d000e05486fd00ae002407c802901b6))) (q (q (ReplayFast.packedGroup 4 0x85200fc6f3003b19a4ac3401b810e3de40444003806e006c039800700da0cec11b831f0f4e204c001401b800e006c07e84df053a024200dc007002e002c19d80bf024a01fc02d8d08802f016400b801b000e022c2aa860f0c220fc411595668037001c00d401183ee15540088b25018a16b40fc875d19ea5ec200bc017000e016400dc60f07e200fa00bc007002e1bcc0fb801b18860074a9a8e8b003203ec03680fd14cd00760fb87d1106a08d42f1401b800e016402d4019ab12031400d401780ce00da00ad4470d461a94981401183ee155404d85de8003028c000400f812a0002005c05500010026038800080074c1c008400180ae00040058009011e000c028800f0a6218fa000c00b00120004007834900a20062007c00b00120924028800b00124bac05980f31b4a0072000c00b002a0144000800b015a00a400f8635001d0056005800100a2037476c8007002d000600a800b0042000400480230682002405080028047002404780030a621902000c00b002a00840288009000220f405c841b01e62eb2010c0210046002400a84b5011e000c27384df015a03c407485a90e06041c03081b11692088410a84948047002c37f80d08043002c028801500160084004808f0696000a010c00b0c6a007a00cc009010a029c12581b92975) (ReplayFast.packedGroup 3 0x4004806d14ce01ac002807309bd00260048037002e045c11b8015018a199c43c805114da526451e4009800e022c0448117046e199c00a4001800e000c11580bd002e000423180fd00da002400d809d0025002600380fd00da08dc092833b000608ac868801700a200dc379800b003a03143e58019001216840158d6104ba096c6ad800d08fa012200ec00701fa01b4008c117046e0052004c995000e231c01c8667017629aa001c007006e1bcc00180170c8600240458a190cd2014a004c0370de6000c0088009217a561a008c01d004d002600b8003006e0024005801f022e0c7c00887a7143a204c11b8049260e)) (q (ReplayFast.packedGroup 1 0x1c00b80510006000401b86f30456003c0058117046e004433480c5004e287c30a87cb10f219bcbcc801921ea35dc50e85ad02fa03ba000c007006e) (ReplayFast.packedGroup 0 0x338007002e00dc00080510006022c50c8a770d7e19bc0c28a3e8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41394 : (runProg 6 (evenMask 217) (s41394,get4 s41394 0) p41394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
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
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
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
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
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
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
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
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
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
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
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
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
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
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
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
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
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
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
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
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h26 h28 h30 h46 h56 h64 h76 h84 h90 h93 h100 h107 h114 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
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
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s41394 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3677,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z798,Z5034,Z798,Z798⟩,⟨(R u114 Z1755 114),Z5766,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2501,Z7370,Z2501,Z2501⟩⟩,⟨⟨Z268,(R Z3903 u84 84),Z268,Z268⟩,⟨Z1080,(R Z5170 u84 84),Z1080,Z1080⟩,⟨Z1954,Z6926,Z1954,Z1954⟩,⟨(R u56 Z2881 56),Z7548,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4375 u93 93) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1232 u120 120),Z5432,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2128 121),Z7073,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3209 126),(R Z7746 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4730 u127 127),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1563,(R Z5579 u93 93),Z1563,Z1563⟩,⟨Z2326,Z7188,Z2326,Z2326⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3741,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R Z5071 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,(R Z6063 u28 28),Z1819,Z1819⟩,⟨Z2635,Z7421,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z306 7),Z4114,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1110,(R Z5221 u127 127),Z1110,Z1110⟩,⟨(R u7 Z1987 7),Z6966,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2941 57),(R Z7595 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4431,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1341,Z5457,Z1341,Z1341⟩,⟨(R Z2186 u122 122),Z7099,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3326,(R Z7766 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z691,Z4927,Z691,Z691⟩,⟨Z1606,Z5610,Z1606,Z1606⟩,⟨(R u126 Z2388 126),Z7216,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z941 u3 3),(R (R Z5107 u84 84) u93 93),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1871,Z6886,Z1871,Z1871⟩,⟨(R Z2665 u113 113),Z7464,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4159 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),(R Z5247 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),Z7011,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3031 57),Z7662,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u12 (R u4 Z551 4) 12),(R (R Z4510 u100 100) u127 127),(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,⟨Z1381,(R (R Z5509 u93 93) u100 100),Z1381,Z1381⟩,⟨(R u107 Z2235 107),(R Z7130 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3378,Z7839,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4967 u93 93) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1644,(R Z5661 u100 100),Z1644,Z1644⟩,⟨(R Z2427 u43 43),(R Z7253 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3609⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),Z3864,(R u12 (R u4 Z158 4) 12),(R u12 (R u4 Z158 4) 12)⟩,⟨(R u4 Z982 4),(R (R Z5133 u84 84) u100 100),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1919,Z6902,Z1919,Z1919⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7497,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z4235,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1183,Z5285,Z1183,Z1183⟩,⟨(R Z2078 u100 100),Z7045,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3106,Z7713,Z3106,Z3106⟩⟩,⟨⟨Z621,Z4583,Z621,Z621⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5534 u93 93),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u12 Z2261 12),Z7154,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3439⟩,⟨⟨Z754,(R Z4994 u100 100),Z754,Z754⟩,⟨(R u1 Z1674 1),(R (R Z5707 u100 100) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7290,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z806 u76 76),(R Z5041 u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1760 u100 100),(R Z5773 u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2505,Z7388,Z2505,Z2505⟩⟩,⟨⟨Z288,Z4071,Z288,Z288⟩,⟨Z1089,(R (R Z5177 u84 84) u127 127),Z1089,Z1089⟩,⟨Z1963,Z6931,Z1963,Z1963⟩,⟨(R u56 Z2888 56),(R Z7578 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4382 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5438,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7078,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z3233 u64 64),(R Z7750 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4907 u84 84) u93 93),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1572,(R Z5588 u100 100),Z1572,Z1572⟩,⟨Z2336,Z7193,Z2336,Z2336⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3754,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z859 u113 113),(R (R Z5090 u84 84) u100 100),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u4 Z1825 4),(R Z6131 u28 28),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2646,(R Z7444 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z314 7),(R Z4122 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1119,(R Z5225 u93 93),Z1119,Z1119⟩,⟨(R u7 Z1995 7),(R Z6982 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),Z7608,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z491 u90 90),Z4451,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1364 u28 28),Z5466,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2220 107),Z7103,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3335,Z7799,Z3335,Z3335⟩⟩,⟨⟨Z696,(R Z4936 u127 127),Z696,Z696⟩,⟨(R (R Z1630 u30 30) u64 64),Z5625,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u126 Z2394 126),Z7223,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z958,(R (R Z5115 u84 84) u100 100),Z958,Z958⟩,⟨(R Z1894 u53 53),Z6890,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u56 Z2673 56),Z7470,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4170 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),(R Z5253 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2038 56),Z7023,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z3048 121),(R Z7688 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z559 12),Z4527,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1388,(R Z5514 u93 93),Z1388,Z1388⟩,⟨(R u107 Z2239 107),(R Z7134 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3385,Z7849,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),(R Z4972 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1651,(R Z5667 u100 100),Z1651,Z1651⟩,⟨(R u107 Z2432 107),Z7265,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3614⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3874,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨Z1023,(R Z5140 u84 84),Z1023,Z1023⟩,⟨Z1930,(R Z6907 u28 28),Z1930,Z1930⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7512 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4319,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u56 Z1195 56),Z5305,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R (R Z2082 u100 100) u120 120),Z7050,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3117,Z7723,Z3117,Z3117⟩⟩,⟨⟨Z632,Z4631,Z632,Z632⟩,⟨(R Z1471 u30 30),(R Z5543 u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u107 Z2274 107),Z7159,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3446⟩,⟨⟨(R u12 Z764 12),(R (R Z5001 u100 100) u127 127),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u65 Z1698 65),Z5715,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2485,Z7303,Z2485,Z2485⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3712,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z810 u76 76),(R (R Z5059 u84 84) u93 93),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1788 u3 3),Z5821,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z7398,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨Z293,Z4082,Z293,Z293⟩,⟨(R Z1100 u30 30),(R Z5208 u93 93),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1973 u118 118),Z6940,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u56 Z2897 56),Z7586,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4414 u93 93),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u57 Z1248 57),(R Z5444 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2166,Z7084,Z2166,Z2166⟩,⟨(R u126 Z3303 126),(R Z7754 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z682,(R Z4911 u84 84),Z682,Z682⟩,⟨Z1584,(R Z5596 u100 100),Z1584,Z1584⟩,⟨(R Z2345 u125 125),Z7198,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3759,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u114 Z897 114),(R Z5095 u84 84),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u4 Z1831 4),(R Z6411 u28 28),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2656,(R Z7448 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4135 u84 84) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1127 u118 118),(R (R Z5234 u93 93) u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2010 71),(R Z6994 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2957 121),Z7623,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4471 u100 100),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1370,Z5486,Z1370,Z1370⟩,⟨(R u107 Z2224 107),Z7114,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3351,Z7809,Z3351,Z3351⟩⟩,⟨⟨Z702,Z4955,Z702,Z702⟩,⟨Z1635,(R Z5637 u127 127),Z1635,Z1635⟩,⟨Z2409,(R Z7238 u28 28),Z2409,Z2409⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z967 u84 84),(R Z5120 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u117 Z1900 117),Z6894,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u56 Z2684 56),Z7481,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4183 u84 84),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u71 Z1165 71),Z5260,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u56 Z2046 56),Z7031,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3071,(R Z7693 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z599,(R Z4550 u127 127),Z599,Z599⟩,⟨Z1392,(R (R Z5521 u93 93) u100 100),Z1392,Z1392⟩,⟨Z2253,Z7141,Z2253,Z2253⟩,Z3422⟩,⟨⟨(R u71 Z739 71),Z4980,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1655,(R Z5682 u100 100),Z1655,Z1655⟩,⟨(R Z2451 u127 127),Z7273,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3878,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1049 u53 53),(R (R Z5147 u84 84) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1940,Z6913,Z1940,Z1940⟩,⟨(R u56 Z2832 56),Z7520,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R Z386 u68 68),Z4330,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u56 Z1201 56),(R Z5420 u93 93),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7055,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z3121 u122 122),(R Z7736 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z649 u93 93),Z4655,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u126 Z1546 126),(R (R Z5550 u93 93) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2306,Z7166,Z2306,Z2306⟩,Z3454⟩,⟨⟨Z773,(R Z5011 u127 127),Z773,Z773⟩,⟨Z1712,Z5730,Z1712,Z1712⟩,⟨Z2490,Z7349,Z2490,Z2490⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R Z5063 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1802 107),Z5845,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2619,Z7412,Z2619,Z2619⟩⟩,⟨⟨Z297,Z4095,Z297,Z297⟩,⟨Z1104,Z5212,Z1104,Z1104⟩,⟨Z1977,Z6955,Z1977,Z1977⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7591 u28 28),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4420 u93 93) u127 127),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5452 u100 100),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2177,Z7092,Z2177,Z2177⟩,⟨Z3319,(R Z7761 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z686,(R Z4919 u84 84),Z686,Z686⟩,⟨(R (R Z1602 u93 93) u127 127),Z5601,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u126 Z2380 126),Z7204,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3764,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z926,(R (R Z5102 u84 84) u93 93),Z926,Z926⟩,⟨(R u4 Z1836 4),(R Z6555 u28 28),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2660 u113 113),(R Z7452 u28 28),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4144 u84 84) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),Z5239,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),(R Z6998 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3019 57),(R Z7633 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4494 u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1376,(R Z5493 u127 127),Z1376,Z1376⟩,⟨(R u107 Z2230 107),Z7124,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3372,Z7824,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z707 7),Z4961,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1640,(R Z5653 u100 100),Z1640,Z1640⟩,⟨(R Z2423 u43 43),(R Z7248 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3594⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3860,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u4 Z973 4),(R (R Z5127 u84 84) u100 100),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1908,Z6898,Z1908,Z1908⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7490,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z4203,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u71 Z1172 71),Z5269,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2052,Z7040,Z2052,Z2052⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7700,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z606,Z4564,Z606,Z606⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5527 u93 93) u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u12 Z2257 12),Z7147,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3428⟩,⟨⟨(R u71 Z746 71),Z4989,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1659,(R Z5691 u100 100),Z1659,Z1659⟩,⟨Z2463,Z7283,Z2463,Z2463⟩,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3882,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1070 u93 93),(R Z5155 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1949 u46 46),Z6920,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2863 117),(R Z7527 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4362,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1222,(R Z5426 u93 93),Z1222,Z1222⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7068,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 Z3181 62),(R Z7742 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z653,Z4702,Z653,Z653⟩,⟨Z1555,(R (R Z5565 u93 93) u127 127),Z1555,Z1555⟩,⟨(R Z2319 u46 46),Z7170,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3469⟩,⟨⟨Z782,Z5019,Z782,Z782⟩,⟨(R Z1735 u50 50),(R Z5737 u127 127),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2497,(R Z7358 u28 28),Z2497,Z2497⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z799,(R Z5035 u127 127),Z799,Z799⟩,⟨Z1756,(R Z5767 u127 127),Z1756,Z1756⟩,⟨Z2502,Z7379,Z2502,Z2502⟩⟩,⟨⟨Z269,(R Z3927 u100 100),Z269,Z269⟩,⟨Z1082,(R (R Z5171 u84 84) u127 127),Z1082,Z1082⟩,⟨Z1955,Z6927,Z1955,Z1955⟩,⟨(R u56 Z2882 56),Z7557,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4378 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5433,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2136,Z7074,Z2136,Z2136⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R Z7747 u28 28),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4731 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1566,(R (R Z5580 u93 93) u127 127),Z1566,Z1566⟩,⟨Z2328,Z7189,Z2328,Z2328⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3750,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R (R Z5072 u84 84) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1820,Z6079,Z1820,Z1820⟩,⟨Z2637,(R Z7434 u28 28),Z2637,Z2637⟩⟩,⟨⟨(R u7 Z308 7),Z4115,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1113,(R Z5222 u93 93),Z1113,Z1113⟩,⟨(R u7 Z1990 7),(R Z6972 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2943 57),(R Z7596 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4432,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1358,Z5462,Z1358,Z1358⟩,⟨(R Z2187 u122 122),Z7100,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3328,Z7769,Z3328,Z3328⟩⟩,⟨⟨Z692,Z4929,Z692,Z692⟩,⟨Z1614,Z5612,Z1614,Z1614⟩,⟨(R u126 Z2390 126),(R Z7217 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3825,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z942 u3 3),(R (R Z5108 u84 84) u93 93),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1873,Z6887,Z1873,Z1873⟩,⟨Z2666,Z7465,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z328 71),(R Z4162 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),(R Z5248 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2030,Z7012,Z2030,Z2030⟩,⟨(R u57 Z3033 57),Z7668,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4511 u100 100) u127 127),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1384,(R Z5510 u93 93),Z1384,Z1384⟩,⟨(R u107 Z2236 107),(R Z7131 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3380,Z7843,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z719 7),(R Z4968 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1646,(R (R Z5662 u100 100) u127 127),Z1646,Z1646⟩,⟨(R u107 Z2428 107),(R Z7255 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3610⟩⟩,⟨⟨⟨(R u12 (R u4 Z159 4) 12),Z3866,(R u12 (R u4 Z159 4) 12),(R u12 (R u4 Z159 4) 12)⟩,⟨Z983,(R (R Z5136 u84 84) u100 100),Z983,Z983⟩,⟨Z1924,Z6903,Z1924,Z1924⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z7499,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z4247,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u56 Z1189 56),Z5290,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R (R Z2079 u100 100) u120 120),Z7046,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3114,Z7714,Z3114,Z3114⟩⟩,⟨⟨Z625,(R Z4586 u127 127),Z625,Z625⟩,⟨Z1461,(R Z5535 u93 93),Z1461,Z1461⟩,⟨(R u12 Z2262 12),Z7155,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3441⟩,⟨⟨Z758,(R Z4995 u100 100),Z758,Z758⟩,⟨(R u65 Z1689 65),Z5709,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7293,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3707,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z807 u76 76),Z5049,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1765,Z5781,Z1765,Z1765⟩,⟨Z2506,Z7390,Z2506,Z2506⟩⟩,⟨⟨Z289,Z4072,Z289,Z289⟩,⟨Z1095,(R Z5185 u84 84),Z1095,Z1095⟩,⟨Z1965,Z6932,Z1965,Z1965⟩,⟨(R u56 Z2890 56),Z7581,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4383 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5441,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7079,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3234 u64 64),(R Z7751 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z679,(R Z4908 u84 84),Z679,Z679⟩,⟨Z1574,(R Z5590 u100 100),Z1574,Z1574⟩,⟨Z2339,Z7194,Z2339,Z2339⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z864,(R Z5091 u84 84),Z864,Z864⟩,⟨(R u4 Z1827 4),Z6155,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2647,(R Z7445 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u7 Z315 7),(R Z4123 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1124 u118 118),(R Z5227 u93 93),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1996 7),Z6988,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),Z7613,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4463,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1365 u28 28),Z5471,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2221 107),Z7104,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3337,Z7800,Z3337,Z3337⟩⟩,⟨⟨Z699,(R Z4952 u93 93),Z699,Z699⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5630,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2396,Z7224,Z2396,Z2396⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z961,(R Z5116 u84 84),Z961,Z961⟩,⟨(R Z1895 u53 53),(R Z6891 u28 28),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2675,Z7472,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z332 71),(R Z4171 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),(R Z5256 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2041,Z7024,Z2041,Z2041⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7689 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u12 (R u4 Z561 4) 12),Z4535,(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,⟨Z1389,(R Z5516 u93 93),Z1389,Z1389⟩,⟨(R u107 Z2240 107),(R Z7135 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3386,Z7851,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z725 7),(R Z4977 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1652,(R Z5670 u100 100),Z1652,Z1652⟩,⟨(R u107 Z2434 107),Z7267,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3615⟩⟩,⟨⟨⟨Z194,Z3875,Z194,Z194⟩,⟨Z1044,(R Z5141 u84 84),Z1044,Z1044⟩,⟨Z1931,Z6910,Z1931,Z1931⟩,⟨(R u62 Z2792 62),Z7515,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4322 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u56 Z1197 56),(R Z5312 u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2083,Z7051,Z2083,Z2083⟩,⟨(R Z3118 u122 122),Z7725,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z638,Z4643,Z638,Z638⟩,⟨(R Z1472 u30 30),(R Z5544 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2280,Z7163,Z2280,Z2280⟩,Z3447⟩,⟨⟨(R u12 Z769 12),Z5002,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u65 Z1700 65),(R Z5716 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2487,(R Z7322 u28 28),Z2487,Z2487⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3713,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,(R Z5060 u84 84),Z811,Z811⟩,⟨(R (R Z1789 u3 3) u43 43),(R Z5822 u127 127),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7400,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩⟩,⟨⟨Z294,Z4083,Z294,Z294⟩,⟨(R Z1101 u30 30),Z5209,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1974 u118 118),Z6942,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7588 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R Z4415 u93 93),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨(R u121 Z1276 121),(R Z5446 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,Z7088,Z2171,Z2171⟩,⟨(R u126 Z3306 126),(R Z7757 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z683,(R Z4913 u84 84),Z683,Z683⟩,⟨Z1585,(R (R Z5597 u100 100) u127 127),Z1585,Z1585⟩,⟨(R Z2346 u125 125),Z7199,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u114 Z909 114),(R Z5097 u84 84),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u4 Z1833 4),(R Z6495 u28 28),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2657,(R Z7449 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z319 71),(R Z4138 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1128 u118 118),(R Z5235 u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2012 71),(R Z6995 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2963 121),Z7625,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R Z4474 u100 100),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨Z1372,(R Z5487 u127 127),Z1372,Z1372⟩,⟨(R u107 Z2225 107),(R Z7118 u28 28),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3352,Z7810,Z3352,Z3352⟩⟩,⟨⟨Z703,Z4956,Z703,Z703⟩,⟨Z1637,Z5645,Z1637,Z1637⟩,⟨Z2411,Z7241,Z2411,Z2411⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z968 u84 84),(R Z5122 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1902,Z6895,Z1902,Z1902⟩,⟨(R u56 Z2685 56),Z7483,(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4187 u84 84) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),Z5261,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u56 Z2047 56),Z7032,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7694 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z602,(R Z4551 u127 127),Z602,Z602⟩,⟨Z1393,(R (R Z5522 u93 93) u100 100),Z1393,Z1393⟩,⟨Z2254,Z7142,Z2254,Z2254⟩,Z3424⟩,⟨⟨(R u71 Z740 71),Z4981,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1656,(R Z5685 u100 100),Z1656,Z1656⟩,⟨Z2454,Z7274,Z2454,Z2454⟩,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3879,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1053 117),(R Z5149 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1945 u46 46),Z6917,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u56 Z2833 56),(R Z7522 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨Z387,Z4342,Z387,Z387⟩,⟨(R u56 Z1202 56),(R Z5421 u93 93),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 Z2115 121),(R Z7058 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7737 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z650 u93 93),Z4667,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5559 u93 93),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2310,Z7167,Z2310,Z2310⟩,Z3455⟩,⟨⟨Z774,Z5013,Z774,Z774⟩,⟨Z1723,(R Z5731 u127 127),Z1723,Z1723⟩,⟨Z2491,(R Z7354 u28 28),Z2491,Z2491⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z828 1),(R Z5065 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u107 Z1805 107),(R Z5852 u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2620,(R Z7413 u28 28),Z2620,Z2620⟩⟩,⟨⟨Z298,Z4096,Z298,Z298⟩,⟨Z1105,Z5214,Z1105,Z1105⟩,⟨(R u7 Z1981 7),(R Z6961 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7592 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u26 Z460 26),(R Z4422 u100 100),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5453 u100 100) u127 127),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2180,Z7096,Z2180,Z2180⟩,⟨Z3320,(R Z7763 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z687,(R (R Z4920 u84 84) u127 127),Z687,Z687⟩,⟨(R (R Z1603 u93 93) u127 127),Z5606,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u126 Z2382 126),Z7208,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3545⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3784,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z932,(R (R (R Z5103 u84 84) u93 93) u100 100),Z932,Z932⟩,⟨(R u4 Z1837 4),Z6675,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2661 u113 113),Z7457,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4150 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),Z5242,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),(R Z7000 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),Z7639,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4495 u100 100),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1377,Z5501,Z1377,Z1377⟩,⟨(R u107 Z2232 107),Z7127,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3373,Z7825,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z710 7),Z4964,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1641,(R Z5655 u100 100),Z1641,Z1641⟩,⟨(R Z2424 u43 43),(R Z7249 u28 28),(R Z2424 u43 43),(R Z2424 u43 43)⟩,Z3595⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3861,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u4 Z976 4),(R (R Z5128 u84 84) u100 100),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1909 117),Z6899,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2761 117),(R Z7491 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4206 u100 100),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u71 Z1174 71),Z5270,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2058,Z7042,Z2058,Z2058⟩,⟨Z3102,Z7701,Z3102,Z3102⟩⟩,⟨⟨Z609,Z4570,Z609,Z609⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5530 u93 93) u100 100),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u12 Z2258 12),Z7148,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3430⟩,⟨⟨(R u71 Z748 71),(R Z4990 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1663 1),(R (R Z5692 u100 100) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2472,Z7285,Z2472,Z2472⟩,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3883,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,(R (R Z5156 u84 84) u127 127),Z1076,Z1076⟩,⟨(R Z1950 u46 46),(R Z6922 u28 28),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2864 117),(R Z7528 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4367 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1229 u84 84),(R Z5429 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7069,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z7743 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨Z654,Z4703,Z654,Z654⟩,⟨Z1557,(R Z5567 u93 93),Z1557,Z1557⟩,⟨(R Z2320 u46 46),Z7173,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3472⟩,⟨⟨Z787,(R Z5020 u127 127),Z787,Z787⟩,⟨Z1743,Z5745,Z1743,Z1743⟩,⟨Z2498,(R Z7360 u28 28),Z2498,Z2498⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z800,Z5037,Z800,Z800⟩,⟨(R u114 Z1757 114),Z5769,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2503,Z7383,Z2503,Z2503⟩⟩,⟨⟨Z270,Z4055,Z270,Z270⟩,⟨Z1083,(R Z5173 u84 84),Z1083,Z1083⟩,⟨Z1957,Z6928,Z1957,Z1957⟩,⟨(R u56 Z2884 56),Z7561,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4379 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5435,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2151,Z7075,Z2151,Z2151⟩,⟨Z3231,(R Z7748 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4904 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1568,(R (R Z5586 u93 93) u127 127),Z1568,Z1568⟩,⟨Z2332,Z7191,Z2332,Z2332⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3752,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R (R Z5088 u84 84) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1822 4),Z6111,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2644,Z7440,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z309 7),Z4116,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1114,(R (R Z5223 u93 93) u100 100),Z1114,Z1114⟩,⟨(R u7 Z1992 7),Z6976,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2944 57),Z7605,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4439,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1360,(R Z5463 u127 127),Z1360,Z1360⟩,⟨(R u107 Z2217 107),Z7101,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3331,Z7787,Z3331,Z3331⟩⟩,⟨⟨Z693,Z4930,Z693,Z693⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5615,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2391 126),Z7220,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3826,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z943 u3 3),(R (R Z5113 u84 84) u93 93),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1876,Z6888,Z1876,Z1876⟩,⟨(R u56 Z2671 56),Z7466,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4163 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),(R Z5250 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2033 56),Z7017,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u121 Z3046 121),Z7674,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 (R u4 Z555 4) 12),Z4515,(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,⟨Z1385,(R Z5511 u93 93),Z1385,Z1385⟩,⟨(R u107 Z2237 107),(R Z7132 u28 28),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3382,Z7844,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z720 7),(R Z4969 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1649,(R Z5664 u100 100),Z1649,Z1649⟩,⟨Z2429,Z7258,Z2429,Z2429⟩,Z3611⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3868,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u4 Z986 4),(R (R (R Z5137 u84 84) u100 100) u127 127),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1925,Z6905,Z1925,Z1925⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),(R Z7502 u28 28),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4251 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u56 Z1191 56),Z5296,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2080 u120 120),Z7048,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3115,Z7715,Z3115,Z3115⟩⟩,⟨⟨Z626,(R Z4587 u127 127),Z626,Z626⟩,⟨(R Z1469 u30 30),(R Z5540 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2269 107),Z7156,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3443⟩,⟨⟨(R u12 Z759 12),(R Z4997 u100 100),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u65 Z1692 65),Z5710,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2482,Z7294,Z2482,Z2482⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z808,(R Z5050 u127 127),Z808,Z808⟩,⟨Z1771,(R Z5788 u127 127),Z1771,Z1771⟩,⟨(R u114 Z2602 114),Z7391,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨Z290,(R Z4074 u100 100),Z290,Z290⟩,⟨(R Z1098 u30 30),(R (R Z5186 u84 84) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1968,Z6933,Z1968,Z1968⟩,⟨(R u56 Z2891 56),Z7583,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨Z436,(R Z4391 u93 93),Z436,Z436⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5442 u127 127),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7080,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z3235 u64 64),(R Z7752 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z680,(R (R Z4909 u84 84) u100 100),Z680,Z680⟩,⟨Z1578,(R Z5591 u100 100),Z1578,Z1578⟩,⟨(R Z2342 u125 125),Z7195,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3757,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z875 26),(R Z5092 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u4 Z1828 4),Z6359,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2648,(R Z7446 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R u7 Z316 7),(R Z4130 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1125 u118 118),(R Z5228 u93 93),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1997 7),(R Z6992 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7614,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z493,(R Z4467 u127 127),Z493,Z493⟩,⟨Z1368,(R Z5472 u127 127),Z1368,Z1368⟩,⟨(R u107 Z2222 107),Z7105,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3339,Z7804,Z3339,Z3339⟩⟩,⟨⟨Z700,Z4953,Z700,Z700⟩,⟨Z1633,(R Z5631 u127 127),Z1633,Z1633⟩,⟨Z2401,Z7227,Z2401,Z2401⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3831,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z964 u84 84),(R Z5117 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1897 u53 53),Z6892,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2676,Z7475,Z2676,Z2676⟩⟩,⟨⟨(R u71 Z333 71),(R Z4172 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1161 71),(R (R Z5257 u100 100) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 Z2042 56),Z7026,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z3059 121),(R Z7690 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 (R u4 Z564 4) 12),Z4546,(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,⟨Z1390,(R Z5519 u93 93),Z1390,Z1390⟩,⟨(R u107 Z2241 107),(R Z7136 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3388⟩,⟨⟨(R u71 Z733 71),(R (R Z4978 u93 93) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1653,(R (R Z5671 u100 100) u127 127),Z1653,Z1653⟩,⟨(R u107 Z2438 107),Z7268,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3876,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1046 u53 53),(R Z5143 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1934,Z6911,Z1934,Z1934⟩,⟨Z2825,Z7517,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z369 71),(R Z4323 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u56 Z1198 56),(R Z5418 u93 93),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u57 Z2089 57),Z7053,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3119 u122 122),Z7727,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4647 u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u126 Z1541 126),(R Z5546 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2294 u76 76) u100 100),Z7164,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3451⟩,⟨⟨(R u12 Z770 12),Z5004,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u65 Z1703 65),Z5725,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2488,Z7338,Z2488,Z2488⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3715,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u1 Z814 1),(R (R Z5061 u84 84) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1790 u3 3) u43 43),Z5830,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R Z7401 u28 28),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨Z295,Z4091,Z295,Z295⟩,⟨(R Z1102 u30 30),(R Z5210 u100 100),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1975 u118 118),(R Z6949 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7589 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4418 u93 93) u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u121 Z1277 121),(R Z5447 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2173,Z7090,Z2173,Z2173⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7759 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z684,(R Z4914 u84 84),Z684,Z684⟩,⟨(R Z1600 u93 93),Z5598,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2347 u125 125),Z7200,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3528⟩⟩,⟨⟨⟨Z35,Z3762,Z35,Z35⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5100 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u4 Z1834 4),(R Z6535 u28 28),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2658,(R Z7450 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z320 71),(R Z4139 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,Z5236,Z1129,Z1129⟩,⟨(R u71 Z2013 71),(R Z6996 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z7627,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4482 u100 100),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1373,Z5489,Z1373,Z1373⟩,⟨(R u107 Z2226 107),Z7121,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3353,Z7812,Z3353,Z3353⟩⟩,⟨⟨Z704,Z4958,Z704,Z704⟩,⟨Z1638,(R Z5646 u127 127),Z1638,Z1638⟩,⟨Z2415,Z7243,Z2415,Z2415⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z969,(R Z5125 u84 84),Z969,Z969⟩,⟨(R u117 Z1903 117),Z6896,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2686,Z7484,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4188 u84 84) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),Z5266,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2048,Z7038,Z2048,Z2048⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7695 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z603,Z4559,Z603,Z603⟩,⟨Z1427,(R (R Z5524 u93 93) u100 100),Z1427,Z1427⟩,⟨(R u12 Z2255 12),Z7143,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3425⟩,⟨⟨(R u71 Z742 71),Z4983,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1657,(R (R Z5686 u100 100) u127 127),Z1657,Z1657⟩,⟨Z2459,Z7275,Z2459,Z2459⟩,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3880,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1056 117),(R Z5150 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1946 u46 46),Z6918,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u56 Z2834 56),(R Z7524 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u1 Z389 1),Z4343,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1203,(R Z5423 u93 93),Z1203,Z1203⟩,⟨(R u121 Z2117 121),Z7061,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7740 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4671 u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1553,(R Z5561 u93 93),Z1553,Z1553⟩,⟨(R Z2316 u46 46),Z7168,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3456⟩,⟨⟨(R u12 Z775 12),Z5014,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1725,Z5733,Z1725,Z1725⟩,⟨Z2493,(R Z7355 u28 28),Z2493,Z2493⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R Z5066 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1808 107),(R Z5868 u127 127),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2623,Z7418,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z302 7),Z4103,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1107,Z5215,Z1107,Z1107⟩,⟨(R u7 Z1984 7),Z6962,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2938 57),(R Z7593 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z473,(R Z4424 u100 100),Z473,Z473⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5454,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2183 u122 122),(R Z7097 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3322,(R Z7764 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z689,(R Z4925 u100 100),Z689,Z689⟩,⟨(R Z1604 u127 127),(R Z5607 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2384 126),Z7210,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3546⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3787,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z938 u3 3),(R (R Z5104 u84 84) u93 93),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u4 Z1838 4),Z6884,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2662 u113 113),Z7461,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4151 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),Z5245,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),Z7003,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3022 57),(R Z7644 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 (R u4 Z548 4) 12),(R Z4496 u100 100),(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,⟨Z1378,(R Z5502 u127 127),Z1378,Z1378⟩,⟨(R u107 Z2233 107),(R Z7128 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3375,Z7827,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z713 7),(R Z4965 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1642,(R Z5656 u100 100),Z1642,Z1642⟩,⟨Z2425,(R Z7250 u28 28),Z2425,Z2425⟩,Z3596⟩⟩,⟨⟨⟨(R u12 (R u4 Z155 4) 12),Z3862,(R u12 (R u4 Z155 4) 12),(R u12 (R u4 Z155 4) 12)⟩,⟨Z977,(R (R Z5130 u84 84) u100 100),Z977,Z977⟩,⟨(R u117 Z1911 117),Z6900,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z7494,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z4215,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u71 Z1175 71),Z5275,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2071,(R Z7043 u28 28),Z2071,Z2071⟩,⟨Z3104,Z7703,Z3104,Z3104⟩⟩,⟨⟨Z615,Z4571,Z615,Z615⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5531 u93 93) u100 100) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2259,Z7152,Z2259,Z2259⟩,Z3433⟩,⟨⟨(R u71 Z749 71),(R Z4991 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1666 1),(R Z5700 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7287,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3641⟩⟩,⟨⟨⟨Z247,Z3885,Z247,Z247⟩,⟨Z1077,(R Z5165 u84 84),Z1077,Z1077⟩,⟨Z1951,Z6923,Z1951,Z1951⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7530 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4371 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5430 u93 93) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7071,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3202 126),(R Z7744 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z657,Z4704,Z657,Z657⟩,⟨Z1560,(R Z5570 u93 93),Z1560,Z1560⟩,⟨Z2323,Z7181,Z2323,Z2323⟩,Z3489⟩,⟨⟨Z788,Z5029,Z788,Z788⟩,⟨(R u114 Z1744 114),(R Z5752 u127 127),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2499,Z7365,Z2499,Z2499⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z805 u76 76),Z5040,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u114 Z1758 114),Z5772,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2504,Z7384,Z2504,Z2504⟩⟩,⟨⟨Z287,(R Z4067 u93 93),Z287,Z287⟩,⟨Z1088,(R Z5176 u84 84),Z1088,Z1088⟩,⟨Z1961,Z6929,Z1961,Z1961⟩,⟨(R u56 Z2885 56),(R Z7568 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4380 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,Z5436,Z1235,Z1235⟩,⟨(R (R Z2157 u46 46) u58 58),Z7077,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3232 u64 64),(R Z7749 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4906 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1571,(R Z5587 u100 100),Z1571,Z1571⟩,⟨Z2334,(R Z7192 u28 28),Z2334,Z2334⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3753,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R Z5089 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1824,Z6127,Z1824,Z1824⟩,⟨Z2645,Z7442,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z310 7),(R Z4119 u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1116,(R Z5224 u93 93),Z1116,Z1116⟩,⟨(R u7 Z1993 7),Z6978,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),Z7607,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4443,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1363 u28 28),Z5465,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2219 107),Z7102,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3333,Z7798,Z3333,Z3333⟩⟩,⟨⟨Z695,Z4935,Z695,Z695⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5616 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2393 126),Z7222,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3827,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z954,(R (R (R Z5114 u84 84) u93 93) u127 127),Z954,Z954⟩,⟨Z1893,Z6889,Z1893,Z1893⟩,⟨(R u56 Z2672 56),Z7469,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4164 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),(R Z5251 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2036 56),Z7022,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7683,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u12 (R u4 Z557 4) 12),Z4523,(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,⟨Z1386,(R Z5513 u93 93),Z1386,Z1386⟩,⟨(R u107 Z2238 107),(R Z7133 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3384,Z7845,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z722 7),(R Z4971 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1650,(R Z5665 u100 100),Z1650,Z1650⟩,⟨Z2431,Z7261,Z2431,Z2431⟩,Z3613⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),Z3873,(R u12 (R u4 Z161 4) 12),(R u12 (R u4 Z161 4) 12)⟩,⟨(R u4 Z989 4),(R Z5138 u84 84),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1928,Z6906,Z1928,Z1928⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7508,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4315 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1193,(R Z5297 u127 127),Z1193,Z1193⟩,⟨(R (R Z2081 u100 100) u120 120),Z7049,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3116,Z7719,Z3116,Z3116⟩⟩,⟨⟨Z629,Z4623,Z629,Z629⟩,⟨(R Z1470 u30 30),(R (R Z5541 u93 93) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2271 107),Z7158,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3445⟩,⟨⟨Z762,(R Z5000 u100 100),Z762,Z762⟩,⟨(R u65 Z1694 65),Z5712,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2484,(R Z7297 u28 28),Z2484,Z2484⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z809 u76 76),(R Z5056 u127 127),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R Z1787 u3 3) u43 43),Z5818,(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z7394,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨Z291,Z4079,Z291,Z291⟩,⟨Z1099,(R (R Z5192 u84 84) u127 127),Z1099,Z1099⟩,⟨(R Z1971 u118 118),(R Z6936 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u56 Z2894 56),Z7584,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨Z440,(R Z4403 u93 93),Z440,Z440⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5443 u100 100),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2164,Z7082,Z2164,Z2164⟩,⟨(R u126 Z3302 126),(R Z7753 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z681,(R Z4910 u84 84),Z681,Z681⟩,⟨Z1579,(R Z5593 u100 100),Z1579,Z1579⟩,⟨(R Z2344 u125 125),Z7197,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z887 u50 50),(R Z5094 u84 84),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1829,(R Z6363 u28 28),Z1829,Z1829⟩,⟨Z2649,(R Z7447 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4131 u84 84),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R Z1126 u118 118),(R Z5233 u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2007 71),(R Z6993 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2956 121),Z7616,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4470 u100 100),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1369,Z5481,Z1369,Z1369⟩,⟨(R u107 Z2223 107),(R Z7108 u28 28),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3341,Z7808,Z3341,Z3341⟩⟩,⟨⟨Z701,(R Z4954 u100 100),Z701,Z701⟩,⟨Z1634,Z5636,Z1634,Z1634⟩,⟨Z2404,Z7231,Z2404,Z2404⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3832,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z966 u84 84),(R Z5119 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1899,Z6893,Z1899,Z1899⟩,⟨(R u56 Z2683 56),Z7479,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z334,(R Z4182 u84 84),Z334,Z334⟩,⟨(R u71 Z1163 71),Z5258,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u56 Z2044 56),Z7027,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7692 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4547,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1391,(R (R Z5520 u93 93) u127 127),Z1391,Z1391⟩,⟨Z2242,Z7138,Z2242,Z2242⟩,Z3390⟩,⟨⟨(R u71 Z736 71),(R Z4979 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1654,(R Z5680 u100 100),Z1654,Z1654⟩,⟨(R u107 Z2440 107),Z7272,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3617⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3877,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1047 u53 53),(R Z5146 u84 84),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1937,Z6912,Z1937,Z1937⟩,⟨(R u56 Z2830 56),Z7518,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4324 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u56 Z1200 56),(R (R Z5419 u93 93) u100 100),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u57 Z2100 57),Z7054,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3120 u122 122),(R Z7734 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z647,Z4654,Z647,Z647⟩,⟨(R u126 Z1542 126),(R Z5549 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2295,Z7165,Z2295,Z2295⟩,Z3452⟩,⟨⟨(R u12 Z771 12),Z5010,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1706 u113 113),Z5727,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2489,Z7348,Z2489,Z2489⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R Z5062 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z5837 u127 127),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2613,Z7407,Z2613,Z2613⟩⟩,⟨⟨Z296,Z4092,Z296,Z296⟩,⟨Z1103,Z5211,Z1103,Z1103⟩,⟨(R Z1976 u118 118),Z6954,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7590 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R (R Z4419 u93 93) u127 127),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5449 u100 100),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2175,Z7091,Z2175,Z2175⟩,⟨Z3318,(R Z7760 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z685,(R Z4916 u84 84),Z685,Z685⟩,⟨(R (R Z1601 u93 93) u127 127),Z5600,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u126 Z2377 126),Z7203,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3530⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3763,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z917,(R (R Z5101 u84 84) u127 127),Z917,Z917⟩,⟨Z1835,(R Z6551 u28 28),Z1835,Z1835⟩,⟨Z2659,(R Z7451 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4142 u84 84) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),Z5237,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),(R Z6997 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,Z7628,Z3018,Z3018⟩⟩,⟨⟨(R u107 Z538 107),(R Z4486 u100 100),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1375,Z5492,Z1375,Z1375⟩,⟨(R u107 Z2228 107),Z7123,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3359,Z7823,Z3359,Z3359⟩⟩,⟨⟨Z705,Z4959,Z705,Z705⟩,⟨Z1639,(R Z5652 u127 127),Z1639,Z1639⟩,⟨Z2417,Z7244,Z2417,Z2417⟩,Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3859,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z971,(R (R Z5126 u84 84) u127 127),Z971,Z971⟩,⟨(R u117 Z1905 117),Z6897,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u114 Z2694 114),Z7485,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4199 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),(R Z5267 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 Z2050 56),Z7039,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7696 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z605,Z4562,Z605,Z605⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5525 u93 93) u100 100),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2256,Z7145,Z2256,Z2256⟩,Z3427⟩,⟨⟨(R u71 Z745 71),Z4984,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1658,(R Z5688 u100 100),Z1658,Z1658⟩,⟨Z2461,Z7276,Z2461,Z2461⟩,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3881,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1062 117),(R Z5152 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1948 u46 46),Z6919,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2851 u53 53),(R Z7526 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4350,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1210,(R Z5424 u93 93),Z1210,Z1210⟩,⟨(R u121 Z2119 121),Z7064,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7741 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z652,(R Z4672 u127 127),Z652,Z652⟩,⟨Z1554,(R Z5564 u93 93),Z1554,Z1554⟩,⟨(R Z2318 u46 46),Z7169,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3458⟩,⟨⟨(R u12 Z777 12),Z5016,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1734,Z5736,Z1734,Z1734⟩,⟨Z2495,(R Z7357 u28 28),Z2495,Z2495⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R Z5068 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1814 u100 100),Z6031,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2632,Z7419,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z304 7),Z4104,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1108,Z5220,Z1108,Z1108⟩,⟨(R u7 Z1986 7),Z6965,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2940 57),(R Z7594 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z484,Z4427,Z484,Z484⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5456,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2185 u122 122),Z7098,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3325,(R Z7765 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z690,Z4926,Z690,Z690⟩,⟨(R (R Z1605 u93 93) u127 127),Z5609,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 Z2386 126),Z7211,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3789,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z940 u3 3),(R (R Z5105 u84 84) u93 93),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1839,Z6885,Z1839,Z1839⟩,⟨(R Z2663 u113 113),Z7463,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4152 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),(R Z5246 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),Z7005,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3029 57),(R Z7645 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4506 u100 100),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1379,(R Z5508 u127 127),Z1379,Z1379⟩,⟨(R u107 Z2234 107),(R Z7129 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3376,Z7833,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z714 7),(R Z4966 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1643,(R Z5658 u100 100),Z1643,Z1643⟩,⟨(R Z2426 u43 43),(R Z7252 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3606⟩⟩,⟨⟨⟨(R u12 (R u4 Z156 4) 12),Z3863,(R u12 (R u4 Z156 4) 12),(R u12 (R u4 Z156 4) 12)⟩,⟨(R u4 Z980 4),(R (R Z5131 u84 84) u100 100),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1914 117),Z6901,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z7496,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z4227,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,(R Z5276 u127 127),Z1182,Z1182⟩,⟨(R (R Z2077 u100 100) u120 120),Z7044,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3105,Z7707,Z3105,Z3105⟩⟩,⟨⟨Z620,Z4582,Z620,Z620⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5532 u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u12 Z2260 12),Z7153,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3437⟩,⟨⟨(R u71 Z751 71),(R Z4992 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1672 1),(R (R Z5701 u100 100) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7288,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3642⟩⟩,⟨⟨⟨Z267,Z3886,Z267,Z267⟩,⟨Z1079,(R Z5167 u84 84),Z1079,Z1079⟩,⟨Z1952,Z6925,Z1952,Z1952⟩,⟨(R u56 Z2879 56),Z7547,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4374 u93 93) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5431 u100 100),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2126 121),(R Z7072 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3203 126),(R Z7745 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z663,(R Z4707 u127 127),Z663,Z663⟩,⟨Z1562,(R (R Z5571 u93 93) u127 127),Z1562,Z1562⟩,⟨Z2325,Z7184,Z2325,Z2325⟩,Z3491⟩,⟨⟨Z794,Z5031,Z794,Z794⟩,⟨(R u114 Z1746 114),Z5761,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2500,Z7366,Z2500,Z2500⟩,Z3675⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41394 ok41394)
