import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s36251 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 936856480538820676) (lf 57349)) (node (lf 8191210140627843104918) (lf 1035937872303685643) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13356277955) (lf 1117015860944076896) (lf 13356277955) (lf 13356277955)) (node (lf 14967070927) (lf 8560081960708442816524) (lf 14967070927) (lf 14967070927))) (node (node (lf 1269899) (lf 3490125) (lf 1269899) (lf 1269899)) (node (lf 26940786663461) (lf 7379517370382741323804) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455614661) (lf 127555697811560) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266164902) (lf 8781559987581718446100) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14027071633) (lf 3391869) (lf 14027071633) (lf 14027071633)) (node (lf 12819243183) (lf 123152013983784) (lf 12819243183) (lf 12819243183)) (node (lf 5436465223) (lf 747685508200841248) (lf 5436465223) (lf 5436465223)) (node (lf 7047094321) (lf 8560226083593100328986) (lf 7047094321) (lf 7047094321))) (node (node (lf 85231410240267290920763402) (lf 1116987273641295883) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576050203) (lf 9150422830154240180278) (lf 34638576050203) (lf 34638576050203)) (node (lf 1098999269653364932) (lf 5534689831825006821388) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7449862207) (lf 8781559997477323096102) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 1335429) (lf 3506477) (lf 8781695128555888640080) (lf 1335429)) (node (lf 10805813393) (lf 981901276328181844) (lf 10805813393) (lf 10805813393)) (node (lf 55531042054213) (lf 134704134160464) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345490593) (lf 8191264172823892541452) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 112710479093893) (lf 3342681) (lf 112710479093893) (lf 112710479093893)) (node (lf 102815948431523) (lf 9150566931048665137180) (lf 102815948431523) (lf 102815948431523)) (node (lf 50033081294923) (lf 1103512766159634536) (lf 50033081294923) (lf 50033081294923)) (node (lf 57731139051561) (lf 909828289865531414) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 14161240211) (lf 85771235426332) (lf 14161240211) (lf 14161240211)) (node (lf 97318457409680) (lf 9150422824656682041388) (lf 97318457409680) (lf 97318457409680)) (node (lf 14966972615) (lf 1071946880395362340) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 7453376406470775062560) (lf 2023651) (lf 2023651))) (node (node (lf 8043618171440365453450) (lf 123151745187851) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 855786745484361882) (lf 9150620988537844842550) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526963769429) (lf 8781316788803793485836) (lf 66526963769429) (lf 66526963769429)) (node (lf 3350935) (lf 8781559999676346351658) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 4630618117) (lf 4630618117)) (node (lf 12013854883) (lf 1117012562409111563) (lf 12013854883) (lf 12013854883)) (node (lf 918844288368394372) (lf 1103489670777962516) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 59930162520101) (lf 7010456383720266088468) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 647215) (lf 3514795) (lf 647215) (lf 647215)) (node (lf 11068262641749675245580) (lf 100059182432296) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535388921925) (lf 792714907404861460) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040878251) (lf 7231844337501482516506) (lf 16040878251) (lf 16040878251))) (node (node (lf 954848892909928580) (lf 3489988619) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11363716796102272647188) (lf 1116987273641754668) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123709085556937) (lf 855780695350951984) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147495) (lf 7453250307880231714852) (lf 8121147495) (lf 8121147495))) (node (node (lf 88521223348365) (lf 918834388870463542) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819292319) (lf 1116994970223149114) (lf 12819292319) (lf 12819292319)) (node (lf 122610379350227) (lf 7674539165976971395084) (lf 122610379350227) (lf 122610379350227)) (node (lf 3293455) (lf 909831590682116158) (lf 3293455) (lf 3293455)))) (node (node (node (lf 319495) (lf 3260741) (lf 319495) (lf 319495)) (node (lf 11074289796) (lf 1117019160754192486) (lf 11074289796) (lf 11074289796)) (node (lf 15503794375) (lf 1103509462792863776) (lf 15503794375) (lf 15503794375)) (node (lf 131407277777123) (lf 828753600833699860) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 7600842271574581133446) (lf 3482023) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8707709976289488486540) (lf 918844280247222312) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793849485) (lf 909809597228335126) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941677) (lf 828755800259641370) (lf 1941677) (lf 1941677))) (node (node (lf 12416458903) (lf 136347495235595) (lf 12416458903) (lf 12416458903)) (node (lf 135802102669479) (lf 1117002666804314164) (lf 135802102669479) (lf 135802102669479)) (node (lf 14698586323) (lf 107761267048516) (lf 14698586323) (lf 14698586323)) (node (lf 1153058410315284712) (lf 765703202024013862) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 2080595991) (lf 981886982677020730) (lf 2080595991) (lf 2080595991)) (node (lf 12416589985) (lf 981896875664425036) (lf 12416589985) (lf 12416589985)) (node (lf 14832853149) (lf 7010501415318493364236) (lf 14832853149) (lf 14832853149)) (node (lf 3277083) (lf 1044949475108126800) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 155655) (lf 3309863) (lf 909835982286176326) (lf 155655)) (node (lf 1297089471455674396) (lf 981896878281670732) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 13624729795) (lf 134700241846294) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018385) (lf 936849886958714892) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 42334217707533) (lf 3244369) (lf 42334217707533) (lf 42334217707533)) (node (lf 10920940892388331929636) (lf 837755299309240348) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 114912455614601) (lf 1103509464806129726) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500755045) (lf 8781695095570539806740) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1543675923) (lf 3506557) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 136347495727144) (lf 16040452267) (lf 16040452267)) (node (lf 6375989323) (lf 891800696276959264) (lf 6375989323) (lf 6375989323)) (node (lf 1657384043480219696) (lf 7453223284083444187168) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 85232590957989897410068490) (lf 102263909990452) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11584834533905444192282) (lf 9150485880549023481910) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1098999269653250196) (lf 6124985642184786214924) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 210014103650366) (lf 8560081977201117233194) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 1335431) (lf 3260721) (lf 1335431) (lf 1335431)) (node (lf 15100813457) (lf 116554944118795) (lf 15100813457) (lf 15100813457)) (node (lf 97926681115941660810297348) (lf 666609718516678668) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9445746397716005126304) (lf 1044912086343942156) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 7526974222789667537028) (lf 3473755) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745452195) (lf 1035913683048103964) (lf 11745452195) (lf 11745452195)) (node (lf 12175256455500754599946) (lf 720652915320291340) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66527500509225) (lf 7453340372176197894166) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 46731190509587) (lf 837755301926486044) (lf 46731190509587) (lf 46731190509587)) (node (lf 3557187619) (lf 9150485875051465343020) (lf 3557187619) (lf 3557187619)) (node (lf 44535523156041) (lf 882796795557085222) (lf 44535523156041) (lf 44535523156041)) (node (lf 1859763) (lf 8781559994178788212768) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236557) (lf 6711312395) (lf 18143888236557) (lf 18143888236557)) (node (lf 1548461) (lf 9150485882748046737466) (lf 1548461) (lf 1548461)) (node (lf 1549304248956297300) (lf 7453160222693544607756) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3547567) (lf 936849889374634032) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3506491) (lf 9463472261) (lf 9463472261)) (node (lf 8338730055520019054755) (lf 123154631262304) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 1103472078725873686) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280612) (lf 693635712381304852) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1302673) (lf 3457381) (lf 1302673) (lf 1302673)) (node (lf 11068532859376786243596) (lf 136347495333928) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 44535388872717) (lf 936830095480979476) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857723248810) (lf 720660608680460314) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1252030384766599174) (lf 112159514787880) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 30239992635415) (lf 954863182198259764) (lf 30239992635415) (lf 30239992635415)) (node (lf 1008921229322191048) (lf 96766150770736) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7986798647) (lf 7010555471708161441828) (lf 7986798647) (lf 7986798647))) (node (node (lf 121506572181645) (lf 1008906381418037302) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819341497) (lf 8265096218100487585864) (lf 12819341497) (lf 12819341497)) (node (lf 122610245066955) (lf 6272613637970259607564) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227925) (lf 936856486981271620) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1368199) (lf 3227975) (lf 1368199) (lf 1368199)) (node (lf 56628540153895) (lf 1008892084880736284) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486430125394151096454) (lf 1103509463061299236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777063) (lf 8560054943508725055508) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5435957261) (lf 3424627) (lf 5435957261) (lf 5435957261)) (node (lf 3288719403) (lf 1035937872303685672) (lf 3288719403) (lf 3288719403)) (node (lf 121510062301325) (lf 738675010411200538) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449927759) (lf 792718202718519322) (lf 7449927759) (lf 7449927759))) (node (node (lf 12416360585) (lf 819749699509993516) (lf 12416360585) (lf 12416360585)) (node (lf 135802505322663) (lf 116554944118836) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728707) (lf 108860778676294) (lf 1728707) (lf 1728707)) (node (lf 25502318700) (lf 882806693175001126) (lf 25502318700) (lf 25502318700))) (node (node (lf 6375596055) (lf 1035930177937129530) (lf 6375596055) (lf 6375596055)) (node (lf 855787295642878112) (lf 1117004865827799116) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 14832804045) (lf 6272640659568023879692) (lf 14832804045) (lf 14832804045)) (node (lf 3391773) (lf 1071984267011932264) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548875) (lf 3195179) (lf 1044943972181147718) (lf 548875)) (node (lf 10805829789) (lf 112156897542155) (lf 10805829789) (lf 10805829789)) (node (lf 8338874188302428700867) (lf 134701315588134) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457315920) (lf 7453340366678639755276) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 81000833945388945089052676) (lf 3391829) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 32438613270563) (lf 900805694092541980) (lf 32438613270563) (lf 32438613270563)) (node (lf 128106595131529) (lf 1103509465343000646) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274569) (lf 7453178242589612261398) (lf 7047274569) (lf 7047274569))) (node (node (lf 10134659219) (lf 3408255) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 954857684640104492) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449862223) (lf 765702105733611556) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 7453250305681208459296) (lf 811091) (lf 811091))) (node (node (lf 120407060603027) (lf 112155286732811) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911276715) (lf 954863183272247350) (lf 105015911276715) (lf 105015911276715)) (node (lf 16577716375) (lf 7010429357724455305228) (lf 16577716375) (lf 16577716375)) (node (lf 3162371) (lf 7453340383171314171946) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3424565) (lf 1597579) (lf 1597579)) (node (lf 2617548835) (lf 1117009264881107028) (lf 2617548835) (lf 2617548835)) (node (lf 117111478853827) (lf 1103472078054785036) (lf 117111478853827) (lf 117111478853827)) (node (lf 6913040483) (lf 5903633724897170210836) (lf 6913040483) (lf 6913040483))) (node (node (lf 139275) (lf 3211615) (lf 139275) (lf 139275)) (node (lf 1417261) (lf 837764092583575592) (lf 1417261) (lf 1417261)) (node (lf 120410282221763) (lf 792710509358350348) (lf 120410282221763) (lf 120410282221763)) (node (lf 15638249672) (lf 8781559988681230073878) (lf 15638249672) (lf 15638249672))) (node (node (lf 10182981046450943836164) (lf 981870490002604060) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12282388643) (lf 954857685714108460) (lf 12282388643) (lf 12282388643)) (node (lf 53331750395977) (lf 91268592631846) (lf 53331750395977) (lf 53331750395977)) (node (lf 991349) (lf 8781695102167609573408) (lf 991349) (lf 991349))) (node (node (lf 1279039888305635340) (lf 136347495333895) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 34638576148527) (lf 9150503897146556252218) (lf 34638576148527) (lf 34638576148527)) (node (lf 1794139) (lf 6125012663782550487052) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 7453367408067613327408) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3277119) (lf 10000375941) (lf 10000375941)) (node (lf 55528357437477) (lf 1117015862219309152) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027736542807803314182) (lf 909811794976522266) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892455) (lf 7010483405318030360596) (lf 1892455) (lf 1892455))) (node (node (lf 1433739) (lf 3424615) (lf 1433739) (lf 1433739)) (node (lf 97318390243469) (lf 100062269456424) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124497688531386380) (lf 693636815114158102) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941613) (lf 6493992588950267789338) (lf 1941613) (lf 1941613))) (node (node (lf 1237139) (lf 123154362794024) (lf 1237139) (lf 1237139)) (node (lf 11437512784544503578662) (lf 900822184887795764) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008921229322158224) (lf 114361558433872) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023655) (lf 1044936279626416164) (lf 2023655) (lf 2023655))) (node (node (lf 8117414157133615939724) (lf 1035927978913873974) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819308705) (lf 9150566955237920948296) (lf 12819308705) (lf 12819308705)) (node (lf 999920078253867210) (lf 7305631306099873546252) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211543) (lf 1044943977549987910) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13490069641) (lf 3162443) (lf 13490069641) (lf 13490069641)) (node (lf 88859811120685952352403462) (lf 7822194192156302082076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 1103509463195516966) (lf 57729259987013) (lf 57729259987013)) (node (lf 127008828350631) (lf 101165002588180) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 9731940489) (lf 3424633) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 112156897542184) (lf 3154468903) (lf 3154468903)) (node (lf 8707854109071898132676) (lf 101165405634586) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911055) (lf 101165405241370) (lf 16040911055) (lf 16040911055))) (node (node (lf 101165808402580) (lf 954857688331354156) (lf 101165808402580) (lf 101165808402580)) (node (lf 9076626847213796245654) (lf 123152013983796) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1744981) (lf 999910177078231114) (lf 1744981) (lf 1744981)) (node (lf 2105533) (lf 101166210547750) (lf 2105533) (lf 2105533))) (node (node (lf 12819112095) (lf 1116994971498381370) (lf 12819112095) (lf 12819112095)) (node (lf 1153024871049330848) (lf 8486511196778003169364) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 53332690034767) (lf 828755799320117260) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178785) (lf 909831584239665214) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326251) (lf 1044946171204403274) (lf 77978150488493595035746308)) (node (lf 15100813471) (lf 1117004866834595916) (lf 15100813471) (lf 15100813471)) (node (lf 55530505150531) (lf 134703328854084) (lf 55530505150531) (lf 55530505150531)) (node (lf 123710025212113) (lf 7453376395475658784780) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 95118293082253) (lf 3178841) (lf 95118293082253) (lf 95118293082253)) (node (lf 10994520700901422022666) (lf 8265096193911231774748) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8560226109437932765320) (lf 134705073340504) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047258185) (lf 828753600967917590) (lf 7047258185) (lf 7047258185))) (node (node (lf 10403111059) (lf 85771235328007) (lf 10403111059) (lf 10403111059)) (node (lf 3288670225) (lf 7822239236948668891180) (lf 3288670225) (lf 3288670225)) (node (lf 16040730831) (lf 882795696045457444) (lf 16040730831) (lf 16040730831)) (node (lf 2023669) (lf 1044936279357980704) (lf 2023669) (lf 2023669))) (node (node (lf 120409073868947) (lf 116557561364532) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844221098) (lf 1008906378800791606) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 135254024700054) (lf 7674512144379207122956) (lf 135254024700054) (lf 135254024700054)) (node (lf 3252619) (lf 7674755355251759988778) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 1008926172627337306) (lf 11476967587) (lf 11476967587)) (node (lf 117111478853765) (lf 1103472078591655956) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007363) (lf 6125012668180596998164) (lf 15504007363) (lf 15504007363))) (node (node (lf 647185) (lf 3342687) (lf 647185) (lf 647185)) (node (lf 59926403964965) (lf 1008900880973791272) (lf 59926403964965) (lf 59926403964965)) (node (lf 14698537163) (lf 1044912088491556876) (lf 14698537163) (lf 14698537163)) (node (lf 16040960227) (lf 6125039693076896153626) (lf 16040960227) (lf 16040960227))) (node (node (lf 10537312389) (lf 1035913683047514123) (lf 10537312389) (lf 10537312389)) (node (lf 837769598262853778) (lf 9150566939844758159404) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 101553310987325458780586000) (lf 855777396816068650) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040053) (lf 8560036937906308562980) (lf 2040053) (lf 2040053))) (node (node (lf 88521223397517) (lf 837769595577647158) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819325111) (lf 981886980059775034) (lf 12819325111) (lf 12819325111)) (node (lf 1558297154224275482) (lf 7010456379322219577356) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162383) (lf 8191264192615101841456) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221666949) (lf 3457347) (lf 13221666949) (lf 13221666949)) (node (lf 88255274378863047984037892) (lf 136347495727115) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512067) (lf 1103489671583268896) (lf 13490512067) (lf 13490512067)) (node (lf 61029808136231) (lf 720657310145576980) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695879) (lf 3375473) (lf 1695879) (lf 1695879)) (node (lf 130303739076749) (lf 981886979388424232) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323595) (lf 792716006916489238) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315693645) (lf 8560027925209495666714) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805764245) (lf 9328951336) (lf 10805764245) (lf 10805764245)) (node (lf 101717107957927) (lf 1116994970222805044) (lf 101717107957927) (lf 101717107957927)) (node (lf 5704933443) (lf 909831587460890686) (lf 5704933443) (lf 5704933443)) (node (lf 13872496543863466164312) (lf 8560226089090658467876) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214846491) (lf 900822189384204346) (lf 2214846491) (lf 2214846491)) (node (lf 17248542881) (lf 1117002666804543560) (lf 17248542881) (lf 17248542881)) (node (lf 999919527894007962) (lf 8560009903114404757516) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326231) (lf 999910180299456586) (lf 3326231) (lf 3326231)))) (node (node (node (lf 221195) (lf 3375437) (lf 221195) (lf 221195)) (node (lf 1035923583015338118) (lf 1008892084880834588) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852101) (lf 134703463465030) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870068535266394310) (lf 7453376399873705295892) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10805715081) (lf 3539321) (lf 10805715081) (lf 10805715081)) (node (lf 7449468967) (lf 1035944469373550632) (lf 7449468967) (lf 7449468967)) (node (lf 8707854107422429315212) (lf 84671522865178) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976913) (lf 855768597501820954) (lf 7449976913) (lf 7449976913))) (node (node (lf 1269787) (lf 94564711235595) (lf 1269787) (lf 1269787)) (node (lf 16711622839) (lf 1117019159478976564) (lf 16711622839) (lf 16711622839)) (node (lf 12544308434414017740820) (lf 1044949471886901328) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1941725) (lf 7453340380972290916390) (lf 1941725) (lf 1941725))) (node (node (lf 14966579355) (lf 1008916274136809479) (lf 14966579355) (lf 14966579355)) (node (lf 5570601027) (lf 1008926170010091610) (lf 5570601027) (lf 5570601027)) (node (lf 123710025195727) (lf 828759097855049740) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326241) (lf 891820484265033796) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 8560226106682844512324) (lf 155653)) (node (lf 1318945) (lf 1117002667811340360) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 1117019159478976612) (lf 13624713411) (lf 13624713411)) (node (lf 14967070879) (lf 855785093665898508) (lf 14967070879) (lf 14967070879))) (node (node (lf 1400971) (lf 3539277) (lf 1400971) (lf 1400971)) (node (lf 57727112241189) (lf 8264961085922410414108) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147973) (lf 134705745166440) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870067985174806694) (lf 8560226080294565445652) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14027202705) (lf 3416479) (lf 14027202705) (lf 14027202705)) (node (lf 16040468655) (lf 1035951066443415592) (lf 16040468655) (lf 16040468655)) (node (lf 6376005711) (lf 765699906710356000) (lf 6376005711) (lf 6376005711)) (node (lf 1657385143260479568) (lf 1044919782925336602) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 85232590831888008332066826) (lf 1116987274916986924) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629418) (lf 7822320307239519846454) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1098999269653364884) (lf 5682263784414951669772) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 210014640652382) (lf 1044926379995103270) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1597573) (lf 3522861) (lf 1044957166320730200) (lf 1597573)) (node (lf 123705863938193) (lf 1008922873824018516) (lf 123705863938193) (lf 123705863938193)) (node (lf 55531042086981) (lf 16442785880) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564942032) (lf 8560199054298754662412) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 112711552835717) (lf 3359067) (lf 112711552835717) (lf 112711552835717)) (node (lf 11611234467) (lf 1008892085149630492) (lf 11611234467) (lf 11611234467)) (node (lf 50032947060803) (lf 666609719791747084) (lf 50032947060803) (lf 50032947060803)) (node (lf 8121032777) (lf 101165136805910) (lf 8121032777) (lf 8121032777))) (node (node (lf 7748434236364146507923) (lf 774704907143184412) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 7822320301741961707564) (lf 1466419) (lf 1466419)) (node (lf 16040714439) (lf 765703205245239334) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 7674755349754201849888) (lf 2023635) (lf 2023635))) (node (node (lf 8043618172539877081226) (lf 123154631229492) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1548475) (lf 7822320309438543102010) (lf 1548475) (lf 1548475)) (node (lf 66526426865737) (lf 5682272791614206427148) (lf 66526426865737) (lf 66526426865737)) (node (lf 3416479) (lf 1044928579018358826) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483200005) (lf 3391803) (lf 2483200005) (lf 2483200005)) (node (lf 15235080355) (lf 1117012563684425818) (lf 15235080355) (lf 15235080355)) (node (lf 954873085387358340) (lf 1103492969312894996) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 57731139018789) (lf 7231817312605183361044) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81605370723245044590002182) (lf 3375461) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11068532859376786292772) (lf 112155286732840) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535388921869) (lf 882786899952435220) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040681643) (lf 7305631313796454940698) (lf 16040681643) (lf 16040681643))) (node (node (lf 1237015) (lf 100064886702120) (lf 1237015) (lf 1237015)) (node (lf 1387172460461588500) (lf 9150620983040286703660) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 114912724066449) (lf 882802293115224112) (lf 114912724066449) (lf 114912724066449)) (node (lf 8121147447) (lf 765702102512386084) (lf 8121147447) (lf 8121147447))) (node (node (lf 103914654638221) (lf 954863185889493046) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015911309487) (lf 8043699260418551283784) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610379350219) (lf 693631314334793740) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326223) (lf 104465953390654) (lf 3326223) (lf 3326223)))) (node (node (node (lf 581639) (lf 3342661) (lf 581639) (lf 581639)) (node (lf 94569074278532) (lf 774704900767809564) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893165251) (lf 134702523777060) (lf 13893165251) (lf 13893165251)) (node (lf 128108608643271) (lf 7453232284685629177876) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1187857) (lf 3539313) (lf 1187857) (lf 1187857)) (node (lf 8707709974640019669132) (lf 954873077803057192) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871693) (lf 82472499609622) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906480301) (lf 7453250302382673575962) (lf 15906480301) (lf 15906480301))) (node (node (lf 12416376969) (lf 136348770959400) (lf 12416376969) (lf 12416376969)) (node (lf 105015642841255) (lf 112156897542196) (lf 105015642841255) (lf 105015642841255)) (node (lf 14295916739) (lf 1044942874817134660) (lf 14295916739) (lf 14295916739)) (node (lf 1153058410315284664) (lf 828759099599880230) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 4228112411) (lf 1008908580441292858) (lf 4228112411) (lf 4228112411)) (node (lf 17248493745) (lf 1008918473428697164) (lf 17248493745) (lf 17248493745)) (node (lf 15101305045) (lf 7453223273088327909388) (lf 15101305045) (lf 15101305045)) (node (lf 3293467) (lf 127555697705048) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 286727) (lf 3326247) (lf 8560199086184591867974) (lf 286727)) (node (lf 10625756950164884652048) (lf 1008918473160097799) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161600707) (lf 134700510281754) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018337) (lf 101164465717260) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 42334217674757) (lf 3260753) (lf 42334217674757) (lf 42334217674757)) (node (lf 1333122667527872548) (lf 9150422815860589019164) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 128106595147913) (lf 134703328460868) (lf 128106595147913) (lf 128106595147913)) (node (lf 57731273498697) (lf 5903651740395191353366) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1812111379) (lf 3539325) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 1117019159478976552) (lf 12819226791) (lf 12819226791)) (node (lf 7449731147) (lf 909815094786474016) (lf 7449731147) (lf 7449731147)) (node (lf 974947) (lf 8560027928508030550048) (lf 974947) (lf 974947))) (node (node (lf 102815008792731) (lf 109960223064116) (lf 102815008792731) (lf 102815008792731)) (node (lf 105016045559963) (lf 918834386253217846) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967005383) (lf 6272559594774731063308) (lf 14967005383) (lf 14967005383)) (node (lf 17249018081) (lf 909828291207708714) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597575) (lf 3309873) (lf 1597575) (lf 1597575)) (node (lf 1843361) (lf 116557561495636) (lf 1843361) (lf 1843361)) (node (lf 97926681115943859833552900) (lf 1103463281961631756) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214564843680) (lf 8560289126291302236172) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 7527046280383705464964) (lf 3490139) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550791339) (lf 1116978477548732444) (lf 12550791339) (lf 12550791339)) (node (lf 113813212455107) (lf 738667313829806092) (lf 113813212455107) (lf 113813212455107)) (node (lf 136904835915977) (lf 8560145016600784257046) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 46731190509573) (lf 918820095219302428) (lf 46731190509573) (lf 46731190509573)) (node (lf 3557187603) (lf 918828888695078956) (lf 3557187603) (lf 3557187603)) (node (lf 53331750412365) (lf 891803994811842598) (lf 53331750412365) (lf 53331750412365)) (node (lf 1728691) (lf 8560226086891635212320) (lf 1728691) (lf 1728691))) (node (node (lf 15944730714125) (lf 9328951348) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548445) (lf 7822338323837052616762) (lf 1548445) (lf 1548445)) (node (lf 1549304248486494280) (lf 8559964867118130970636) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3383707) (lf 101166881636400) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000343173) (lf 3522875) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 1035951066443415563) (lf 1351717) (lf 1351717)) (node (lf 56630151012419) (lf 134700241453078) (lf 56630151012419) (lf 56630151012419)) (node (lf 107598678058756990325784612) (lf 6051252713483388846100) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1433745) (lf 3506533) (lf 1433745) (lf 1433745)) (node (lf 97318390292645) (lf 837769590141796392) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551661581) (lf 81372987981844) (lf 59928551661581) (lf 59928551661581)) (node (lf 130857723052202) (lf 8560009910810986151962) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1252030385236402182) (lf 116557292929064) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 34638307581975) (lf 1008906378532012084) (lf 34638307581975) (lf 34638307581975)) (node (lf 8265082710607389065360) (lf 1044931879700856880) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16712130791) (lf 792723700276658212) (lf 16712130791) (lf 16712130791))) (node (node (lf 6936696433977169445004) (lf 100064618643510) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12819341489) (lf 954873078876897352) (lf 12819341489) (lf 12819341489)) (node (lf 122610245066907) (lf 828750301761896460) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277077) (lf 1044942878038360132) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1630343) (lf 3260743) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 85768618180636) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 101166210785318) (lf 1646665) (lf 1646665)) (node (lf 135805324288199) (lf 7453277320681902964756) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 3288604689) (lf 3252619) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 1117002666804314152) (lf 3288719399) (lf 3288719399)) (node (lf 130306155323533) (lf 747682209665957914) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927727) (lf 855785094605422618) (lf 7449927727) (lf 7449927727))) (node (node (lf 12416458889) (lf 837764098019508268) (lf 12416458889) (lf 12416458889)) (node (lf 135802505322647) (lf 1117009263874179124) (lf 135802505322647) (lf 135802505322647)) (node (lf 1728659) (lf 1044943974328762438) (lf 1728659) (lf 1728659)) (node (lf 2105589) (lf 891813892429758502) (lf 2105589) (lf 2105589))) (node (node (lf 6375858207) (lf 1035930175722176523) (lf 6375858207) (lf 6375858207)) (node (lf 1153025970829459616) (lf 981901273710936148) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 14832803997) (lf 828753600296828940) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 7453367415764194721854) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 286739) (lf 3244331) (lf 936859779073704010) (lf 286739)) (node (lf 10805829789) (lf 112159514984524) (lf 10805829789) (lf 10805829789)) (node (lf 1613893) (lf 134701986676784) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315872) (lf 855760900920426508) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 81000834017446539126980612) (lf 3424597) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90067113590792198824411146) (lf 9150485866255372320796) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107132035209) (lf 134704133767248) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274537) (lf 7453205264187376533526) (lf 7047274537) (lf 7047274537))) (node (node (lf 10403094675) (lf 3441023) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 1008900880973856812) (lf 1450033) (lf 1450033)) (node (lf 14027448523) (lf 792723703497883684) (lf 14027448523) (lf 14027448523)) (node (lf 811059) (lf 7453277327278972731424) (lf 811059) (lf 811059))) (node (node (lf 120409073885339) (lf 112159514787892) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276699) (lf 9150539923744552026166) (lf 105015911276699) (lf 105015911276699)) (node (lf 135254830104774) (lf 7231790286609372577804) (lf 135254830104774) (lf 135254830104774)) (node (lf 3187075) (lf 7453367404769078444074) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3473717) (lf 1335443) (lf 1335443)) (node (lf 2885984291) (lf 1117009263874179083) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289283) (lf 1103475376589717516) (lf 117111747289283) (lf 117111747289283)) (node (lf 6778806339) (lf 7453160227091591118868) (lf 6778806339) (lf 6778806339))) (node (node (lf 139271) (lf 3244383) (lf 139271) (lf 139271)) (node (lf 26941055131685) (lf 900814488306286632) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980291) (lf 882782501905924108) (lf 13758980291) (lf 13758980291)) (node (lf 136355080093896) (lf 8560226081394077073430) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 10182981059645083369476) (lf 1008892087766876188) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12282388627) (lf 8486457131592242069548) (lf 12282388627) (lf 12282388627)) (node (lf 5436448841) (lf 1044926382142717990) (lf 5436448841) (lf 5436448841)) (node (lf 958565) (lf 6272640672762163413028) (lf 958565) (lf 958565))) (node (node (lf 1279038238836817932) (lf 136348502523956) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4228341815) (lf 8265096210403906191418) (lf 4228341815) (lf 4228341815)) (node (lf 52232909840411) (lf 6272586616372495335436) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260685) (lf 7453376415266868084784) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11074117765) (lf 3309887) (lf 11074117765) (lf 11074117765)) (node (lf 55528894308389) (lf 126452897726564) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736546106405347334) (lf 1103509462390210586) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61029942616135) (lf 7231844334202947633172) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695883) (lf 3457383) (lf 1695883) (lf 1695883)) (node (lf 130304007577765) (lf 1116992771199516712) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124496039062568972) (lf 738672811387944982) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 893029) (lf 828752501724708890) (lf 893029) (lf 893029))) (node (node (lf 1302679) (lf 123154631229480) (lf 1302679) (lf 1302679)) (node (lf 11437512784544503578646) (lf 954865381221548084) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1008921229187940496) (lf 12349145176) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577781943) (lf 7453340379872779288612) (lf 16577781943) (lf 16577781943))) (node (node (lf 8117414155484147122316) (lf 1116992772206690358) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17248542905) (lf 1008916274405441608) (lf 17248542905) (lf 17248542905)) (node (lf 999920078253867162) (lf 7453205258689818394636) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227927) (lf 1071965575314260038) (lf 3227927) (lf 3227927)))) (node (node (node (lf 900799099506311300) (lf 3195211) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 127005875298467) (lf 8264916049926136627228) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852103) (lf 134702523875376) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805726941383) (lf 1044936278552674324) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10805715085) (lf 3449251) (lf 10805715085) (lf 10805715085)) (node (lf 4228243499) (lf 1117004865827602472) (lf 4228243499) (lf 4228243499)) (node (lf 8117504253868195217548) (lf 855768600723046426) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911023) (lf 999900282681540634) (lf 16040911023) (lf 16040911023))) (node (node (lf 101165137297544) (lf 981879286095626284) (lf 101165137297544) (lf 101165137297544)) (node (lf 9076653869361651826838) (lf 1117015860944044084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972254741) (lf 1044946173352017994) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007277) (lf 999900283486847014) (lf 2007277) (lf 2007277))) (node (node (lf 14966595743) (lf 918844280247222279) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 9150593983432754987092) (lf 1597507) (lf 1597507)) (node (lf 6510338139) (lf 7453250294686092181516) (lf 6510338139) (lf 6510338139)) (node (lf 3211553) (lf 8560226103384309628990) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1106053) (lf 3375405) (lf 1071967769371279434) (lf 1106053)) (node (lf 10805813393) (lf 1117004865827602443) (lf 10805813393) (lf 10805813393)) (node (lf 55531042021443) (lf 134703463071814) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025212065) (lf 8560181039900245147660) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 112710479126669) (lf 3211609) (lf 112710479126669) (lf 112710479126669)) (node (lf 10994520702000933650442) (lf 954848889621086236) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1044945627757707400) (lf 134705744511064) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7047258153) (lf 7453232285785140805654) (lf 7047258153) (lf 7047258153))) (node (node (lf 12013723795) (lf 94567060045835) (lf 12013723795) (lf 12013723795)) (node (lf 11215841098488869093392) (lf 819749696892747820) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 13893198023) (lf 891802895300214820) (lf 13893198023) (lf 13893198023)) (node (lf 2007267) (lf 7453340377673756033056) (lf 2007267) (lf 2007267))) (node (node (lf 6862900449933387776138) (lf 119852807651339) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855787295844221082) (lf 9150593966940080570422) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 135254830006422) (lf 666609716570521612) (lf 135254830006422) (lf 135254830006422)) (node (lf 3260675) (lf 909820589123387434) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3408183) (lf 1089541) (lf 1089541)) (node (lf 12013838499) (lf 119853479051275) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289221) (lf 1103475377126588436) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007331) (lf 6272586620770541846548) (lf 15504007331) (lf 15504007331))) (node (node (lf 385035) (lf 3408225) (lf 385035) (lf 385035)) (node (lf 59926403964941) (lf 94564711235624) (lf 59926403964941) (lf 59926403964941)) (node (lf 14698504387) (lf 693635715602530324) (lf 14698504387) (lf 14698504387)) (node (lf 16040960171) (lf 6272613645666841002010) (lf 16040960171) (lf 16040960171))) (node (node (lf 14295474325) (lf 1116978477548142603) (lf 14295474325) (lf 14295474325)) (node (lf 29140480991253) (lf 1008900881242652716) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912858317001) (lf 891806193835098154) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007253) (lf 6494019616045590200356) (lf 2007253) (lf 2007253))) (node (node (lf 103914654638235) (lf 900819990092513334) (lf 103914654638235) (lf 103914654638235)) (node (lf 12819325103) (lf 9150566947541339553850) (lf 12819325103) (lf 12819325103)) (node (lf 1558297154224209946) (lf 7231817308207136849932) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211535) (lf 8781560002974881234992) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221798021) (lf 3178821) (lf 13221798021) (lf 13221798021)) (node (lf 94569074278532) (lf 136348770959460) (lf 94569074278532) (lf 94569074278532)) (node (lf 127007083520195) (lf 1103496268653133856) (lf 127007083520195) (lf 127007083520195)) (node (lf 108203214782563847118798886) (lf 8560009907512451268628) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1433759) (lf 3408241) (lf 1433759) (lf 1433759)) (node (lf 6936768500368374268044) (lf 1008908577555300392) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082829) (lf 855766401699790870) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693613) (lf 828753601236353050) (lf 7315693613) (lf 7315693613))) (node (node (lf 10134659209) (lf 126450682626059) (lf 10134659209) (lf 10134659209)) (node (lf 105015777091751) (lf 954873077803057204) (lf 105015777091751) (lf 105015777091751)) (node (lf 6107586627) (lf 891820487486259268) (lf 6107586627) (lf 6107586627)) (node (lf 1693419988264583272) (lf 1044925280483475492) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 2214846487) (lf 918836587893719098) (lf 2214846487) (lf 2214846487)) (node (lf 12685090993) (lf 9150620998433449492552) (lf 12685090993) (lf 12685090993)) (node (lf 15101305051) (lf 6272631652368769122316) (lf 15101305051) (lf 15101305051)) (node (lf 3162395) (lf 1044946176573243466) (lf 3162395) (lf 3162395)))) (node (node (node (lf 352267) (lf 3391821) (lf 352267) (lf 352267)) (node (lf 1035927981061849222) (lf 85768618278940) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874309) (lf 134703731900490) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266394278) (lf 7674755343157132083220) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879456905) (lf 3187075) (lf 11879456905) (lf 11879456905)) (node (lf 7449600047) (lf 1117009263874179112) (lf 7449600047) (lf 7449600047)) (node (lf 8707854109071898083468) (lf 1044919785072951322) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449944145) (lf 7453376403172240179226) (lf 7449944145) (lf 7449944145))) (node (node (lf 50031738724379) (lf 94567328940076) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622839) (lf 7379535399074901999670) (lf 16711622839) (lf 16711622839)) (node (lf 12544308436063486509076) (lf 1071971069651173456) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1941693) (lf 7453376409769309945894) (lf 1941693) (lf 1941693))) (node (node (lf 12819095703) (lf 109960223293512) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 1035947767908565082) (lf 5033746499) (lf 5033746499)) (node (lf 123710025195679) (lf 7010555458514021908492) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178789) (lf 8560181070686570725444) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 286725) (lf 3227943) (lf 1044942872669519940) (lf 286725)) (node (lf 1297054836638056464) (lf 1117002668079775816) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 14161584323) (lf 134699570757644) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926708908190) (lf 882806691430170636) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1663115) (lf 3178833) (lf 1663115) (lf 1663115)) (node (lf 57727649128487) (lf 819740900799725596) (lf 57727649128487) (lf 57727649128487)) (node (lf 110514274869385) (lf 134706147819630) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 1044916484390453268) (lf 1908841) (lf 1908841))) (node (node (lf 7674638256168252833928) (lf 3441021) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11745452199) (lf 1117015860944044072) (lf 11745452199) (lf 11745452199)) (node (lf 7449747535) (lf 792721504474628128) (lf 7449747535) (lf 7449747535)) (node (lf 1657385143260479536) (lf 6272631663363885400096) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 85232590957989897477251082) (lf 100064618266676) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1414164371814629402) (lf 8265042165009354391606) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1098995421161226388) (lf 5903624713299868942348) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 210014640652350) (lf 7453277332776530870314) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1138823) (lf 3178801) (lf 1071984262045827160) (lf 1138823)) (node (lf 15100813469) (lf 1008922871206674443) (lf 15100813469) (lf 15100813469)) (node (lf 97926090784102505085681668) (lf 134705744773224) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1013431976714698912) (lf 936825694213242892) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 112711552966797) (lf 3391835) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550774955) (lf 8486511165991677591580) (lf 12550774955) (lf 12550774955)) (node (lf 99739700883462732043010058) (lf 675616919046504460) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121032745) (lf 999900282413105174) (lf 8121032745) (lf 8121032745))) (node (node (lf 1220629) (lf 85771235524636) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 8265042159511796252716) (lf 3691421747) (lf 3691421747)) (node (lf 16040845519) (lf 792724803009511462) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 8191264183819008819232) (lf 2023603) (lf 2023603))) (node (node (lf 1286173) (lf 6711312391) (lf 1286173) (lf 1286173)) (node (lf 12685107373) (lf 8265042167208377647162) (lf 12685107373) (lf 12685107373)) (node (lf 66526963769417) (lf 5903633720499123699724) (lf 66526963769417) (lf 66526963769417)) (node (lf 3449251) (lf 8560289142783976652842) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 3440955) (lf 4630683653) (lf 4630683653)) (node (lf 12013887651) (lf 123154362826848) (lf 12013887651) (lf 12013887651)) (node (lf 954875284410613892) (lf 134700107235348) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 59930162274341) (lf 7453178241490100633620) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1187979) (lf 3391845) (lf 1187979) (lf 1187979)) (node (lf 90673421184014633310388236) (lf 123151745187880) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 42336231399437) (lf 891794099207192596) (lf 42336231399437) (lf 42336231399437)) (node (lf 15235375275) (lf 7453205266386399789082) (lf 15235375275) (lf 15235375275))) (node (node (lf 10256632915856606773254) (lf 102263909990440) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1499191) (lf 837769590141796404) (lf 1499191) (lf 1499191)) (node (lf 123709085556881) (lf 891809492369981488) (lf 123709085556881) (lf 123709085556881)) (node (lf 974951) (lf 8560054952304818077732) (lf 974951) (lf 974951))) (node (node (lf 121506840682637) (lf 981884783653765174) (lf 121506840682637) (lf 121506840682637)) (node (lf 105015911309471) (lf 918844281857867848) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610379350171) (lf 6051252709085342334988) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178773) (lf 1044939579503476798) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122439) (lf 3162439) (lf 1122439) (lf 1122439)) (node (lf 11544076420) (lf 85765396955164) (lf 11544076420) (lf 11544076420)) (node (lf 15503777987) (lf 1103496268921569316) (lf 15503777987) (lf 15503777987)) (node (lf 135805726957799) (lf 7453250299084138692628) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 2214731789) (lf 3359091) (lf 2214731789) (lf 2214731789)) (node (lf 8707709976289488437388) (lf 1008916274136809512) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323589) (lf 1044917586049695766) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 765696604954247194) (lf 1957999) (lf 1957999))) (node (node (lf 10805747849) (lf 94561490010123) (lf 10805747849) (lf 10805747849)) (node (lf 105015642841239) (lf 1117004865827602484) (lf 105015642841239) (lf 105015642841239)) (node (lf 14295916691) (lf 909835985507401798) (lf 14295916691) (lf 14295916691)) (node (lf 1121531563521933496) (lf 7453277330577507614758) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6375596059) (lf 102261292744715) (lf 6375596059) (lf 6375596059)) (node (lf 17248493729) (lf 9150593979034708475980) (lf 17248493729) (lf 17248493729)) (node (lf 15101305037) (lf 738667310608580620) (lf 15101305037) (lf 15101305037)) (node (lf 3326235) (lf 130854232637528) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 155659) (lf 3457321) (lf 936857580050448454) (lf 155659)) (node (lf 1297089471455674384) (lf 1008918476045942860) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 15235342531) (lf 134700912934944) (lf 15235342531) (lf 15235342531)) (node (lf 53332689952801) (lf 1044936278015803404) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 42334217805837) (lf 3342673) (lf 42334217805837) (lf 42334217805837)) (node (lf 1400875) (lf 7822320292945868685340) (lf 1400875) (lf 1400875)) (node (lf 128107132035269) (lf 1103509465208782916) (lf 128107132035269) (lf 128107132035269)) (node (lf 57731273498665) (lf 6051225692985136201750) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1812127763) (lf 3359103) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 819749693805723692) (lf 16040452263) (lf 16040452263)) (node (lf 6375989319) (lf 1044923083607834656) (lf 6375989319) (lf 6375989319)) (node (lf 974931) (lf 828753601639006240) (lf 974931) (lf 974931))) (node (node (lf 120407194837147) (lf 109955995041803) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916399648923) (lf 9150503894947532996662) (lf 103916399648923) (lf 103916399648923)) (node (lf 16577716423) (lf 6493920523659648335884) (lf 16577716423) (lf 16577716423)) (node (lf 2105593) (lf 101166478983210) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1204363) (lf 3375413) (lf 1204363) (lf 1204363)) (node (lf 15100813457) (lf 1035944471588290644) (lf 15100813457) (lf 15100813457)) (node (lf 97926681115943860034904068) (lf 1103466580496564236) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1153045214430625952) (lf 8781695091172493295628) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 7527046286980976582794) (lf 3539291) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550758563) (lf 9150620974244193681436) (lf 12550758563) (lf 12550758563)) (node (lf 120410416455883) (lf 747674513084563468) (lf 120410416455883) (lf 120410416455883)) (node (lf 136355080093896) (lf 8560172038198548529174) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 46732801187861) (lf 954848891969896476) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959873587) (lf 9150503889449974857772) (lf 3959873587) (lf 3959873587)) (node (lf 5436465225) (lf 909818393321357350) (lf 5436465225) (lf 5436465225)) (node (lf 1108019663920054450) (lf 1044923081460219936) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 18143888187405) (lf 126452897726516) (lf 18143888187405) (lf 18143888187405)) (node (lf 12684992669) (lf 8265060181606887161914) (lf 12684992669) (lf 12684992669)) (node (lf 1549304248956297288) (lf 5903651734897633214476) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3178765) (lf 1044936280431722544) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074084997) (lf 3211583) (lf 11074084997) (lf 11074084997)) (node (lf 55528894275619) (lf 1117015861950873696) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027628456416746422278) (lf 1103509462121775126) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 107598678076771388835266596) (lf 6272613642368306118676) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1695889) (lf 3539301) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 954863182198259752) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531386436) (lf 999880490264281108) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 129757540335786) (lf 6125057707475405668378) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 10256632915856606773254) (lf 116557561364520) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 65425170161687) (lf 100062269456436) (lf 65425170161687) (lf 65425170161687)) (node (lf 941365585509941392) (lf 108864000294982) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2040055) (lf 8560081973902582349860) (lf 2040055) (lf 2040055))) (node (node (lf 8117288054694580748428) (lf 100062269456395) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819341473) (lf 9150539933640156676168) (lf 12819341473) (lf 12819341473)) (node (lf 122610245001371) (lf 7010483400919983849484) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326229) (lf 909835988728627270) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9731907717) (lf 3293511) (lf 9731907717) (lf 9731907717)) (node (lf 88859811084653856798556166) (lf 1116978477548240924) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453701) (lf 134702523793446) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608413863) (lf 855785094202769428) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436088337) (lf 3375481) (lf 5436088337) (lf 5436088337)) (node (lf 4228259887) (lf 954875276826345512) (lf 4228259887) (lf 4228259887)) (node (lf 121509793800333) (lf 765696608175472666) (lf 121509793800333) (lf 121509793800333)) (node (lf 909391) (lf 891813891624452122) (lf 909391) (lf 909391))) (node (node (lf 828750302433935496) (lf 918828887084204043) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 7010591510958326464662) (lf 119853479051316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698569923) (lf 936859782294929482) (lf 14698569923) (lf 14698569923)) (node (lf 2105581) (lf 909828290939273254) (lf 2105581) (lf 2105581))) (node (node (lf 10805829787) (lf 1035930178205564986) (lf 10805829787) (lf 10805829787)) (node (lf 1153025970829394080) (lf 9150566961834990714964) (lf 1153025970829394080) (lf 1153025970829394080)) (node (lf 14832738461) (lf 7453232280287582666764) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 7453376422963449479230) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 548883) (lf 3260715) (lf 8191291228506517274698) (lf 548883)) (node (lf 123705863954589) (lf 1035940073541779532) (lf 123705863954589) (lf 123705863954589)) (node (lf 55530236715075) (lf 16443179144) (lf 55530236715075) (lf 55530236715075)) (node (lf 1585320401457250336) (lf 7453367388276404027404) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 81000834017453136398098442) (lf 3490133) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 10994466657705893576714) (lf 918820092602056732) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1044949476249747652) (lf 1103503968455868496) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66527500754985) (lf 8560009908611962896406) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 12013707411) (lf 3473791) (lf 12013707411) (lf 12013707411)) (node (lf 3288703017) (lf 94564711301164) (lf 3288703017) (lf 3288703017)) (node (lf 14027448519) (lf 101166076723236) (lf 14027448519) (lf 14027448519)) (node (lf 679987) (lf 855785095008075808) (lf 679987) (lf 679987))) (node (node (lf 120407194820755) (lf 116557292929076) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911211163) (lf 981884781036519478) (lf 105015911211163) (lf 105015911211163)) (node (lf 122059885166742) (lf 7305577262904345001996) (lf 122059885166742) (lf 122059885166742)) (node (lf 3195139) (lf 8560172049193664806954) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3506485) (lf 1597587) (lf 1597587)) (node (lf 2886000675) (lf 1117009265149542484) (lf 2886000675) (lf 2886000675)) (node (lf 117111747322053) (lf 909804098395127820) (lf 117111747322053) (lf 117111747322053)) (node (lf 6913024067) (lf 8559964871516177481748) (lf 6913024067) (lf 6913024067))) (node (node (lf 253969) (lf 3277151) (lf 253969) (lf 253969)) (node (lf 26941055131661) (lf 918828887084204072) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698520779) (lf 891789701160681484) (lf 14698520779) (lf 14698520779)) (node (lf 136355080093896) (lf 1044917583902081046) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 10537312403) (lf 85768618082315) (lf 10537312403) (lf 10537312403)) (node (lf 12550824099) (lf 9150539918246993887276) (lf 12550824099) (lf 12550824099)) (node (lf 6510223437) (lf 1071947979906990118) (lf 6510223437) (lf 6510223437)) (node (lf 958549) (lf 828753601907441700) (lf 958549) (lf 958549))) (node (node (lf 1279039888305586188) (lf 136347495333899) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4228309039) (lf 954865382295502906) (lf 4228309039) (lf 4228309039)) (node (lf 50033349713947) (lf 6493947545257412608012) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293453) (lf 7674755358550294872112) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 13221601413) (lf 13221601413)) (node (lf 55528894341157) (lf 126450683117579) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736546106338197510) (lf 1103472079396962336) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029942616103) (lf 7453205263087864905748) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1302663) (lf 3539303) (lf 1302663) (lf 1302663)) (node (lf 130304007577741) (lf 900822184887795752) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249124497688531337228) (lf 747680010642702358) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 893005) (lf 7453223280784909303834) (lf 893005) (lf 893005))) (node (node (lf 1499287) (lf 9060515880) (lf 1499287) (lf 1499287)) (node (lf 11437512780695877238806) (lf 1008908577555300404) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728595) (lf 127555697967208) (lf 1728595) (lf 1728595)) (node (lf 2023607) (lf 8560145024297365651492) (lf 2023607) (lf 2023607))) (node (node (lf 8117414157133615890572) (lf 1116992771199516683) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819243169) (lf 9150593976835685220424) (lf 12819243169) (lf 12819243169)) (node (lf 999920078253801626) (lf 7674566187574735667212) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3277079) (lf 936859785516154954) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1138699) (lf 3244363) (lf 1138699) (lf 1138699)) (node (lf 127005875364007) (lf 774704904525938716) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874311) (lf 134701986283568) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143297191) (lf 7453340371076686266388) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879456909) (lf 3473785) (lf 11879456909) (lf 11879456909)) (node (lf 7449468971) (lf 1008922871206674472) (lf 7449468971) (lf 7449468971)) (node (lf 8707800064226900869260) (lf 891797397742075930) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407076245678) (lf 1044936278955327514) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 101165808402568) (lf 1008900880973791243) (lf 101165808402568) (lf 101165808402568)) (node (lf 9076653868811560468630) (lf 126450683117620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544308436063486623812) (lf 1071967771116290122) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007261) (lf 1044936279760633894) (lf 2007261) (lf 2007261))) (node (node (lf 10671579287) (lf 918844284206678088) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 1035944469373681748) (lf 4765294659) (lf 4765294659)) (node (lf 12913153249393756454942) (lf 765688908372852748) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244321) (lf 1044939574134636606) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1138821) (lf 3440941) (lf 1044949469739286608) (lf 1138821)) (node (lf 1319069) (lf 1117004867103031372) (lf 1319069) (lf 1319069)) (node (lf 46734412161093) (lf 111059802169418) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345490641) (lf 7674755338759085572108) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 112711552868493) (lf 3227993) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816082665643) (lf 9150539909450900865052) (lf 102816082665643) (lf 102816082665643)) (node (lf 1044949476249747592) (lf 134706147213400) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 66527500738633) (lf 7453250300183650320406) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14161207443) (lf 100064886702087) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 9150404810258172526636) (lf 11879702701) (lf 11879702701)) (node (lf 14966972619) (lf 909817293809729572) (lf 14966972619) (lf 14966972619)) (node (lf 2007251) (lf 8560145022098342395936) (lf 2007251) (lf 2007251))) (node (node (lf 8043492070650799079562) (lf 119856096297012) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855787295844155546) (lf 1035927976699265078) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1108007568218308758) (lf 8191020978444014092300) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3293443) (lf 8191264189316566958122) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3424567) (lf 1409392645) (lf 1409392645)) (node (lf 15235063971) (lf 119856096378970) (lf 15235063971) (lf 15235063971)) (node (lf 954875284611965122) (lf 1103478675661520916) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1859779) (lf 6493947549655459119124) (lf 1859779) (lf 1859779))) (node (node (lf 385055) (lf 3440993) (lf 385055) (lf 385055)) (node (lf 26941055082509) (lf 1035922479140667432) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043708269824413548682) (lf 720657313366802452) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906660555) (lf 828750302701420570) (lf 15906660555) (lf 15906660555))) (node (node (lf 14295408773) (lf 1116978478823964700) (lf 14295408773) (lf 14295408773)) (node (lf 1387172460461703204) (lf 9150593961442522431532) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123709085573325) (lf 909820592344612906) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023543) (lf 828755800930730020) (lf 2023543) (lf 2023543))) (node (node (lf 86322065875085) (lf 900819990360948790) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325087) (lf 1008908577824047162) (lf 12819325087) (lf 12819325087)) (node (lf 1558295504352788506) (lf 7305604284502109274124) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244303) (lf 1044931877553242160) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1105927) (lf 3195205) (lf 1105927) (lf 1105927)) (node (lf 11544076450) (lf 1117019160485757030) (lf 11544076450) (lf 11544076450)) (node (lf 13893181639) (lf 134700912541728) (lf 13893181639) (lf 13893181639)) (node (lf 108203214755541699262988326) (lf 7453223277486374420500) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1695903) (lf 3441009) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486564) (lf 102261292744744) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793849541) (lf 882787999464062998) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315497005) (lf 7453232287984164061210) (lf 7315497005) (lf 7315497005))) (node (node (lf 12416376981) (lf 136347495235591) (lf 12416376981) (lf 12416376981)) (node (lf 105015777091735) (lf 1008916274136809524) (lf 105015777091735) (lf 105015777091735)) (node (lf 6107586579) (lf 909834885995774020) (lf 6107586579) (lf 6107586579)) (node (lf 1693419988264583256) (lf 828755801064947750) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 4228128799) (lf 954865384644313146) (lf 4228128799) (lf 4228128799)) (node (lf 12685090977) (lf 954875277900152908) (lf 12685090977) (lf 12685090977)) (node (lf 14832853205) (lf 6493992581253686394892) (lf 14832853205) (lf 14832853205)) (node (lf 3195163) (lf 1071967774337515594) (lf 3195163) (lf 3195163)))) (node (node (node (lf 614411) (lf 3440973) (lf 614411) (lf 614411)) (node (lf 1035927981531652230) (lf 1116978477548339228) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57730333745221) (lf 134704134553680) (lf 57730333745221) (lf 57730333745221)) (node (lf 8781695141208057757862) (lf 8191264177221939052564) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14026940553) (lf 3219847) (lf 14026940553) (lf 14026940553)) (node (lf 11879702699) (lf 119853479051304) (lf 11879702699) (lf 11879702699)) (node (lf 1695823) (lf 1071941382837223450) (lf 1695823) (lf 1695823)) (node (lf 7449944113) (lf 7674755346455666966554) (lf 7449944113) (lf 7449944113))) (node (node (lf 50031738740763) (lf 1035922479140667403) (lf 50031738740763) (lf 50031738740763)) (node (lf 2039993) (lf 7822257256844736544822) (lf 2039993) (lf 2039993)) (node (lf 117112149942421) (lf 122054918258776) (lf 117112149942421) (lf 117112149942421)) (node (lf 1810621) (lf 7674755353052736733222) (lf 1810621) (lf 1810621))) (node (node (lf 14966579351) (lf 109960491728968) (lf 14966579351) (lf 14966579351)) (node (lf 6644359235) (lf 1117012562409193562) (lf 6644359235) (lf 6644359235)) (node (lf 15101321423) (lf 7453277316283856453644) (lf 15101321423) (lf 15101321423)) (node (lf 3195173) (lf 909834882774548548) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 548869) (lf 3260711) (lf 8560289157077627813956) (lf 548869)) (node (lf 10625756950164884652048) (lf 954875280517398604) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235326147) (lf 134700107628564) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 909828289194442764) (lf 1843297) (lf 1843297))) (node (node (lf 1155085) (lf 3211601) (lf 1155085) (lf 1155085)) (node (lf 57727649128485) (lf 9150404801462079504412) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035271) (lf 134702925807678) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274597) (lf 8560289130689348747284) (lf 7047274597) (lf 7047274597))) (node (node (lf 1204243) (lf 3473789) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 126450683117608) (lf 12819226795) (lf 12819226795)) (node (lf 5302214727) (lf 882793497022201888) (lf 5302214727) (lf 5302214727)) (node (lf 1657385143260282928) (lf 828752502127362080) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 85232590957988797898440714) (lf 102263641554996) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1414162721943142426) (lf 900819987743703094) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9003002017000365523092) (lf 6051198665889813790732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 210014640521278) (lf 792726998811541546) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 1204359) (lf 3244337) (lf 1204359) (lf 1204359)) (node (lf 1319057) (lf 1008922874092453972) (lf 1319057) (lf 1319057)) (node (lf 97926681079912863791333380) (lf 134706147426414) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564941984) (lf 8560226075896518934540) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 6346382602072256233604) (lf 3440987) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 102816082649251) (lf 9150593952646429409308) (lf 102816082649251) (lf 102816082649251)) (node (lf 12175202411205714526218) (lf 693631317556019212) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7047028777) (lf 1044936278686892054) (lf 7047028777) (lf 7047028777))) (node (node (lf 29139004465171) (lf 819740903416971292) (lf 29139004465171) (lf 29139004465171)) (node (lf 3959857203) (lf 900814490185564204) (lf 3959857203) (lf 3959857203)) (node (lf 1712209) (lf 101166210940966) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 8560199065293870940192) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236565) (lf 9060515892) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107357) (lf 900822186766958650) (lf 12685107357) (lf 12685107357)) (node (lf 1549291054346960968) (lf 6124994649384040972300) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3482023) (lf 909828291610361904) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 3473723) (lf 4630814725) (lf 4630814725)) (node (lf 15235113123) (lf 123152013983755) (lf 15235113123) (lf 15235113123)) (node (lf 954875284611965060) (lf 1103509461987557396) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 107598678076773038304280644) (lf 7674539170375017906196) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1187975) (lf 3424613) (lf 1187975) (lf 1187975)) (node (lf 11068532857727317475340) (lf 6711312424) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928551710733) (lf 909808497716707348) (lf 59928551710733) (lf 59928551710733)) (node (lf 130857723248842) (lf 7674566195271317061658) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1252017190627065862) (lf 109960223064104) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 34638307680279) (lf 900819985864507444) (lf 34638307680279) (lf 34638307680279)) (node (lf 123709085524113) (lf 909823890879496240) (lf 123709085524113) (lf 123709085524113)) (node (lf 974903) (lf 828759099465662500) (lf 974903) (lf 974903))) (node (node (lf 103914386137229) (lf 1008906381149601846) (lf 103914386137229) (lf 103914386137229)) (node (lf 860289795624386718) (lf 9150503904843137646664) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 121510733439179) (lf 6125039685380314759180) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195157) (lf 909834889216999492) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1237127) (lf 3211591) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 900805692213231644) (lf 1368103) (lf 1368103)) (node (lf 15503843527) (lf 134701180977188) (lf 15503843527) (lf 15503843527)) (node (lf 131407277777095) (lf 765693306419363860) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 3288473613) (lf 3391859) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 109957874253864) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 720660611901685786) (lf 114912724033677) (lf 114912724033677)) (node (lf 909415) (lf 7453277323980437848090) (lf 909415) (lf 909415))) (node (node (lf 12416458901) (lf 94567328546860) (lf 12416458901) (lf 12416458901)) (node (lf 105015642742935) (lf 1008922871206674484) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794259) (lf 936857583271673926) (lf 1794259) (lf 1794259)) (node (lf 1153058410180968632) (lf 855785095410728998) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 4228112407) (lf 102263910334522) (lf 4228112407) (lf 4228112407)) (node (lf 17248428193) (lf 1035940071327170636) (lf 17248428193) (lf 17248428193)) (node (lf 15101304989) (lf 8560027917512914272268) (lf 15101304989) (lf 15101304989)) (node (lf 3375389) (lf 1044957171689521246) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 286731) (lf 3162411) (lf 8560226107782356140102) (lf 286731)) (node (lf 1297089471455658000) (lf 112159246549068) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 14161633475) (lf 134701181370404) (lf 14161633475) (lf 14161633475)) (node (lf 53332287299617) (lf 7231979437793722482700) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 80999653353768227677749252) (lf 3375445) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 32438747504683) (lf 8265042150715703230492) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912455598217) (lf 134703462678598) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121032807) (lf 828747003898052630) (lf 8121032807) (lf 8121032807))) (node (node (lf 5570256915) (lf 3383707) (lf 5570256915) (lf 5570256915)) (node (lf 16040583343) (lf 837764092583641132) (lf 16040583343) (lf 16040583343)) (node (lf 7449731143) (lf 747687707224096804) (lf 7449731143) (lf 7449731143)) (node (lf 974899) (lf 7453232291282698944544) (lf 974899) (lf 974899))) (node (node (lf 102814874558611) (lf 112159246352436) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916399583387) (lf 8265096208204882935862) (lf 103916399583387) (lf 103916399583387)) (node (lf 14966907031) (lf 828743704692031500) (lf 14966907031) (lf 14966907031)) (node (lf 2105569) (lf 1044936280029069354) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1335435) (lf 3391797) (lf 1335435) (lf 1335435)) (node (lf 1335331) (lf 1035944469373550603) (lf 1335331) (lf 1335331)) (node (lf 112713432342723) (lf 1103469879031496716) (lf 112713432342723) (lf 112713432342723)) (node (lf 1859683) (lf 5682272796012252938260) (lf 1859683) (lf 1859683))) (node (node (lf 7527046286980775231620) (lf 3162463) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 6862972516324592599178) (lf 819749693805658152) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893214411) (lf 765688911594078220) (lf 13893214411) (lf 13893214411)) (node (lf 16644907238) (lf 7674755344256643710998) (lf 16644907238) (lf 16644907238))) (node (node (lf 10182836931262867980292) (lf 954848892238331932) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12550856883) (lf 8265096202707324796972) (lf 12550856883) (lf 12550856883)) (node (lf 6510223439) (lf 936839991085629478) (lf 6510223439) (lf 6510223439)) (node (lf 2007157) (lf 8560289137286418513952) (lf 2007157) (lf 2007157))) (node (node (lf 1279039888305635348) (lf 126450682724363) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1564735) (lf 918836585276473402) (lf 1564735) (lf 1564735)) (node (lf 12691900407449987481672) (lf 6051225687487578062860) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3195149) (lf 7453340386469849055280) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221568645) (lf 3244351) (lf 13221568645) (lf 13221568645)) (node (lf 29140078370853) (lf 1117015860944044043) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217785703672605851654) (lf 1103469879971020826) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076773038304034852) (lf 828750302298767380) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1302667) (lf 3408231) (lf 1302667) (lf 1302667)) (node (lf 95119232770189) (lf 1008906378532012072) (lf 95119232770189) (lf 95119232770189)) (node (lf 12248998395249496195084) (lf 1044916486538067988) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 130857051963562) (lf 6272631660065350516762) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 12282159251) (lf 119856096297000) (lf 12282159251) (lf 12282159251)) (node (lf 65424633159703) (lf 1116992771199516724) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008921229322190992) (lf 111063023550538) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712130743) (lf 909828290805055524) (lf 16712130743) (lf 16712130743))) (node (node (lf 8117414157133615939732) (lf 100064887078966) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819308721) (lf 981894676641169480) (lf 12819308721) (lf 12819308721)) (node (lf 120410684874907) (lf 7231844329804901122060) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162391) (lf 108863999901766) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13490004101) (lf 3342663) (lf 13490004101) (lf 13490004101)) (node (lf 88859811120685952419553286) (lf 774704901304713244) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933166964805) (lf 134701315194918) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143526599) (lf 909828289731313684) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5436219409) (lf 3408249) (lf 5436219409) (lf 5436219409)) (node (lf 7449485359) (lf 1008918473160097832) (lf 7449485359) (lf 7449485359)) (node (lf 130305886822541) (lf 792718205939744794) (lf 130305886822541) (lf 130305886822541)) (node (lf 909359) (lf 909828290133966874) (lf 909359) (lf 909359))) (node (node (lf 87970997764232) (lf 918828891312324652) (lf 87970997764232) (lf 87970997764232)) (node (lf 9076653869361651925142) (lf 1117012562409111604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698569875) (lf 111059801931850) (lf 14698569875) (lf 14698569875)) (node (lf 2105565) (lf 936849888703545382) (lf 2105565) (lf 2105565))) (node (node (lf 10805829783) (lf 1116994970222805003) (lf 10805829783) (lf 10805829783)) (node (lf 1153025970560958624) (lf 1008922871475208276) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 1826911) (lf 8560036924712169029644) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 7674755366246876266558) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548899) (lf 3309867) (lf 999910174259609674) (lf 548899)) (node (lf 1319071) (lf 1035940071326973963) (lf 1319071) (lf 1319071)) (node (lf 46734412128323) (lf 134702926200894) (lf 46734412128323) (lf 46734412128323)) (node (lf 1585320401054597152) (lf 882782498684698636) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 95117487743109) (lf 3539285) (lf 95117487743109) (lf 95117487743109)) (node (lf 10994520702001000833034) (lf 9150503880653881835548) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 936859236700815496) (lf 1103509466014089296) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8121032805) (lf 6272631657866327261206) (lf 8121032805) (lf 8121032805))) (node (node (lf 14161191059) (lf 3506559) (lf 14161191059) (lf 14161191059)) (node (lf 3288702993) (lf 1116987273641361452) (lf 3288702993) (lf 3288702993)) (node (lf 14966989007) (lf 855774098281185316) (lf 14966989007) (lf 14966989007)) (node (lf 13651122103079349665842) (lf 909828290536620064) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 120409073901723) (lf 116553870114827) (lf 120409073901723) (lf 120409073901723)) (node (lf 102816351084699) (lf 9150566945342316298294) (lf 102816351084699) (lf 102816351084699)) (node (lf 135254830104726) (lf 7453151215494289850380) (lf 135254830104726) (lf 135254830104726)) (node (lf 3227907) (lf 7453376411968333201450) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597603) (lf 3522869) (lf 1597603) (lf 1597603)) (node (lf 11208532131) (lf 1008926169741606923) (lf 11208532131) (lf 11208532131)) (node (lf 112713432342661) (lf 1103509461450686476) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892579) (lf 6051225691885624573972) (lf 1892579) (lf 1892579))) (node (node (lf 385041) (lf 3318163) (lf 385041) (lf 385041)) (node (lf 24741897609229) (lf 954857684640038952) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198019) (lf 909804099670196236) (lf 13893198019) (lf 13893198019)) (node (lf 16644907208) (lf 6051252716781923729434) (lf 16644907208) (lf 16644907208))) (node (node (lf 14295408787) (lf 85771235917852) (lf 14295408787) (lf 14295408787)) (node (lf 12550824083) (lf 981879283478380588) (lf 12550824083) (lf 12550824083)) (node (lf 6510223433) (lf 792727002032767018) (lf 6510223433) (lf 6510223433)) (node (lf 958517) (lf 7453232293481722200100) (lf 958517) (lf 958517))) (node (node (lf 88521223397525) (lf 136348770959412) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732412989545260630046) (lf 9150539925943575281722) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1558297154224275530) (lf 828747003226963980) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326221) (lf 909823887658270768) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (node (lf 88253503491431971867082756) (lf 136348502524004) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 113812943986883) (lf 134702523744288) (lf 113812943986883) (lf 113812943986883)) (node (lf 57731273252903) (lf 7674566191972782178324) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1433735) (lf 3285391) (lf 1433735) (lf 1433735)) (node (lf 103915460010125) (lf 954865381221548072) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082885) (lf 765694409152217110) (lf 114912724082885) (lf 114912724082885)) (node (lf 892973) (lf 738675007189975066) (lf 892973) (lf 892973))) (node (node (lf 12282159251) (lf 6711214091) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091763) (lf 102261292744756) (lf 105015777091763) (lf 105015777091763)) (node (lf 6107603027) (lf 891817188951375934) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 8560199067492894195748) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 1116992772475125814) (lf 1302559) (lf 1302559)) (node (lf 17248542897) (lf 1035937872303915080) (lf 17248542897) (lf 17248542897)) (node (lf 990912328639266970) (lf 720652912099065868) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293463) (lf 111063023157322) (lf 3293463) (lf 3293463)))) (node (node (node (lf 106507) (lf 3342667) (lf 106507) (lf 106507)) (node (lf 819750800901554310) (lf 9150359765465805717532) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333745223) (lf 134703329247300) (lf 57730333745223) (lf 57730333745223)) (node (lf 135805189808295) (lf 855765298966937620) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14026940557) (lf 3506553) (lf 14026940557) (lf 14026940557)) (node (lf 4228243495) (lf 116554944118824) (lf 4228243495) (lf 4228243495)) (node (lf 8707854109071898132620) (lf 909811796251590682) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976937) (lf 7453340374375221149722) (lf 7449976937) (lf 7449976937))) (node (node (lf 101165808386184) (lf 1008900883859898412) (lf 101165808386184) (lf 101165808386184)) (node (lf 1515703) (lf 136347495727156) (lf 1515703) (lf 1515703)) (node (lf 12544308436063486623764) (lf 114358336815184) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007229) (lf 1071957877524906022) (lf 2007229) (lf 2007229))) (node (node (lf 12819095707) (lf 954873077803057159) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 1117009263874310228) (lf 5033730115) (lf 5033730115)) (node (lf 15101321435) (lf 8560054939110678544396) (lf 15101321435) (lf 15101321435)) (node (lf 3277089) (lf 7674737355146901635140) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 8560289163674697580624) (lf 1204357)) (node (lf 15100813469) (lf 981901276059746388) (lf 15100813469) (lf 15100813469)) (node (lf 55530505183301) (lf 134703731507274) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025113761) (lf 909804096448970764) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 95118293049477) (lf 3277145) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745468587) (lf 981870487385358364) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 1103509466953613406) (lf 1663051) (lf 1663051)) (node (lf 66527500738601) (lf 7453277321781414592534) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 12013756563) (lf 136348770959367) (lf 12013756563) (lf 12013756563)) (node (lf 11879686289) (lf 837764095402262572) (lf 11879686289) (lf 11879686289)) (node (lf 16040714443) (lf 1044925282631090212) (lf 16040714443) (lf 16040714443)) (node (lf 2007219) (lf 7453367399271520305184) (lf 2007219) (lf 2007219))) (node (node (lf 8043618172539944263818) (lf 123154362794036) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 846779546229620890) (lf 1116992771199893558) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332287332425) (lf 8559955859918876213260) (lf 53332287332425) (lf 53332287332425)) (node (lf 3318163) (lf 8560199070791429079082) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3522871) (lf 2483134469) (lf 2483134469)) (node (lf 11476983971) (lf 1035947767908483083) (lf 11476983971) (lf 11476983971)) (node (lf 7822338331541218279556) (lf 134702523645972) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859747) (lf 828747003763834900) (lf 1859747) (lf 1859747))) (node (node (lf 647199) (lf 3490145) (lf 647199) (lf 647199)) (node (lf 59926403915789) (lf 1116987273641295912) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 747678911131074580) (lf 1679437) (lf 1679437)) (node (lf 15906463915) (lf 7010483408616565243930) (lf 15906463915) (lf 15906463915))) (node (node (lf 117108525670533) (lf 94567328481320) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387172460461703188) (lf 1035922479141126188) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123709085573321) (lf 101166882029616) (lf 123709085573321) (lf 123709085573321)) (node (lf 991351) (lf 7010528450110397169700) (lf 991351) (lf 991351))) (node (node (lf 103914386186381) (lf 918834388602028086) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819292335) (lf 1035930175722520634) (lf 12819292335) (lf 12819292335)) (node (lf 12765570287405265141786) (lf 7453178237092054122508) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260687) (lf 8560289146082511536176) (lf 3260687) (lf 3260687)))) (node (node (node (lf 188423) (lf 3227973) (lf 188423) (lf 188423)) (node (lf 94569074278532) (lf 1117019159478976523) (lf 94569074278532) (lf 94569074278532)) (node (lf 127007486189767) (lf 1103503965234642976) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563847118569510) (lf 8560027921910960783380) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1695919) (lf 3457393) (lf 1695919) (lf 1695919)) (node (lf 8707655931444491223180) (lf 1116994970222805032) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 891795198718820374) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941709) (lf 6494019610548032061466) (lf 1941709) (lf 1941709))) (node (node (lf 10805764233) (lf 136348502523944) (lf 10805764233) (lf 10805764233)) (node (lf 135802505339063) (lf 109957874253876) (lf 135802505339063) (lf 135802505339063)) (node (lf 1745107) (lf 936856483760046148) (lf 1745107) (lf 1745107)) (node (lf 1693419988130267224) (lf 7453250308979743342630) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 6375612447) (lf 954865384912748602) (lf 6375612447) (lf 6375612447)) (node (lf 12685025441) (lf 9150539935839179931724) (lf 12685025441) (lf 12685025441)) (node (lf 14832853197) (lf 828752500785184780) (lf 14832853197) (lf 14832853197)) (node (lf 3244315) (lf 114361558040656) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1155211) (lf 3457357) (lf 1155211) (lf 1155211)) (node (lf 8486322024707295297670) (lf 6863008536317934354460) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333810761) (lf 16443179096) (lf 57730333810761) (lf 57730333810761)) (node (lf 9076843046387410583718) (lf 8560199058696801173524) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11879587985) (lf 3375485) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 1117012562409111592) (lf 11879702695) (lf 11879702695)) (node (lf 5436465227) (lf 738678308946083872) (lf 5436465227) (lf 5436465227)) (node (lf 7449747505) (lf 8560199061995336056858) (lf 7449747505) (lf 7449747505))) (node (node (lf 50031738707987) (lf 1116987274648551468) (lf 50031738707987) (lf 50031738707987)) (node (lf 1531963) (lf 837769592960401462) (lf 1531963) (lf 1531963)) (node (lf 121510330671253) (lf 127552476479576) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153055660864929980) (lf 8191264187117543702566) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 14966841503) (lf 1035937874518523976) (lf 14966841503) (lf 14966841503)) (node (lf 97322144410151951708749891) (lf 1035951066443448416) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15101321375) (lf 792710506137124876) (lf 15101321375) (lf 15101321375)) (node (lf 3227941) (lf 8560199085085080240196) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p36251 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43b28cfc10323354676433887391fa21ca8cdc08305fa03828ccc367078d465e07a919580d20bfc0705193819a037c1905191869605328c7c29b002606023e1c7c3018546361588320869b032406d8320868f0d341a3904ca3171ee4061426584ca09b2473c90311ce1c5a8c4c381076d214646b8850a30f04340f0807b07020d2c0c0917b230b44543ef518387ea1404882c019018644143ca5181916e205a429c1e300f2214a42fc8eb10bd45fe11c82e090df21544374853876e060442988b70fc5449e89380c2859f014c167917d8472096a3ddc7bb018541ae061853920d61ee28bdc10d02890a4e1c08292a1c701a4871517980f60a4a8bbc289101a23d28aac73122a945d6092816ea2e72444421c903108545c688a87f4a2df235c40a516d911a21543db516b902e22dc3da51698e7e459e2f990a6a2cb01fc07a82d1225d458e10e81cea2c308ac316515f85fe09da8aec75b22b71da4477890312014566419880d91c22032871c2ff21c5455e2a98612a2ab1cfc3ad5153852a43e687c8812914b240c4525151828a453e88a881291e323cc47847c18f82030a448c9031121453639b8327067d427e1938384901f203c84f831aa2970c9c19e514983ee0f1a8a3c32d07660e12420c731064e0e14420890f11da1d6a8a2c51901c1450e2928604a28303c489251378e6e0c9c89b513f852a030c8828810a27b23ec407513b91d620120a3c05f028d053602f814ca27303bc0615137867a42f41c25135921e2102899c737067a20bc3ad47af91fa1eba826c7170ed241344725131a1ba1e1a486c73121ba43323d5c7ab121a1e1a879c71721e6230a897c053014d447e03d8061046a447c14a8803225b23f4408512b80c2447a894c1d90352030c04891278f7223ec3d6512580fe012405351238092012c0e947a190de030c3d087c28f7b1ef4061512187ea030c22787bd10d323ac4344809901222dc436511f846a09b288ec3fb08a9446e0269074a233021488bc51301c120ae41580c2a22b23ac3e9482b8fa623ac3de4799891219e20a6c0c30f7a1e643e9814c8f3f1e7c415511391f61f3a87ec05f21f94446185806906b609da887c8d70fc144360b18598a21707840a2480191f62002884c37707e1441e47e87dc90cb23ec432510591fa1eea3c9c79322071fc410350ff81d643fa880c4fd21ff0814874c0c321d21fc20cfc081033d43f608690fb81861ef487cc7990fa6051a87bc7d511ae201a87ac7f30f8f23f43e350f3921e2392878c79f101143be0ae83f084cb2024061879f0f81097612e802104c9068e04081a2a1db08d413541a38232068a875c31b01862094874c8fb0f71439e06490e581960f1a871c23704ed237e38287a78f4e237a870c023006e096a82fc04f20bd437e3c290dd921a1eac47fc8ff0ed1436e04081a2a0771cfc81d50d98eaa0ddc0aa833106dd429e2d285370d46429a41fc73b086a17a42c047a98f5220fa85ed0bd1081435e39d8762a1ab0904121872ca15f0eac2f690ae8d571ce43558760a1a705541b850d1813613ea867c8ed0f562434866c73f0f0d430e29b8610905f23bc3a7c903105d18563b48615218624021bcc74f0e721e341bc8762a197421401c50c980a6097a3d1c8a50f462444863c7470f0d20e64878838a18b184444890c3920622ea860c73b0abe17ac09d8582a17f243485ec90f1059421e19f88318ed2421c418475d8e621d72474c32504d20d42451c8e90e2d224e47988928fcf228c48787e6a177047c39650b980ae097a85bc8ab1182212285ac90f114542ce112862c8f4b1e9441e83528fd71fac858c8f3106142be110809b03a142b61d5877ea1570c1c157455d8aae1574212801910b623ec3c850a98dbe177c25a84f091b31e0c381890d121e2362853c759214b18442a9c8f111e622f22a4c549019a154a851c23b04720e7a833c40920cd42868508d7708ea35a23b3c78b0ecd428684b8d7908ee359a84fc8fb104942761d2839ea13703240668604a1330ea43bf509788fe11cc6b5509580d61d442344001800e000c000850108e611340a3909390d6424646b87d48cd711a4331866b0e59423e0f98604a11b034c06c8038a1171ccc32790898ed2231c843c8f31209421611d823d0e5916563a8859500d6146c23450838e9a1d82840c52501c141fe2f284f6a0fb1c843938596a0f71e343b347658e961d9283cc5f30c2922be47d88aea0ef179427d507580ca124c03950738c3e41c628b8550a0df019407d8072a0db01942488072a0d723ec442506986061bd2833c0850a3612f22cdc59b0e461652832c61d0c321dfa831c5970b2a1d448305059810a100c82c50618a2a01ac240840108d1415e28a9056a0bf019407e848f00e541760f9861f0a2e181282dc0650a2a1224234505989ae144c25e50578912154282ac5ed075a1dfa829c5ed0efd41462db904f8ed2228c826c90f11fd412e11f82aea0931cc43ad8649208f23bc462c9031189411616190438ed2207c4708906a0831b8c2f2877ea07f14fc2a380e0a07b1cc439f867f0d061a14372903b8eb640e63c2903791da40d6487890ca06704840ce50318e4e1c8c33f8679061a09da817c7310d5216943af502d8e621d0c3ae45658ac6159401c502b847e0c1413f50298daa13323acc7310eb1409e299853717c9) (ReplayFast.packedGroup 6 0x12a603e84a88eb71cc43ad475f8e621d7a2bac7350ae90a5e03d8296830f01e40c3464f8e66193a323c7330c8d1926399864891a71ce484148a391e6228a468c8f311a120f6479883c918f23cc46348c19206239243dc90310f51fa648187e88f2f23ac3cb489d91d622723ffc8eb0ffd1f2647587c890e323ec8c5479191f61e4242bc8fb10e1212e42b884a906f215c41b482390ae208a3f7c8570fdd22fe46088be91572304455489591822252440c8c111011fb646087ec87ff23841ff48c991c2234a43fc8e110fd22e647088c88e2f243c38b485590aa22e2450c8551141223642a888c90c7215443148b591ae22d244fc8d7113d1fde46b87f68f2b23f43ca485d91fa21723fec8fd0ff91da64858768920324243b448e592021da242cc9070ed11e7648287688e2f239438b43ff90b20ffa00cc79d00311e6e3cd80188f2f1e5c00c47958f2a00623c8c7910031468603091a0a217043402f910a909f0764427515f80d2457a8a5c737229547ae3a586aaa1af1d3486b50ab810642aa3b3c7390ecd1d9639c8764a0f71ce483d51e980b641b282bc0fd20ad41ce0809072897b021425e40af80fe02ba055c07f015509de034827684ff01a413f427b80d209ea13cc06904f109f6034827c855f020c157504b8106412a3b0c7390ec1160e39d858288d301ac23440a980fe02a2053c07f014d02b603f80ac8b131cec2c445858e7616122c0c73b0b01161e39d858680e7019403947638e721d8a819c08120650676040819c833702040cd41a18102068288dc04d20dd40ae07e911a9f0301a481547bf861e45120e6c06509fa03841878f810a0a143c3df40c3818607348f38d58901f203c14a51e782c63f028f2c2b104b522de66381ab196d205e03d8ded1cc60ad408581ab052e1f840c041cd818607347738f651f0a01e40f1838105ee08d414d8817116e1f8c7d381611e26213c0ae8e6a909f01e408581a7030107360e6884f1a79478e31e8038a3b720cc40fc8e1103d213e0e680c3109e34b467b91db198e47860ae8d4ea3b70bb411a810b1efa44960d38d0a909f073406181611a9d073606181cd02c63e9a0e6c0c3109e44948ed41cb839a1df40e551db82c63e2a8ebc6e305b91ee603087b9102544960af9124a3ab47540d481a71b2d47566e981ab1ca9463e03d83810536205c45b87b51efa000c0474faf85da3eba892d1252313058c77751538dbe13c2892c23505da44947be810b22a3058c0ad8e6ea24b058c0ad90419e2e069c7374faf81d60c6a7bec07b03c60e048eb8180909f058c7b647dd80f61fdc3f988d711fa20543ee918e90231e3c1d490408187213c0618f791f5e3e444088ea89ef739d47a9c1691f81204677b810d03c201e440882b1056609747a94811846a0bac03091528fab05ac7e040c381863b9c7b28f851d3e01e40f18381021a018417b823506964542061c0c30faa20447718e9d1be6039c8d58f110352214e0f1912f22e20812408c2ed00f608d44088e911b52078c1c080e7056a0a6c40b88b70f6a1f8c750816b1d2606a404780030301204611a807b05da079c1a588111b7e0ad414a91891025209640987d391d61f4c89748118696079c11a807b00c20bb41c091da8fab0bb47af8edd1d3637b403d81e30702043415a8297102e22dc3f18181035206ac78781651cc51f3e28687bf9efa12247bd40c390a620447718e9d03c601e4030804901e20bb4032912f0f9e1f5447d88d70fe220943df91ab1e2203ac0618205041a069489282b106360a1429780731f3e124c7cc51ab82d63e2a408c8111d2221348d580eb1d8946ae1a581e7046a0bb44268ec52356462647591891ddd46ae03d80f10fea204c1028295034a0ac4892518980c21f4c8e9917b82d23912426c16b1ddd204611a807b05da078c1c0829b1026204447588fd0fa61fcc426917b01d646ac1a59188a3573a840b58e92a2f7078c8978ea102d63a4c10281a702d238ca897c1e300c246aa429cf5f1dba3a6c0f1917b23be03ac7878e9b021a0e0407882ed225e0694429816b23a9477e08691dd80be43e28bdce9b021a017c0f18f5f070203c4176917b034a47728bdce9b021a017c0f1838100f606043ef87dd11d623f43e987f322f647540b582051e1d477687c912f80f601fc14d829704660ac48978f36a3b3042c719484f9ab247644278d2ca3b333dc6ac91d91a59476e0869151a2a20a6a8ecc2f700c2078c03c8d3d070208d414d881311d61f4c8bd8ce0a3af1f8414d516f8c0a43b62b385d68fc345bc3f0484f86963382402c1010a990fbe17b806103c64624876880511d6213a1f4c3ef0ee20fa28eacf6d06963a8243bc85510ed1f6e47d87daa27301dc07382bd007e023a3dcc8eb0ffe201412c868704d91e4e075807d2272183c3c987b8a3a704240a251d1806a11128e7c08103f246c28e6c4890b31472e17f8320a39307bc07051c782b616628e2c23704c1470e0a98598a38311842cc51bf81861efc46b88b50be946f6032804d00e546ee2908682a35704348d551b98d2223628dbc7bf018544e627f9138a30f01848c351b5891601ca8d9c1030a2a03828d8c1030a2e0382893d12701251f2e46b87caa35f08741f851ad80f605328d5c34b028946a607080f501fe07528d3c4bf0a9946968b8820ca3470fec25451a185e2)) (q (ReplayFast.packedGroup 6 0x1f0443891810fe20a5410382b121413c8e18786f4883713f428185010a0a35c46b28d7503fe01ac20d4f1f83b208d41748f2301e2331c0d3810b24123c7a791c0eb040608d41748f23183a331c0d3810b003234740299015052a0ac490180a68fff081c3fa87c922761e5c89586350ffd405e0a39185030540560ec8f27902e2052791c0eb04063c8611a92049d5f01142b981311d03474c3e24e7d83b239f40d3810b040e060c2f88e8103fe405430790169d0313f4070830f1d021414307901a9d03051c7574e7d89fa39ec28185051cfa3a040ff841a9e3f032406583c71e130d141ae837319c1374e022857302160c5e1fa81310f961e6a16fc00b046a0ba418b8f091e3e374c6858f17056a039c14a91810f6a05a416f4f1f850a0a0411a918b05d23c7c7038e6f056a039c0d5803d1d353c7e1748f21052a46043da8f2301de039c78f8cb71bc640ac7114f2382d6482a790c2b502d632da78fc16b1ad93c261428281046a0184174807b2426342c7848f171e4e03c4024807302d2058c81591e9091639547498f231e3e3c8408581e1242d484e90980f3050a0a0411a806105d201ec6a78f4f1fb601240b2815f00e640ac8f48e6f1d42122c7ea8fc7021607847e6921781de01148c1521382ce08d40b5816119c2331c08582e92426485618a8294a42707848ee520986fe1f860c087e1053548068428262a253148c20084688fff04bc098914b0ab21c5c416433ba032195c80443178676039c18b8dd30ffe32da792c3f5089d1ffe073816b1c0d0c5e19d80ef016a038c00587ff1a163c8c7928f0922520c5c4705129a0563c9c32b92089e4b08d417482b3052a204c78b911502d2058c72a8f251d251ffe07780e30016030c9008c1f1ada44a402987ff24260ac405380ab038a13ac1ec877ea427002c90080b5046a0ba414a8813222a353c0b38cc70216484a894c235242a44a4663521585d2347415982951026445405a810b1a9e484e0b0814719c148060b283172402002a908c4eb0155480611a82e9052a204c88a80b502be05ac7378ea11e4b042c0a3433b801608d4174833b2402374c68582b5052a46043da8f2505bf374c8ea82df1ca9480611a82e9240232dc15a82951026460488a87b524160564670920f83c248360868146a41732dc45b82df198d48060b2816b02be381c15a823505d20a54409911524010b7e01e808e85b70b7c3bd82da86770cec8c58d0b1e4b05a478b433b8016030c19d8d0b009203c48f88f091e4a450405585ed039e1dec794c25b047a1b32792d1f11e1208d4078806500fe0184174807b0562238414a912d23023ca4030807b03ae07fc3dd8f250a06143479192099e4212248de4f299e521f040f08e9302c63c5a794c4fd0dd203841878f28a40f1b4c4604019846a0ba415988e100320a52902c04901e201ec40782b12282480e05585ed0756073a19dc0c306760f446a751ed8802120c2215153910a14e23ffc05301e60b5c0e180a68f7f42440a347b98dbe1dfa00cc23505d2204c89d826b0e921ffc3e4918100c201ec02187b900310cee061833b02d61efa879d0890c991efe15891410566012407980ab038a07c403f8f4f00ca1efc7ed902b23d2454a20dc30f01c10cee005823505d20a54409911502d639bc085815f23da3a8200cc0430032095c12c81310c6a0cec369841b0c8e156487947bf8e021bf47ea87bf1fb939e673f87010cae39ec2448e78a40339bc750810b23db07840a3400b818647b4787800b1a5947fe158825ca3fb0f4c3bf400b80163db20e6c08f000a0a52005c1cd02d2002a8fdc1d90f66205e3fb820480170ba40758ded056a06a47bf81d900f6398c40b810b007a023c3d887ad0f661f243ed913d0fee04c40978183052a081c2ab914b001620b443891f9a16a17c42db41cd80fe03c40e651f781ee139c05551f58802110a8f9c6e105c13dfe01f82331d37023c8b58294839b03ac0ec82e900f6058c74d805f021a3dfc79b91bd039a43ea7bfc2e9056608cc3e7d1dd052907360e681ff1efe140c3e751f180f60acc119880ea3df44540a34405880e101439644ef80a60b6427780aaa3db030c1e88f6ca3a7444c0a351b586a246ce41c882ca34705ac7b6518fa1ba1e0a8c5c1652253059c6a75127835640a288fc1631d39447624591bca217220448050f98aae10742ba50a1834a029a841c75506e940a6085890486e74684403909122150db61b6872506e53df6404844e921f07a487c490b83ca43f2407c2e9101d2426179918e920f01dc893426580c20992420c7431081157607291288ab7156c2ae466b80d619aa2cac5950b2d24161798f7c852701ec149490380fa468a47ec509223923ee34290a091e7076c8e948eb80d646d2472c06b23652386178911e8c971ccc325464d8e6619320c0c079030109ae030826a812701dc049429980f60a6214ac07b0529060e03c8182831301e40c4445180c61142227c063089d023e03b808e894f01f4253444d80c6113222ac06308a9114e0318452830b01e40c2427180c209c2136c06104d909be030826e8293017c0a4414b80be052a0a2c05f0289129603e84a4812301dc048409580ee025246bc53520510d0639b8340867f1cdc19f43438e6e0d0a2bdc7350af515e639a85788aef1cd42bb433d8e6e0cf214dc07b0535) (q (ReplayFast.packedGroup 6 0x6406187ff009203c40ec80eb00f60bac0308fd720360ac48a080ab034a071c0e48d4685af0124078800b00323c8416b8285008a01cc7ed84911f8d14b600c8c350ffe30d400c800b05be14b415891410392071c02480f101560bac47081d9021a030c075807b00c23f5c6a3cfa11fb243ec0ff8c7b01e2019403f84fd01c20c3c7ee85051faa13ac8c24c35809203c416f81d901d6002c11a807b05d6018400c8f2105ae0a04142810b00e63d3c7ed849323d2122c7ea8fc723063f32470c2df001600640d281a722820ac416b852d0fff056c750452d83b20bac11a91df05290b5e737801985ae00642968d4702d237f47738f130352039473581d902163e5c889814702c63a7a297c2b71efd14b60b58d4680330b5c061800b1f72006467b82eb1dc636fc11a917b0a5303ac0d6803d1f750b6619383828033006469e911f003237cc69e82d9007a05a473242d9821a00646f981a91a7a07640758061075e0b6414082851e823e7c8158f9902d239947cd860f040e1fd43f987c9222a441c09788f303020c948a590bd07050c5e264809085b300646f981a91a7a076403c80eb04060bac03081691cca072c7cd8921062e3d0416c91bd14ce03f48fd8f990122183c2948efc85b304340ec807900e23abc7cc860f05b23bf218bc24b057a0b6c5314019846a076403c80eb05d6018400c8281050a0c5c01d852f11c214b415a81a9007a0a5440a912d23021fdc3dd87b5040e025429581691cf639fc3e7c0fd20e914be175823505020a1418b800303b203ac29787ff056a1f3a3ffce231bc605a48158e1d000600ec0ec820323aa365c0228e150922387c0008fa11c32388420091ed0882162c1a4c5e90b050c5e075834f196e388c6f1852d205638740ec8203021a387c3078f9302d247541034019846a03ac10182eb00c200643ff88e1062e0d22470ccb719c200f40ae8cc6869305a41a4803d0a591ffe00c823505d60d3c65b852d82c636a200cc23501d6080c17580190a5e14b418bc16901fa00ec83a82eb23aa0c5c3ff82b5007a238473c91bd1cb91ffe6cb804520be3852297c0eb196e0ad40d49015052914b60b4823503b201e4075820305d601848ea81cb069200f40228e1d1c2a387c3078001040e38643f8848510e214b45334349840647540ec807901d6365c73d82b5052a205489687f70a5e1eea18bc2b31efe010c6cb4019821a08d403c820305d601841a78c35196e05a48ea83491b2e03f400c8de3237a417c2448e151c3e38642b98316869f03ac0d48fba86930dcc1a78349021a08d40ec807901d6080c175806123aa1f847dd8c351c3a365c00c8e1f0c1e1ffa7ddc2b51d353ee67dc8ec502d633da7dcc2df1e2205ac69e4dd3a226483a005cedd00163d7a16bcdd305ae351a7dbc4411f6700dc1304f978fe208127abc60f040d3c260a390f704e13bee0a3841ba1221e6a16bcdd305ae34f216ccefb0a0201ac7cb42d79ba6030c1748f57046a106c07b8f090502347467b805305be03ac7d98fb5062a0a5467b8053183e0f4c16b80a7034a405216bc2d905ae1dfa7dac0f7039213a40544fb385d233dc66381a701d6405490a4d739f26081220dcf57046a01846e9841b0196033407180f31e120a041428d1d19ee35b46858d7303b23ecc663815d19c204340ae8ce105d247748ff82949f6707640d382e900f608143f888710a0214146b28d750cce1bd27d8c32d070a3e1689a88fe9ecb00dc220441b9eae08d403082e91ba6030c78482811a3a33dc6b6805305be0764077841b1add3c266e98f0919ed3ca6003844c9cfb1b7c7944dd381e2012473e8dd31eca3b9c7c28061046a01e40b58f1302d239ac7db81a70216417c0398fb1091201142b983171f65374e73e804901e2374c771816b1e2207640b481631cca3e6c74e81a702163abc0394fa18c16081c7c9d171028d3abe2478eaf1f253bfe405886f08a1374e1748f57046a374c0b58ec502d2058c7228eff1d22042414a81db23b9374e7ab823500c201ec73e804901e20b7c784828520be01cc0b48493091239fc80c8fff2016069c6e94f9d8ae6011418b4f5780163b7273ec0f100ca01fc0618e7d1eca3b9c7c28fb500c20bc403c8f9d02d605a47898e6b1f6e07640768f569f3b140c7ce81ff1f713e7627e850501c20c3c7dd4e7d81e2019403f80c31cfa3d7c7718f9900c20bac03c80ef1df605ac0b48f111cca3e6c0ec8f57834e183c77ec87122053bee2818efb03fe3e7277dc4fd0a0a03841878fa09cfb01240788e7d1dba3bf4030823500e605ac0b18ec51d22076c77d8eff85620acc12e8ed49df703bc174807b052a44b438087bb1dfe14042458efa9cfb0ba403d804901e2019403f80c300160b7c7848061046a080c0758281050a01cc0b481631cfa0a5415880a7015617b40e7877b09e209742488f569cfb07644098815225a445488787f71cfa1eea790c2df01d6080c790800a9e3f15cc098452f8a5e081a784c2df03b2002c0618f1f00a2057485080cb019203c4670810d1e120574670901b05620acc68e83c70746428e851825aa31706940a050a18186002c16f8f1f00a203ac0ec823500c20ba40b48d6f083642846b65185a0ca45ba850c15d19c2043460f805120360ac405380ab038e072427591fca03708d417487ce883701fc03d841b0c1e) (ReplayFast.packedGroup 6 0x241470880e51e35314672a80e51b2d22de11a80b101c601840b1804900e622dc73a8f1b1fe2042c0768fef20be12247f58f9d1fd922de11a918723b2241240bc52d021e02dc3ee8e1d0a5a08d408780b70fba05ac3f0cd592052331a3eec235116e1f741c0829b1026445489787e1102e058c82048b7834a22dc48787d302be353a3e9c2350fa6242a487c16102d6242e11a8d5919c20e04897914f05351f4e703914105620a544098fc10fa63a8240bd125198d1f8674981a71c651f7673a81a71e351e6e3038550821f043c005879b079e3e2a3cdc10f1f22002c69e852d1f163b8c0b48e650f3637cc0d583e11e22214c88f479b82d2399408581e301f601240b1816b00e63a74788912f1f36069c8898eaf0fe23d5c7cc46358a0621c22f8c06703f603822acc3db0efd112e02d8444839b1b7c366410f8a5a002c08781cd082f0f3c77741cd839a03ec1ff41cd839a0ffe1e78d4e839b0c040e683d507fe058c20b844b03b23c5a225c2f1046a3c5c7cb913d0ab1105e0b1841687ff0f541ff83cf082e112c0ff8ea1021a3c5c7eb8fa11fb114be286890a8a57444c881444b87aa0bc41ff83cf082e14bc032844b003a00bc17882351e9e3c5c12d82b11e4e0a52225c3ff0602112a20bc1a91e2d07361ea84170a5607ec032830105e208d403d806100fe058c07084fd1e2e07640e691b7034a205a20bc4170a570f3c703441787fe0f3c2958ea100fe019418082f1046a018422581ff1fb2105c2acd18d0529112e178807b00c2112c78b452b879e0ffc17882351c460ac414a8813222a4834750444ba202038220bc10d121d0ffe0ec81e11d250736032807b00fe450407082b109fa44fa087c52d05e208d403d80610016043c07d80f501fe040c67b8d591a1632dc72e8d6d070206a43ee87e105361f8c1038003225a1eb43dd852b0121043e296800b021e3bdc67b89090be236fc4268ec503ba3144178823500f601841a581851c8a00f40d688f302121f443eb90910f361ebc3e3912d21e246dc0e68091026209c415d84170ab218d422583ff10b117c6484884d1d8a17c476a8c1d85a209722f8c34b0faa06942f8812f85e208d403088f3008604243e887d70f8e44b4878812f052a093c8d047d585e208d48a082b1052a204c88a87d51213462474847d580c20d2c47985f19c8a06160b48eee821f14b4178823500f601842f887d51cba20946b98c1d1ab2342c1c0890512121f7414d810f0576081c40a912d221e1eec47f91f9030935ce6ba91e71d52043478d8e5d1ae535d611a9127230e39e2412c08705e208d40d491d51a163c6c1c0829b10264454897815b1d251f5611a88b70faa356489391871cd51f5641287d49ae30c0c1904825846a449c8c38824916f021c1788235035635946ac88b707020a6c4099115225e05646704d658faa0bc411a83810536204c88a912f104b057c0b28e328be314b4178823500f6018400588251c4239746d48d59196e342c1c0918700fe1f7414d8ce1040e20548968067221e1eec0c284fd0be235c40fe858f01c23594181850f1ae936a629682351b5214b40058e7f23ce39fc7a98e7f1d520bc411a8fc11cba01248ef82950562450405585ed07b6073a73fc235120a461c0858e79a2a238cc0b48ea09c43209429682351c4235644829187021639ae6708159198d3886412852d046a38846d4ce11120a461c0858da902b6365a710c8250a5a05ac71081c11c3b3f0411a8905021639ba412c00b0a5a0bc411a807b00c238747358e5d104a356465b838100fe388c14d82d5102644b488a87bb225e13f4670806701c207f46b885111bc635d2412c2f1046a209472e81a505e208d403d806122820ac414a912d0f7608d417881a522820ac414a8813222a0b5473c8f1b034e3dea73cc4fd225e378c3768eb102c63f72735ce1d034a14b4178823500f601847108d59196e0e040f1807f0536204c89691150f7644bc27e8ce11cc7019c8e44e218a5a0bc411a8e211c220e0414d8813222a44bc0af8da89c430bc411a914105620a54409911502be05ac7e0912f1d4138760d2852d05e208d40058e1d1c4235646858381034e0a6c6638813222a44bc8f08ce09c430bc411a8e21104b20947084e218606069471091409cbb078c0ec8f1a904b47541c0815b053620946d44e23834a45040538d0b00a2069c6634e1d9c3a002a710c2d50d95387618e83e11c0e45046a74d2d82061532296c52d1a591f8e1c082f30fb644f43f1801305351f8e1c081e3030114b676e800b0a5a3db46f68f5f1c3a1f8c0b48e628fc706ac08582f30702078c8938181045e08cc3f18f37230201348f282968a5b002c76e8f5f23463c3c7b6852d1c3b0f3c7bc4e19877a038270ac30103fe46c26fec1ff0391378e37a8d478c6e1b3261ac55f107d238630785388f830fd4226452d87020bcc0ec804902d2398c08581a70fc208bc1198f3705a2096a00cc6e105c5002e00c800b1f4d0d3e103809105bf1ebc3f9400b8032002c7c542d78a4a3c8a0e4c30f2101071e3e487b0818718dc33f4095a1ee09ba005c0191dde002c11a82eb01860ad414a91810f6a20543fb80e700f6018400c82df03b206a41a782070f820254020860709fa12fc2958fc71a9e3f5407e848f0a95030e00c8eef0032381c00c8d4f0a5a0b5c00182df0016)))) (q (q (ReplayFast.packedGroup 6 0xea42238a011d42297c39c859f0efe1b8c50b854914aa107c299900090fb111c43e888292b7256c70e897c93d718b431383f11c2a0faa4adca0113d6256c7508a5f0e72387e370877e9c3b28044f58447100a049452a87e1145e108470e49eb8bc6133c517495b900a049403b807b12b626bc4f58833105a207c89a8e3312fa1b5c12782c693d745341a189eb049e3b12441c7e1145d111e2238883145e20142bf8e2512fa1b8c7508a5f0e724264750878d14bd220e2238e2512fa1b8c40281251402220c525859f1e22387c25a8a3e9107133c7508a5f0e721e2c441877e9c4b2014209812514aa38764d786db00ee01ec12a82c7103a42c446383410e26193270bc07700f63872223c41300ee01f450b86d509a621fc4d7873710b110f621e8023088d201670b8a011dba28bc4028a4b0b3e01dc73c8dbf0a6e389426b85489cf3385c5008edd145e2014525859f00fa387c50b85310a92404a70bca011dba28bc70b842114a9385e5008edd145e2014525859f00fa01dc7fe8e170a6e400426d85489ceb21643d387089c3f01f403b8e1f09ce14dc8094e4581ee02aa6dfc05509be100c21f487d8e6a01dc03d86d71cea2162402ca011dba28bc2678ea114be1ce43c588050efe21f473c888380f201dc71983ad1d5d21f67508a5f0f16280476e8a2f099e1ce403e807910fa36a451f88050efe220c6df8a169c4722544804dbf8e9a159c2fb87d50b2612c425684689107133c7508a5f0f1601e403e8077083a134c43c8883226a1fbc71189390bee06c41018626900b280476e8a2f099e01f403c887d1b5228fc7508a5f0f161b7c2fb87d50c46189c289880490fb3b7451784cf0e6a22ac7508a5f0f1621f4368890090fb22b442588ab1c89133e2678a4b1d3a17942ed85e7114e285c51f8939112610742ab8dbf0af1133e03c807d00ee167c7e68da91d3e28fc49c85df142e14c420e84cf10fa224c6df857a9f9b01f403b88a910fe3f3451f85df142e14c420e84ce9f9b229445d859f0be6430a76ec07900fa01dc7dc8a3f1ef617a42f18a17149614c42dd88a910fe3b727e0c5f30c253ee62ee85610b053a867dc88ef1d413eee38986469f7329547d3c6d31f3f1cc44604f9d9122231432387110ae939962b085869c47388c7324f9b8daa1e727ccc6d51be53e5e03c80771b7e06ca7c8c75506dd3e2e2af85849eff1e3c3114ea18e7e3a843ad4f7b8abe160a7bcc845216245327afc75502aa0dba7a9c2a521393d0634b875a9e6f3c4c2bb4e2380f201ec7114f27844a0faa790c5df096a174278dc7ed12013c5e3aa81550b2d16ee2f985ba9e27225447b875c9e2301e403e8da91e1f155c4538ef7912615da777c73f0eb922f645d88bd11223b9e47885770e1a1d72771c5351dbb1b542684ed5827e161a72ac5670ba5391673f807900f63954722877e9c6701e403d83a51c653b161d2897c842b088c10a80e09d6304ec2c14eaf909226bc49c87ed1d5304b40d94ea18d4a256a74ec07900fa176c2f18e9c9d3f01e403e85eb0bc23a7651f8da9145d3a6e36a8a169d271c6c3644e91854a1b2273fc6d314a939e636b897c9ceb26bc40f82c7049e256a1c3c8ff064e44d41c34e6fa2b61d62735c9010e6e26ba732c3a713d5397615283989cab1cbc4804e45874638ce4f58e23935e388619383869be701f403b8df29c3b0b1c128895a9c23456c3ae4df38a6a13426dfc12d135d0e2619683b3071136a62ab85bc9aeb0c1c1ca91489ae70184436886921e21ef4007826c9adb01f428588709acb01fc07980e09ab317b485783ab01c201fc0e84d4f8bbe175a69ec20505be023a685c0550151338602b8260998f1ebc43348fd80be23f4849814498f7444c3d64c51835a023a487c6370d8d242e2f381d49213012405449058c02159c2e848b783ea04640cd484d8dc613e2412c5cb206518ae06686371e451896315876f0c49205e1808320902b023c16f8206902703ec3ffc04f20d91f760f3834b02891f562b385db0bee17423e9c11303da06dc0cd467385e208d474d452d81d201042648092882f066c0cf81210ba10ffe081832087bf18fc8f1433b8cde19cc396410f900644b414d400b801634f4005810f016a038c19d8f1101ca03b46f98f9907be05a47c543df9e223b8c732810b034e3e2c024816300e63a747578f9a8677002c8d5418587ce0f7c3bf412f8a2a11a2005c10f0a5a002c19d8cf7025e105c77b412f830a04bc6df80e5109a3b12097ce4501c6213476287d5034a314476a8909069604ba19dc10f0a5a002c3e9833b07fe1f7465b80e507aa342a3eec16902ca1f723f0c55f0b010ffe19d83ff01c60f540b48f1701da3f540b480511f6a0b541e583d718f61dfa16ac2d524210cee19d83cf07aa1f7670380e51e2d0cee1ff807f060208d405c80b5016e038c032804907aa0f3c78b807308d605c40fd87e11c2a23943ee84931fb239bc15881a7052a204c40a88690fee082430590090676114a3f0cf1701da3f523eec049228202ac2f683cb039d1f4e3e987dd0a5a043c05b87e1102e353a3f0c1691f82461c3ff47d38a5a043c3ee88b71a9e02dc09287e1104a06940ad87d2916f02dc0b4881782ba242a3f0cd65121e353a3eec52d046a043c05b87dd0fc2205c48288b71c393146024916505a2480a482cc510216) (ReplayFast.packedGroup 6 0x39c43a1832d076643343d2c7a512253cde88f8ebe9ce31cc449389c302f6155c8e985b90b4622ac4de89010a821b544e04641911e3dec38b89db028601fc040864102c23cdc8ea8fc31ce147560a18f7b02c2475479bc927126624bc2d091df075e3cda8efc743065a477a320c88f1ef61c5c4ed8641124e3f0c0bd91d28c833dec32091d582860ecc8ea5125906e44928e9c07f0102474c72446418e860cb43988933125e24942ab85a1205a23bc3a788e71182452c3208936a3bf0d4c3ae91dd8f5223e28ecd11b07e147563a1832d02f60e143d28844a3a73b240d68dc2911f033c06883c7111d46ae016801d0281382e4258384911f049473689db0286223c4e28e0b1339223e8d589db0e2e249c0bd815b02ba223a8e4c6db139d46ae0ae871713b6050c8d5817b01020ecc77551b38aa213da8d5c1251c1624928d1c327210d46162f783b31219460e016801d0e7605027ebc5f30b7139b6042808121d9382e1d9918c911f0204678471780fe02047368717230a1dbc3b88fd68e2f460c7058731019e43044ed814301a60344012807f01020ebc1d5821d1ab23e340e581d1024a178438b89c3139227044e285570b4215dc44a89010db2273a38bc731010a020c1968743231a26644d1899d0aae16842bb888f0e2e468631786cca31b1d0c196833f23660d4a8c4ca0d0b42281a8c3ca210b4228e28c2c3ab043a0faa8c1c07f01021de43bd8fd783a205640e94fc3938616844e44f8d80fe02042f3821f03a13cde04180811de23e341c08fc29c170eac7054e6d80fe02040b0815d0395382e4ed821d218201fc04081cb03a204940ae876f0bda17843b18a1d148628d44db8557229a20d444a89e18af2108c52d49db80fe0204736892913b605740ac89e113e21d8c3b7877103a12786736892913b6056409290c113be26e403f80810e86382c0e885e10bce27844f185570b423cda705ce6d075624a24edce6d125243044ef8735137201fc04180810396058410f89e313b61dc41d6896b0ec627c42d0902d1c163e3447782bb1181276e03f808103a61dbc2f689db1fae27c43b1c74d0ec53f5e39a808500fe16848168e0b1fae23bc26388c09b8306b40d38dc09cdb39b406980d1010a020c3b6913f9bc61b2a451c8a3122539b64dc913f229227c43a181431cda0ebc4a286a50eb623b441c8353064a26228c0c3130e0d45ee158917181a2031419051518f4e216277bc5a10aae3bdc3ce514f9c4615d2783c77d07e139be3988e6e9cdb44fc8a489f1137225148a7874300fe0204783822b02b2278c7368e709e0f26244a2801d005e0fac1d4896b04b6093c783514f928a01fc00e802f0102080c1f583a9131225ac12d824f1bbe06a476951498e9a1e343b1513f82ba058c0b08081227e452465e8ce78356339a8a4c07f195144fe03f913f034e06a4651513f80fe020489f81ad194d44fe0408cbaa24b23e43ad511f9c8206b46dc510f834e06a46c84dd78356375a736c7310b4a16844ec89df1f1610d44ed89e70d3e1b648ae4e039dd6380c0d58e6c9e2b380c0d48f149ce339c4880cef10356382a87dc305047e09e2861c2ff20e942be02a80aa95c72bdc576841f15c5428639b874f11820afc1a15081848a091c3965075846e09e2836c50707f611548ce84a8a08f040c2a750438a160fec32c8454a0831964229502981ce03ac654501b81ea0b34055501983ee0e540cd50158e8a1e12809c0ff201707c4070500983e603827ffc2fd06413ff63698a2e9fe3155c2dc4fef8d2e193c823875a881b15a42c6840d0e593e5e0338f969fdb3c440708081073d3fae26184c11b253f763828fd98f4e23d27e6c6cf0dbe12f27cbc06b0b3537a617482eb1bd106060f0810d03013c7e0228f1e9e23020c18380e09dbb419c762c6df0d913abe18582769d4315cc2d34e9f821204346c14e9d80be43ea74dc109035607848f787df030139fe02d8038813b0c7c1d486e3013a0b8273cc2e904660acc14a4e6b8a1e194c2274e3381be033413c802100e5133e28d84ce9057076c415814a9c4b03d40554e1d87720cbc1cc4e17876640b481b878694bf17b405281d494ab292c564869b16ed292e3528697158d28fe51f83f093d708ac2f189ea947f38543164a2f8c62192250bc8c50c9126be2f386269273178c2c0487d8226066a223cea114be26bc223878b145e292a223c9af142e1fb403b887d127201e40d882031156111c5178a4b1d3a18b42a08e9a942f26bc45588810fda21f449c807900fa01dc0d88203088e28bc5258e9d0c5a149c2a084d1142d28be3f6807900ee21f449c81b3024a22ac03e8a550b7628bc7dc8a3e94ab21f47cb8938935f39fc735487d90fa29543688e6a90fb295436889af1496179c223887d147e01e403e8077110222ac6d48a2f0abe20fc2c08a170826134a52acea114be26bc52585e70f161ce485649af80fa01e443e8a3f0b7642d44d7873714aa280636988fe90fb3a8452f85e107561ce443e897d8f1a1dfa4adc561107d21f652a86e110f9220e2b0858090fb1ccc368904312fa1b4470b480581ee153a223cea114be1e3422344cf881211a2223c805024a280403c807d00ee256c5258447099e28bc2f585dd127228fc2dd88ad0fde06ca223c4471d42297c43e8a2f0b021c8c358876090fb256c525887d12fa)) (q (ReplayFast.packedGroup 6 0x38e471e82811c6d23e64b3812d067e20dc47c875c93b325a43a183ab13be36d44bb89710b421d744778891043a262603f808103a2072c2f081251d1a25ca263c0d1005e09dc4a1896901a6033c012808107c60f3c1ed83e11312131c4918d5912de273e36c897a898f1b44042807f010602040d28953230646ac3bf8e310bd225cc4b7817b1b62131c0054989928603441f083db079e00bc13b8969065a26244918953024a1cc43ce90b1067e259a4c4c07f0102277c6da81cb12ee25c40928ee6928726244a189cf0da61cfc72649898e861cc44c486d11c9a23044ac88ef1e8126261d4807f003a020c017910e92a737246e6838113b5253e03f80831cee0b6a4a2c649106722e441949299dee2512144c92b12d6253c320837d0e2e26e44a9892907521d0c068807f010600bc0408277128a1a9477b88f5101a262412586e105c20c4c1e783e1051237344ed834b13c2069c0d58da493130ea403f80830031253e320837d0e2e26e4495896b12a60ea43a19183235625144c489e30f1e178c4a7877e9313251409289d911de1d3c4c48ddb864a0cfa4a9c9df1d72278c1258953024a26241928341106e23e44ec894492a70ea403f80830102072c0e983e10ef20b82495c37d0e2e24ac4a989b89b6b01fc0408d398bd627b609d81d293bf0eac7c649d98e8640b4817875b0b42276434a89df13da157c681c7512381266636d89e692a725143a18989049e0c94782833c929f1b44726494d8bc63dea4a4ce4b0352361a250c4a109464412495c37d0e2e190403f8083010226644958db51a0624844a68dc9235638c42f4894f129205ec0468db2929b24841e8816b1df205ec4a785dd0bb646ac4a689531d1616847204d03805e0ac400e825b1a06020c0408ecf1bb602040418ecf01a200bc13b83cf07c23772681c0d1005e09dc041824f1bf638ec691807f01063a5c66b8caf079e0f8469c8d03069606a44934e3b82d605a46e489249bf70ac406880c500fe020c0408edf1b65376e688816b1bb5378639883b3207536e6352869712b136d606882b1018a0c846da4db19b4636c41a58db893b701fc04089db1b9936d6495877d0ede03440678db51c75211642283849b6b0ac403f801d005e0f446da83811bf6096c6f04db5856200740178db49df3020c0408cec9d2f0a0469b4e8b810634e26fdc2b7056637ea717c831229524ae1be871713320ac400e802f04b624ac7454ddb81063cec6ed83151241377674b8ddb124d24ae15880d1018a0c84736892b0e8638bc493492b810a020c06980d11bba24ac36f913e925724ac0bd8a089bbb1b7477c8ddd14793b46477874f22953a2e158801d005e3a2c8bd8db59b6a096c7684e8b81a20ac4062807f010602046d98e8b1d9e3b7e15e83211dbd36d603f8081056e0acc6da4de19bc20ad47a44f33924224943a1824f22963c1641b88f91ded39363988f32908b21144788ef69c770f1c1f64dc9810638ec6e481a9035639326e4ce3b00fe020c6c581a71b91376e03f80831bb606a47824ddd80fe3be4498894f011a0c541288ddc9df31cc477c8f3792423cce8ad8ef69df301fc041808102f602347688db5056636ca77bc6a50eb53b9e39885a112021e7444a8ee69d9b1b6c50949998756034c06880cf004a01fc040821d1f1a072c0e88d59024a04ec2f08993229a20d441b8895133246245038e8d141126663988ecc93271cc44d189931332267436e8ef69d2f3cfc74b834b1e653bae34d86489d9b1b743b44e8d8aae15da728c5770aae2712718c085010217747754e2f82f62712711c7d5138927867178d81035238c238bc64113e2275c38b89e1127a05ec5218e230bba28d44db832d010a0204096833f105a40d42b385d907663be2711c9f10c821c5c4f0893d02f63cda4f0c9d713c23b341d5832d00fe020c04087790bd617b451a87351d1a260c17083e1039639440929087136d278603f80811d72260c76685eb0bda178451a8a1d14861cd471189e1024a08740e549e18aae2782711c6dd1c453c562bb833f112f20dc44b4ed180fe020c0408daf1d9e0ad47684eeb8ac2175a766c3ab00fe020410e81d09d730eac03f808301020b6c17183e10ef20742746c2b11d170074017825a8e2f275c068801d005e1c5c13b8963136e09840408a5b04a63b341a58e8c9c070d2c66849db9c720d2c7178e8b035a368a38bc963136e44dc1298a5a8c83034406787170c82276c1e38eb9229224f403f80811c063bac0ac8f149d730df475c893c8cc319843964f379cda290a77cc5ef218d3ae60b0815d1b9938e603f80811d7238e40d68db093b719044ed8ef90f1a3cda77cc9db0c823be288fc8590f4e1c0a887c26105c5237e46f88589df33be479bc3b313ad3be61be87629d77216445c86469c7701fc04180811b663aec0d68e3a8c8319043bc8ebf8106034c0688085227d39de00e802f04c139c68ee875a9ccf21643d387069ca31b543698a129c2702144b987d512ed380e03f80811c05373603f8081111f373479b4641819e39b438b89db01a2223c3208931078e39b44e28f7b0766384a720c07f01060e046fa81ab1ccd384e03f8e411b9a08ac8c38e770356384a6e6d10f1ca206ac6e64e4180fe020477c8e411b72461c0d6822b1d7d19064478f7b0e2e276c0a186410f1e08ac31686270bde) (q (ReplayFast.packedGroup 6 0xe24c9c5cd20cd26261788270895b177c256890492f7078408681a7202d25de078807292e7188c7cb903e92e3044c86d496f874638724b5c06700ca25a6115816e92cf23bc462864683631f9c0d8495387461dfa499c55f12631d54396492b8f1e4262494c70d0e1e3c52314c5e70c51249e0f88f10923f07440e78051015523e625a84f891bb220446548d78dba023441fc85910fe13523a4d0b1118e3eec19f47178be616da345d10b11ad128e1d686e3014a0b82250c01f23a10a4602a80ae851f02140418d4682ff1cdc717417d918e2372095c78d11a504a6230867e8117258c34d8a5a8017002c09489f113721d0c494873112d626648ad40899f1e383415a8fac8017096c044878f0ec602244ef812b0016096c4c1893d011617940be8a431c6220fa0bec9df127a05ec4c1808500fe0074041802f01021b7c52d907f0d9a150431b8a0514c21ab434589b704c6095476c408b80fe020450e808d01161d24521408b94b6287406880cf00fe00c400e8e31146a11141e384230766383a044c00b0252096c2518717143a38c45218983123e021403f8075003a020c017808114b626dc13182551da6377c7a78f3d02fa05fc0458089051e0a44250474982f636da38bc0d3018a021403f85e90dbe23e2251c00b0252260c095832d146a1cd425187170dae021404186df0d9a18bc31b904d0e92298248ec9b7025a24f238bc085010215542ab8d4f1485128e06980c50a9e096c005812914a2287451a8031003a14d452d844508463f2220dc2510c9d0afe2998702857735c41f84289805e09da095c00b13ae04a612d91488017096c320808505120afc38b800b124e272415d8e231386472448e873100fe01d4041808102f61da447f87ef216a36a449589c1011a128c6d98da3036606c4148812b0252106c479492b8bca20fa15dce31138a05ec042807f003a020c0408ee11b6e023415b89c11cfa3b4a005c64104b60a2415f8717001638c449582bb14721b5c718899d0e621da441b914d024a24be115817085771cc4068807f010600bc040817b065a3b846db8e8f05761da44258385069609dc76d492b92861d0c3988f368b6b08ac1f8400b85120afc398800b14921b6c3b4883712a6268a005c289057e096c38b85b51e6620fc005877b0f1e096c06880cf078e08ac1f5400b810a020c04086cd0e4e175c005483f810a01fc018801d0dbe25ea2dac289057e096c38b883f0bca176c3bc832d0e861cc400580850106250c49789310aae1b34317904c80170cb43a1873101a2021403f8083005e0204366862f0c6e09fc005892b0dba02343ce904d1b6e231c2da8a21147a1a5c211864692573b34503904d0aae282241fc779065a1d0c39880850106289c41f85df1472155c3668a490c5e1b6c826483f84b624cc506808d144e01fc018801d149211142118e048e2f277c4e4883f12550afe144807f01021c5c15f8967075634e24b3c2890e2e1cc44a18769106e24dc492895384aa452a4a1c6db126d23e627c89db09ed0afe47c82bf0c0e24aa49fc5ed09ed0afe12d88f90e861cc403f8083125e1684492875d11de1d3c460914b057e0ae46f8492b865a1cc406980d1019e009403f8081075608740e881cb1ab217840928993067e20dc3b486dd1d9923e6303873100fe02048e48927075620fc7e189c31202225410e81d1039617840928e50907f0eac6da471785121cc412d86410e2e23e48e489c30ed238c43f789c502f6157c495855f0e7601fc04180811b863b9404682b5056e27047748ed70bd220fc36f8185223605d2495c5a5137a20fc4e0808d036606c4092820302e123e638b860705121cc412d88f90db61da4460884b11de24ac816893f230e05ec8a3493f810a02042b391850bb124ae71886070c82034c06880cf010a020c2af86050b2e41f43a886f50d9d23e63a1873100fe020436b88c111de1d742d28a2b13fa38c42af8a3d107e05ec509808d1b6d1c5e144873104b6168438b87430eba23bc36b88c08e2f168403f80812392440477344c7918223bc3af428984b625a41448971098e248c196874300fe00b400e80810e2e25dc4b38141025a08ac422ce4f1c7e06a46c747178e62021404185a10eba23bc46086d1139e25bc38b91a111cd1c5e04280810aaa155c6a78972898f1d0c1d589df12ee131c2ab89e30bc225ca263c5a1010a01fc040875d11de23dc44888bf131215dc2ba8203024a185c0e985ed12de13242608e06851325a412d864101a201fc01780811c6225cc13b893f098e0a244b4832d0e861904040817b1d1e3b6c1a58844898f38c44b9832d0e6202042f585e9124625bc0bd89cf1d1e3b6c3b4834b1c150a2649183ab13d9096e320837d0e2e24ac144894312d20cb4068802f010209dc26389d91246096c47c83c907ba259c4a9812502d246ac19f8e31105a25cc89a817b070a380c67548f9927e0cb43a188f912ee1e3c4f08e4c93c7021404085550aae175c4b949e1810a01fc018801d0da2273c3bf896f0e7625ee27c84f70a82110a47cc74301a60314042807f0c0e25ec36889cf12de13e427b89db12e2168447c49db886a15424bdc7430e622304477875b0d3e25ea12dc93f065a1d0c12d89710bd225bc4e78e4c84b7248c49f801d005e02042b891ab11f216844bb822b1c26096c4b3817b025a) (ReplayFast.packedGroup 6 0x28e26f4c1db1ba304240a34db383d2051a6bdc4d720b2355e7dc843e9a9b152c4a6843e9a1307a40a24cc59ba232d630f8f969463177c27b4a1f85de35b2496c7d50339070e035806500ba35340e18d688fbb06b407280908387070c2b8806b00ca15cc6628d5a838701940358067024a03540138a310fba32d40e18cf5033a06e40b741c380ca01ac0928a310fba32d460d80c70036070c05480a71a5624b46ab86e31c26287c0bd89dd074a34226abc06b00ca13a42768d3b9ace11e46ad492d9c2624b2695c06500ce45d20e1c06500d6019c66f810903c2051c3e887c70fba32d409281a5026201140218d5b1a36070c0b744ef8bd63dea0e1c0c709de01940358c1b038a070c684c3e50efd1f76032806b00ce337c08487dd19ea07847408d5c8fbb00f4032806b00ce337c08480691a560354013819d21b6069409887c50f92444c3d887dd028e355c05a81db072a023c6848d3b056a0f846a24a3180d6019c7dc859b0bee351c511ca230b4a28c26aec03d035604c26a9c1311aa31f243ef4a078056006c2f18a069a9706b41a74d49898a02426a1c03d01ca071a697c5e90b1134a623a8e229a471d442ce4d07857a024a2acc5f510aa1f621f1c3e30ab1340642a85f499ff20dc1a1405d80ba17bc7cb4cdd8eb63326417833e998711dc23e8d5a996f01ac03288fb196e11cc6bc4cb780d6019447d8d7e996708d41324caf868632a6419864e994b1b7c2a647b585e244aa34ec7f70419059e06c80c71991017634e8cc308d601ac032805d0f6a32946b48d6708f2059c6ad4ca58f6a01942358ca51aee11b40b38d60994b1ed4032846b08e611bc6af81678f1e059a51cd0cf22a9059e51c81670c5928e6015801b0afe281e2f2843e8f6b01ac0328d4d1aa611cc6a8405d8d3a3e5c03380650c3e05d423580d9018e01742a6461d8bee416226ccd6b08de358a02ec69d19863e5c02e84d900d601946118c1b08de306226cc46b00d6019426c8d691ac211c43da8d7e89b328e430f861d0c3211ac035806509b2356c23e8d6b0f6b0df435b44d988d6035c063806900ce019423784771a5233746838d191ac608c40ed87b50efe136437184eb1aba1ac41908cb300fa141c3288d4301ca246e1408a068f6b1adc1d58027003636cc0a046ad8abe24e202ecd2f19861a747cb84bf09ae139c272846b1af61ab402e479f8bee067202ec61f0c3a18644a9879f00ba1864014892b21711e7e035806520ca0f6c6a58d4508ee352202ec31300ba0c6e1d482e480bb32bc032902901ae01ac033805d00520abc48d8ca519520c6c68d8cd319fe34740ed8cab0a0e43a218dc06900ce019401f80930f661ed43fb879f06360a046808cd51957076c1064ca980d2019417582e91a453296032902900d601a4033805d196a32a46558cb7195a32946f481db0502141c8754caf81ae019401482b1055e387465582b3195d38fe8928dda8d5b11ac3564e1d856a0af468846ad9b9238746d986ac9afb32c46898d37856e34da6bdc02b00361cec2214cc989ca1532510c0d7018e0c824e3c32f0735136606c80c709b2153234ec9c71a5e351c34e8a4c938f271c6978d47149a11ac06c80c700ca288c2d18a211ac211b46bd4a219a5e351c5268a230b460194235806b0826288447d8cc90ebd271e6978d47149a01ac03289c71446168c6b449c79afa01ac0328d691ab611f44e34e3d8bd21f826becd2f1a8e2934662869d948a1a744e34ccd8e1e0cfa4e3cd2f1a8e29346d8899f0eaa45544e38ccb91de1d3c6ed4cc588d63722661ccc300d601946624cc991de22442bd4cc380ca3334665846b0056006c5108cc9198611cc6be84429997019c032816f0c3e332c2398cc89c7721ac43490910f7a00340a34d2f8c0e14dc23580d9018e01ac0328d2f0aa2359a711c4711abd35ee2a88d769a5f11ac06c80c70aa234ba699c7270e421662675cceb1a6534be29b8d4701b2035c03480651a5e35dc2d28e2314ba196437a8d7a9c731734302455d80f21572400c80104d9388e2d2859f146238763a88db08d031d3c1a1467d8d021c8433e4e138bd23dea707c46b1a8e1ada705d0a50ebd37462358a20838f06b40e34dbd9b7a3b0c0d58dd09b7b06b40d38dbc9afb036403380651afa05bc7dc908e9c071cfc3c14dfb896a1b1a6f8c34b05ee20aa6eec6e3014a13ea6e6c3fb0949339e0f090fc92ff25fc4d9825514ad32f64778cbb8e9e0cf2653cca7197a328c0d48cba994f329c6738ca8994f06b40d38ca6838f02440e3813094c30e9c530441b8db6106a4a3c9bb04d2251a661c06b00ca33142368cc2998f331c0484dc98056006c2214d7d80ca35f26dac06b00ce16626b8c0d901aa01ac0338d709b671d346d8c06b00ce36962af85989ae316646acc5670c09351e7cb80d901aa01ac03386050e9a159c2cc4d398dce1e0a675c2811a95297e1d68a5e94c317840c981ce94a334041428d0494870e8c1f64a3d8bc21dfa44bc897229928e600d802904c1288606c80c70aa128363bb910e9413008413b4a0785d60992502c5e103a927b61fa846f0899278e11889e185f209b24ecc52308d1275e31b86ce939f1bc431b867893930c2c8cc49c589be270e20184bc9383042c0d58182937b172c86d49b9a1aa09da4d1c3a720a526762d981889333031c062840300b2))))) (q (q (q (ReplayFast.packedGroup 6 0x40b2913c75108c2164a90bc741242d4896192833c92cb17841d3896499ff33fc3b4522387460cbc1dc839aa443168409691a0a43701744dd521980a602a2466c3252431232e46588cd106e225490d834095071684541521f8b42468649491a0a43b2404418833f112a486e38a85789c7f1d0434a8e3e8d0304b44948680a433092c19e52178d121d6a4b3c6d912cd40ee81d8578a42b1cdc7085213873207dc0ce5089a112192265ec3251979484605182e0a4171d443965209a29a0cfc1928b7ea40b05ec54846818d021d723a4c7490f39480e36989669dab17a421d8ed4a3ff1cc43998b768fa71f4c3134a0380ba280a8fec7310e6e26ca8fdc0fd00e538860bc8e20a2571b4c89551f9824a0cfa2a1c54301c147be2b48038a3cf05542cd51e5842203828f1c10103a147863a88592a3bf1d4434150bda17a0b628d1c7372345475644a88ca905f45344179154a09f413c6d450178d1e34e4489d0171225474e2b58038a3a31c9c3908592a397376c85f8784a39307d48d5c119033946863ae904191de1d3c4489040999b23043ce88ef216233343ad4f1b9e3606d28ccc12d0685462602682e49a731d1469c51878502196a8c2c21706fa0faa340c68111dd460e4528716a2f7155c38b517580720cdc78ac56b0e5923ee47d8f14a2b7008c130497d863e0b923afc73912f9154e2a9875ea19f433c3ae512b8d2e131a887c43709f5332e665902ca2170c940968cc920594416398873516d540563739014a20307b407050fd918223bc8aa482b80be20aa4c5c05d131543a634b8a92a133167c2d08a92a12f167c2d08bd8a0a723bc3ac504b890e1a0c357502f8226050262fd02f0c12183c62f50418aee40ee38a833ea06f1cfc708502f98ba183464c50138b3e16845b04e178e8e385a40ac0e510293e860ef8fa0901f01ec40747a18a1a1e824b3c68912cd352e0728d4a941b1dcc5064ffd8ace3c5a47ec1e911f914a6174852888371b4c20d41c980fe0722740c6e11d0135760858d5c9a0f00fc683499d83ca267247cc5df11f124ce39d8932935f087c4d74fb58a1e410218bc0e9062d3bae180901298a300f4628429385e60a4a481c50712053ae6398903a92db17844b64df389fe3ae2537c1f914dd37760fc8cc4838725340e147dd807a1f7251bc5ed1bb927260fd89c8944b03ec8e549bd8d0e3ff216ac0f705a923ce02f88f291d703ec47549a183f226f24cdc78b0ec525de0248976932f0df48a4482583f220924c8c0511f692636182904a92eb11042c0496d832617524b2c1930ba61cac1cf48e380f201ec71044d38a4a0c2407044d18a6a1842162c2c50e6e1b4488586d10eda1de416288e300ee01f46f984d309a2149c8b048818456189a163c255058d134e47187790da201f403b807b0dc225d45238255058e207440d8821216242d444084d30826108c51289650b0e04941a1496580f201f42aa85610b7a28da4a0c2250c5124e611b827691c7238c36f8a1091c724e437088e292731b4403d807704aa0b1c41187370ed1238e36f896c8837094c77542c5858a1b844b2831512810b163b686d112820b144da86e10dbe106c4b289a913222074128869b118e28bc3278447083e47ac4c642c5858a250220dc6d100ee01ec81742c58d4a1b4403c807d00ee01ec37086df12ca26a44c88251058a207440d8823118e42d4471841b0c921c2420984230e2214d42de89971342266c2b08938a05f1b844b289a904a20b1280bc8f122a93f6634682510db628ba7e6c2ff04f93f0e019801f04c13eee2218e1308813e3611b827a9e9f1ca433f4f499f9a1b227a0c7091fb21d7a79fc72b06e13cf61fa84509e7703dc0564f3785663eba764c52503fe18124c4c2351311375e02b8140940f281c6eb8ec89dd31a6477446918d321a443518c029e673ccc34786a515d13cce575869317b53c566bc90971afd3c165af8bcb025a2a4277ccee917b21a945734ee98d4e1a8c5844ae1884610845704ee782fa1c124dec1211379072603280f103913b9687b814a9dc30124249897684d708c417b826a921303c44844edf8efa1de415182e29daf15842e94ecf83f221f2766c72d080a3b0e31d80389cdf16847374eb987ee13042524e97878e0e8c1cf49d98cce27621aec35d1ae938e6023847b0c86109a537c51d1c71299636f863d09661b1a531ca6314ca29bc1298a7494cb093c1288a7a94c7298c535825514c93a2e3a886789d030a9416e4e7d8dce1e14489883d11a20d44389865a8f4301e403181e50f4227b2728c6d90c8d259e3a0863112ce1d6a4f0c65913c1393e2f681d49c1f1eb442b84a69bdb17a42c34dc9837202a22bac5570ae9370e3c190370eb9352e01e8d4a923708c448d4d3d824a2532695c1d5033933162e6819c996f21cc2534cb581ca34f2511c07700fa37b2503c1ad034e370a0e1c06700d6166c06c80d5198901760e1805d024a019465b847308de32d46af8a0708d6036406a806b00ce00ac00d859b144610fc662cfb90c09281e23581c3196e11bc2398065196a281c6af4cb580ba32dc0928d2b196a11ac06c80c70a96288e7098d471446167c2d18a4c996f0174092806700ca05bc2358065038633146bb846d1ac232dc503ca0700ba04946e44cb7838633147078cb69c831c8c39583749b933dec6e44e23875e) (ReplayFast.packedGroup 6 0x4cbe74882a524953f7635283150dae3f72748c6e11d21461633a930c8f1b1e348c2484d814a2132970c5e125c13ac62f58eb0804b007401249418f1e25020e4c1ff03913a061d28e809a0f039c68348f98dbe23e2628c0e518a14bd62ed932ea3ff178497a48838bba220a71dc73723fd37c60308df093d71e3c4f544f580be38ea0e3c03d038d13ce27a877909e53df632c8f7d13c14d6e03c8ce6a4731ccc91c5359863e0c740705357825a45323f5c7eb22994d562f990c6a6a70b2c1f6497d813225f29a8c6c9131a1a0a9a7c081010a175a98ecd61263a35fa9a6c1570b324c7c2cb534ba6224c4a0a7c14f06e14d260aa8f17268f1cac7c853458e461c940915343813613da99ad26f007204d40c7856b26694d0607880aaa5ff178497f533f87560894485533d8aae15e299dc5ef0c4d4bfe97f85d7120a07e407052818ea619fa5c2cb8525014ce60f690daa66f00e40c79272a66b05440915333865e434a998d0db01aa00e2950c755254106ee2fb932f0376189a997c5f71ca93e1e7a88e0d056e3e3a78ac7511e293d2e0408083073d3d0e3b881d49bff180c0704ba5810a2e926fac1ff073537966f28f871bfe0adc7a54de59bca0acc15e8df49bcb379415a8f42a65b17bc72a532ba62224c297ac19125e924c62b38930a65345bc2ea532785fa0c0c364431780820c5a992c17502aa07ec1e34bb383ee436a5d2c40300712e8e5d18ba50b462eca5d1c5a117454c8e57a826917e149fe0a3800d10e1103e20784bc970b49fc2d28b8497431e1c8638ba0a20b1cdc882532182aa434c7c8830b04f14c7e2908468a63b11c46b4531b831a174a5c2cb83170a16845c453198ea64c4439642c98dba0b2298bc1db1d3934fe69f8d14974716945d15315849e452a08ec371023a1cb2989c7551e292c8e59285a116454c461989310a3ef01548fb530996522cf42cf8b34a04b2cf42f98b389a7f4c2469f4ff5a04a3fd43c09022a6230ccc01c530f8a2e152a986c30d04f140e639f9038a6173e8c7fa83811e05370e39f8dc2a6130a046934211831a08440e753078eaa15ac199872ca60b07540e9821121b508060a98200a1a71d54869493f814a24fa981c15506d90e1e39b8386a5034a045c94ba18e8a2e82980c3390809479608a81170e59086e10d91e4909b17b442652ff8bc2174297ec56908214bee7689154a5e714cc97952998be64a6297cc8370daa1da297bc09903a14bd62b785d2a5e71b5473a52f182aa1662977c5ef1227244c70152eda27a1fc2975c5ff0c4938661dd8e18a5d3062c1ce52e78dc2179c49552e5875a026418f82e0928b09544a2467b8ea219ea971c459093932a6654833ca093095482452e18326175a96fc69916c14b76230849aa5b7111424a46298bde18a296ac42325a94b4609292d0a45b095491652d9a53623fa355c74b0f161aaa96bc9110f094b562108bc6a5a7150431645458a8a14f407047ab8bde1eaa968c08703a94b3e3a8872d1d8718e47615263875e498a966c19307354b2e38a85b8a19f1cfc86752c980b64802963c3af218d4b162b4863924151e8e2f987a31fad4b0e8b68538a5831ca474552bfa16a3fc295ec8570f594aee344869f16054ae60508e4ea56f231c4de52b582f2073a959c70d0b714ac60be87088a8705740b081ce8a7714ec2a152afa44a093c57352ad8b2e16642908604a55714cc26652a9861a26e281cd0390eb94a9e06e854ea5071b5c34786e725054a962b48459082140de3989036a5470c5438252a18ad21cb27a0c6a5062a3d0294fc49f1b514a763e38866a53742d42dc5299883a14c42cf90c5a18a15d294bc05503a54a5611b867ea527149c2f7861082531d44094529188c21272947c325210d4a361bb8f5ea5171184745528985fa0fb2789c5a3083a3c4c2ba50a5a14a1d72943c1cf03a603cc055508382aa420a7ebc5571fad4a163a38784a5070c547ee42c3862a0b0a73ec7471cf94a065cd859f1711404e192874306a12d765ae8b6116e6167c5b54b5d96ba404c2d28b5a96bb2d742d18b66a4ff2e3c2d18b8482db25dc0b651b380fe021406280d323650096040802524e549f680e8f2d0c1a408a93dd26f073149e60148249054e038293bc74711b149d629a8702898f1cc4263527387360e74041926ea4e30204041839ca4df0cd419b8038a4db020403f81d2a10f1cdc843526b87321b043965269826243d41035267a17e0cfa86ed0dd1c05499611083eca4c7498c2dc45878aaa1c542c3526382f20e6a930c24f06793f767ee9154a3f31b9c34787028b0f47e42c3525f82f216f292ec12522c5496e1279224a42b1d0c90a4ecd80720cd4766525984aa1a5c92bc73f2093455482488ef0e2632ea92ac051014d494e2f99130a4a304947bd524f84aa094c55c463b8ea618ec396524d84aa094c55f4e118e6238427fbc47f08fa11dc7fb524b8e520e628abd1570eb949261978932a4831cc43ce90b12482376a923c5dd0ac216047dc8403248b01642205243849e2c024a2c945068549060928582a47f17742b0805b00ae161a91ec737118148ee12a9230a4731b6c46050d18bda434291bc21d03a948d62d08b98a4671c6438d8678a463093c57b522f8042457a916c253156d20ce4198342a4570cbc914c75306e1453e2e7872ca05b1cd48a74cbd997a)) (q (ReplayFast.packedGroup 6 0x33da3b3c78f0bc6189c0fe81110b1e019c2be80590e761d9c1d483a3079616446728cf5264a0efc187830b260200e48428cfb19ef33dc68e4cfb807e44e469b808e99ef343c69090431a3533d60aa800a8ecf1e3c2f1862d0c4e145c39d877f07e2139418091b11a5a277c2468767126e24f434b8d5499e70eac0e8441783ee0e5420b4cf18a3a270a66dc23f0cd209e206ac0d5129924b62fa8107121b16c40ce40d5921a4dec0d281a901aa11ac9c482030f1e178c39d86270a2e07fc4968cdb06fe0e8c4a983f1143e044c3cf4cd18d9e101c2204a1f82ba03943038cd100be076c10687f30fe244b46778cf119da1afc35d8cf7143e33f2678c2b505d20a5a66dc5e30f1e4dec0d281a9121a080c3138ecf271e336a672d0812155336e2f1878f0406189c0d28ecf0e764e2406a846b01ca4dec0d4890d0a2e24b4303877f07e2057466881db041a1fd488a8cda99bf1d5c35b4cdb89ca07fc28b846b02960d141e380cb0a9924b61e58166921b035423581a9034a4dec101878f0bc624b41f583a3129a189c767899b0d6e243410181750b1e3bb2496c2030f1e178c313894d0f1e080c39d85e32712035423581a50a2e17c41f683a31d9e24b266bc34b029533561d1803906ee096a496c0d526f606a41be846b0d6e3ba467d490d99f211dc67d45f187b6059e3bf84e51a590356679877b0f1e080c4a681a926f624b406a83f102ba3344101878f19e61dec06a83f1129a0fb40ae85e30c4e07fc1d7937b00b224b49c484e50da217bc0d280870102044c43e901907760df40b3903f0be23edc16d45f1921a4e120b3c0e5005201a40b3848d19c2339466a8cd919ae334c14291f081ab03949bd894d00b224b49c48cf309ca1dec36885e30f1e080c31385170352069403b81030a9a10c424080d519ea337c040806702ba27aa06ac5e30f1e080c31385170206181c2b880d506020f3c67880810be205d206ac20307d6336c06a8ecf02ba334206ac02521ba03540fc927299b7057466d50dd8206145c8ca81dd041a1fd43fb889d21ba0b9c17b91b100ce335286ec0630bde46dc283850f272616bc39890dca72733e467189ff1add24b6101894d034a4dec30385712726044c2f1878f0c4e37740fc892ca727076c0d480e5272633e2679c78f0bc603949bd81a90406253431381a50e76254c767877f0c0e15c467c8cf303ba4e4e10687f5113a169a9c8c3fb0a0e113a679ccf3271f0f24678538d8dae1b4c593538b819203742a6538984061e3c9c3c5e30c594e16594808d178d4dfe00f937ea7070cb41c2538183f2066a9bfc03508814c0601b803526014df60ed91a502894dee101878f0bc64de682f862ca6ef218c3db5375809a09827abc0ed1ead4dce11f830504ed4dc65ff8bf50b42300a132c011002e0992470c47311c14dbe28885050c214db625a8d4ea6d70e8c2e985d70a3a100c70c9272a6d305540ba5367956a1a6c595536582a21662451c63908ca19fa3c3c8a30f0d4d8e28e84bca6c31cac3928596a6bb1b9c3478de0a4b31b5c92c52cd977a0ecc5cc52178ad61662901c675093547f61bb821d07d143f639890fca1d703bc28190ea900b136c40251578f161d8285bd0b70b711e963a387a5218d268e36f89a2a22f07b40408101222d433e0f6819a9f2f16342c590809daf06f40ce4d35a1aa09ea698c7670aa133260f48dd098f714344f64a538a0227b2526c7d10f8e04ca516c083060a038250ac50707f61132507c10b03b2060a123c2af048e1b1a4ffc1191bb927ee26d8f3b0152014c74049f587b20f343bf49e987ea11bc4eec573084923ce3ee8c7b11e5274607b851309b602a401184bc934f14d430a499f8bba3b5a4cac6371d211a2e36a868a931f0e9c1cd494b8a1e08c47be4947893e1b1a1eec12d1bb5070e196835081b3035401389530efe0eac0cd40d78e9a035c06c89b30e9a1d544e98325140630d40e18a19024a295c36c908681b3035c3a887550e46036406a83dd00ba251c4e889ff186a3e5c50a86050bba294c36c9240928f1c8c3a880d707ba252c4a389678bd216024a3c0d70ea20f7402e894713ea1b5406b87550ea20f74391894700ba26ec92080d901aa17743028f969297251c209805d240627ea4a3c75501b2035461a8f970386181409288830826251c192894b141e332490b494b8bba1c8c36a9240928f26fc4b389ca87bb036406a89ad1f2e18144418413131630d44c78967134d035e3aa874d133e036406a8f970bde181406b8985136626542d0873d0e4a019c0328027003629748678203075e0ecc0b78947130d035e06c80d51f2e18142f787510eaa1cf4392899f00ce0194013801b01ae0f744e88a2d0b4229748678203075e0ecc0b789e9128f050445ec3a325990f7602e83dd1f2e17bc3aa873d0e4a01ac0338065004e006c0b7812502820eac4a585a1117a1d74526861111de149c448857b0826125c4a3494b92961a5451c882f075e4b344ee43dd9f2e1d348fe806700ca009c00d821d028205cc1ee82030bde1cf4390871907ca29744a5869521fa244c36886e526ba1dfa52ec5a122ad035e3a6875513a61d4452e895f04d2297406c80d700d2019437a86e71a69293603480651a612916394872106e1267e4a8899f148a094c3698d47149a1a9492b535f874a39729aec5c30d8d) (q (ReplayFast.packedGroup 6 0x47d27b2c69717953d5639c873b17260ecc5db4ec18e321c740f981ef0b2d36d62fe897294af258c3ba876b0c4e18b42ff903e946b1cec54d85a11545247609287750eee1ce439d926d123a28d2320c71f0eee19024b1c7190e3a36d2320cf4b0c8103567608a5712c6168c2d080d51d821ce47aa812d14a93d5634b8a6a92a32b140968a6881ab1dd43b58f55216604943ba877724da1a144a88ae51602035495d4f55824a1c6438e8f550b32019c7b281250eea1ddc93686850e7203541054f658d2e2b9a7aac7750eee1dac7aa821f0c4e07542c7816f091225da7aacae51602118495d496394ae1ce410587391d822b240968a6d12be258c34280d51dd22baa06ac1250eea1c6c38c87770e3a11842cc85930cf219fc0a980d494af1a6c52b4f478a4a164a776c7750eee46a252bc7391dd23b0434281250eea1c6c38c87770e721c743528b7714ae2f6452d812d15563bb42cc859303fa3b2c33c867f01ab149418680d51e46086c0ea4f2381ee03c424e4eed88c23b2e39c820a81ab019c0aa80d49d831ce439d8ec10d361a945fb4ec18e721cec57b869715f53af63ba876b0a8e08a6114862c93d301144f44e8988ce166a72fc75306e9396633d91df08c21ada729c7470766437a724c6e11c8718dc3644e0384a64bea6facf751d4e0d2c7e24825872e20949354de582263772341c6c926e61a0a6e7c30b1371372e8f280389b77353c6dbcecf0ba135be7ce90529a8b0a8484e4d4180423d9269bc051015d33466688f7a9a5b094c92b4d21a69600e268ed2b10c9d25b625a896c83870ecc3a18695038647748aa4d1b8a4a14744874d1783f237d267ec567081d070e13481c299d733ac68f4cfb8ef21dec0e84cf9806e00bc0148021074e49ea67bc73f0db6412267ac55f19df1d549784ced8be6380a674c10903b649a2672c5db0bce0672671c7790efa0b82587c04926812ac658f8b0f04a62ac266cc6af04163efa66ac55f1e2d334e4a685e319a301642c04c2d87660cb41c14633a29e0e7a2bec7431ded0f8e61683e30af9106615e8017000e200c3d787fd1a0e0964369863308323aea627c6870dce1d1446c4c2f8eee1dd40e74c2d835a15f2586c2f704dd2c1e15b84c526cd299e0ee80ed0f85287e50f8f511f5a0a047ba4a1f943e0a1c1418f62943f3d1c1428f34928717cc81a90b525661e0a492c41f1ca1248e39a88c09243195c32c8e8890a7214c62781ad1859214e0d581a7185d20a641481ab034e373a414cdbb035a3b02061c0c30de91d9e01180728c3b366c72481a91cb117c672181a91ca516a66c98d891b2a143c11883f508de3df22becdcb034e36da203c46f0ae62a321f1c1ab1d79082e16f820a879306ac765437d9db2397c79c8de71e8a3d5411a91268417082c584868716150d865848ac904aa2afa1afc24f04a22dda16fc6a50d2e1a3c583428985122d341278b1a8513094c1288b0c84171a6c3498c028303296c4c18255136d059e07281ad0fba0b7c10740d585120382012c20b0fee20a2002c0d50bc6001439d878f0efe080c9bd894d0ece18741be802502ce0fa402e80590d9a101c31f813719a9059e1e48174825709f413c836121a9035600285e30e7624ac3c7877f040603949bd80d5129a1d9c303820f0fe61ebc2f8862712a63b3c012805902ea0f2442940258bc61cec1f18174800b00941be812b0c3a181c06a80e5041e1fcc3d791070ece080c3c785e3129a18b4313851726f61cec3bd84e502ce0fc41f6835f06fe0ee42d48005227233640c08a1f072a33ea002c4e50a2e01641bf91070afa03940028d75143e060466945a980b23eda002c37f19a23c8c00285a90cca1662002c7af225a023c00282991a210d7e2f1878f0c4e1dec39d862d0a2e059c1f683f10afa0d7a2d4c0871bca16a468f435f89ca145c2a680cb03fe0f1c1af85988be325342be8eb08b5311dc70e8d44804b178c101894d0f1e1004035837d0c0e0354072820f0fea227488a87670c4e17bc02c937b0ae217c4040802f005a277c49285a902ea0ddc66a892104b61aa471180248be3178c3c78203129a189c316812b0bee17fc83084010a2e4254035860701aa039410787f30f5e1fd488a87670afa4dec39d8923026e080c2008517212a01ac02c80e5007217c40ed89428be3100403580590072145c84a8f97210a334c0ba85f119f5250e0a38003021a023c7cb908519da0adc674492599c633e40ed920c924701640898ecd21b50df6072860701aa083c3fa812b113a25349bd8571124a0df43ab813b14ce1a7c35b892286fb03540958767040625349bd837c924b0354095892512990df60ba813b06fa2a4a492c13b152104ae30e860701aa039410787f5113a21a4101878f0bc62534316937b0ae211ac2468481124604ec095892514d61a9455549258d2e1a1c2d78d69272235ba491c5a71afd18762f1878f0406189c30e862c90a703944c6917d1246343c68b8cd310a633a2491c0e5227235046778cd910a634923b3c5e30f1e080c4a686270c5a0354072937b0c0e083c3fa87f310d21ebc0ae861d0f1e178c316862703fa044403385270afa01643b383eb07d20eac1d4831319ca1b9418191b1124a248c39b89431ccd33961f483eb07520e8c08183ab03fa163c03385170e7616440aa86412602465401c908514c6) (ReplayFast.packedGroup 6 0x1dcc38e83cf12a2164c5478d7505b92a3e51a85a118b647748244a35a49e490c59d4951875e1e960a185ef0f49150e08c864100ce1dd43b5862d0c4e150c07b85fd0bee38645d9435594c21cbc09281c702de05dc46a812d01aa1dd43b58355154a254431385430bde388a4a8c12d151e28d41298950954b04b439c8a69229d2a3e39c86070b4228d4534c25314d90d56092816f02a60c943208739025a019c0a18a690b42426465d883b0e8e1ce4536871b0e321ddc3b5871d06a60d541d7826704d20fb46078b49155929a6192812d024a05bc0a18177154a1d0c5478e7114d20d4c1d78542954b0c9439c81430eea1dac55386270a8617bc6264a8f824a05bc0a9832502ee1904096806702861c6c38c87770ed61c743a18e7106a60d541d7826704d20fb42a18c0f154a2a3c5a4c25d08c2477c7a3935896331b4c7f74a61824a071c0aa816e944f1dd43b587390c5a4b4c27386b71919237636c84d511ba193a397c8d5038e035439c812502ee04b40b787750eee1dac39783ed1632150c5138acf14c22e622a1c76b0eee1ce41f6815302a2190403387750e361c7c3168627020617f42fb91b126b2466c8ca83031cb20e645b390db0a86298a58cc7750eee1ce430385a1144e2b4c5cf8a6183aa094c60e8c0e8e5f049439c812d0ae60ebc39786070b42289c5698b9f185e094c0bc9137170229845cb8fd7114e42c4463864b15071c4c19e472f824a05bc0a9864100ce1dd43b5872f0c4e163c4b98a57989230924b9c76b0eea189c316851712e51cbe39c872f17323b045cd4a2795062a1a46ac125038e05bc06a87190e721cec38e88d5144e295c0aa8b930b2617bc711873b159a2e4439c8b930e3e1ddc7018cf716fa397458c4a578e7605545a44a2781aa295c46a871b0e321c7c3bb87390e761dcc38e8a2716d6164c3a185ef0eb623b481a8b8f219a0ecc4898b530dca31525c7c73b0e72388c5b54a27824a071c0b780d514ae23545138b8f0e3a1c642c985ef0e721cec57d8bf704a6054c19283450c82019c0a18c4d0e3a1c642c985ef068a1c6c38f87770ed61dcc1f68c310f4a3d5462ac39b14de1b1a618c52506064d648d8825d18ca183c62a4b8f864a04940e3816f068a190406a88d500ce050c38d87190eee1dac3b9871d0e861d6c47788ed0e9e20e41a983af07da48940a98593171e4d645f8c51d0a4a1b1a5c7cb8f0e764ac455b4b8f8e7648ea5b3c73926b209743578c68944f019c0a1871b0e321ddc3b587390e761c745138bf317de2d9c0a981550b262e3c19287431ce20d541a9826726460ebc8ef83ed0a4a4d6467b8b2e91ab295c09281c702de019c0a180d50eee1dac39c873b089230c40a981550c823af45f98bef16ce2e3c3a1832511aa119c7388353075e0fb49ac9259165d23565f893230c6219741aa87a911a93af639c8c5b20963af4630504b98b61ce43058c9f1d7b121c35b4c4d875e1e92618c125038e163c0b74a578e72295c35b81c715eb03546124a57824a071c0b781550c821dac3ba86270b1e18b428b81fd00ce03544b9cebd14ae309438d87770ed61ce4357897307da465418191de92e71c6c38c873912e60c2c82541c781aa1dd438c876b0e3a071c2b98af51862320c646816320be31343168c971bd2076c88a87f51eae06945478c59890a1662618c1c70ae61c6438e8c49091612448868c76951f1ce439d8b5d025a426455385a3151d2bd638c873b0e3a315c6308c5902c6013c8f68598838f035438c87390e3a071c62b8c6102c6166424586b6838f4acc6188af501aa183c0e38163190631f42498c48838f2bd430780d50e321c742cc8597239a25dc6248c37192e313407280fd261e042425f81c6a39b122c2448c9698931ce435b4c3181aa4bc48e68c6918c6058c62481091bd21f443ec87c711424aec4bb8c31007a06b409852bb88d6124c2d3860f18c9473606a87190e3a4d0423592bb1906058c6268de90fb222842d3860f239a325a95dd341009a098411c825d20564aec9805341809a098411c825d0eee1dcc4bb911b05c14c0623584912602058c63b8c7d18f2183c28085a713da4c964328898a6031c6438e8598a5e31c6438e8c5718c231540b1825d009a098411c859925771ddc3b9848b11d625dc17052b381aa1dd43b586070c5a4acc95d8c612056315295dc0fd257646f44bb807318c630c401d816301ca06b46748c48a5671dd43b5862d0c0e035439c804325664aec4bb86b7190630dc0b180e5035a33a462652bb81aa11ac24985a7190622640b191131bd23132959c73918c2124c35b52b184a62cc257ac73b17de2bd41298b66a4e711843574ec18e7e1b4c8ae4db589b603dc289854c8447295c76082230eea1dac6da80e092e71dd43b58dfd061e25ca935c23124d30bac1364c958f5e1f7262fc1df1a952a3e5e4812d151d316e62f8c9518b5495e432885a992b182c3078c94a41b137c2224f238936127479191f189ce342a8eec481090e323251ac739146a2aaa8d4c12d16c9331e0748a150986331a8a7c73916ee04b45555127984a120c60c50dd83ce374275dc6311d7508663ba876b043217fc3135061825a2a4a829c7750ed608640ff8626a0931ce439d8b5d261209547e2cbf7212e30027dbc5a31f6d3efe5e9909717953ede2d28bee9f3b013c8fa4f978e76)))) (q (q (ReplayFast.packedGroup 6 0x3b424587ff00e6364c7f5802313b236849758d8900c20be46c781631b363604307847903b641aa975c48b0cda38cc2345273803a0214062808b1b2e367c03984931b32122c60e8d94a49f019407d80e0a48707741768870a33f01ec17987bca24b0bac1788d8d233e362a73fc4051cfd3d3e3808d9e983b493c076820307f6018c27f807d1e9e363466d8c1d10ea1ef40eb81dd03be076c0ec8d911b3a36046c184ff0dfe368425485b12392068c76483a712153d3e07684ff10263fac6cd88e1183a222266dc2e705d20bac1778d8b1b12336c6d04259847e08dc16d8d990a02018c15892731b0a03b41d482e30ef2075412c87fb879e363a12cc23f1b1601ec120822f006636441cc924305e6066c3dd8f4f1b05011e01782371b0e449411f802100e6122c6cf8485171e4aec8ca8d93008e12246c5822f25e20ac412c87fb227a4bac0f881ed1b220a4c6c152eb9b32366c6c2860f25d62c02978c237047e00846c3912500e6122c6cf8485171e289495dcd8b1b0e363416d82b32575449611f8d8b0496033407c80fd01f6363416d82b3224a122c2428d9f171e4aee1438abaa24b08fc6c582b31b3636646c2860f006e30ac23491250cda18946cf828715714ace37f8d98a5631c046c6527387c2363a92cc16b1b1d493e2398d9aa48707740f38d8502be360291dc50f08a528265048072a45f48bc039435b86b6363a906c3fb07ee36546c9920b890a3712659c07b196547b681591df8dfa367a8eec2850502367c6c38ca30dfe40ac6cc4ca583fe145c03280fd1e220c3c6fe80850116367c2498ca51bc547360ed858f1b0146c61d38e4ea3570f3c6c8519780461f3a8bcc1631b1d453e04586fb0dfa36646c6830111c944de32c83f50a1e11527d7c2330566095c8bc8f799ef2427a012cfaf03ba0092330c6650cc1120e24189d8908b35842368d7687c70f8c42251258b16163486a4cb9874a32e284cc5e1263541562f684f09cf7415473d84c51b31415626484c11b2d412e1fa8e6aa093306475b8c1ea01b056c738ce7118fd3fbe01184689f67319c06a8c389eab04240a64f4fa25a0a4a7a3c1db02953bb602881409d6f015439d8eb69d8332dc4434ebd80b2050275bc403241939c606a8c3e9c97308c6aac0d5180d349674e84f51a2b00542264d0d9aaa349c1418d14997342740fb8398995b32e46588285195917160fc85c5033d29465288d0c89d303dc274930e999f1cb41c886cc9983181462d80e0997f330465f8cce9a27047c0cd4cbf850a32fa675cceb1a4a392c6928d129cbb190c5e54d2599d60a1c1418d249c970a146874e3788da358a711c0fb1b8b013c0394db988f6403226ec4dd0b8633c267bc55f2415022e6dc808a991b14d430b4a07825a421a30eca070c39022e4cb808a98cb0214041808118b617643bc87270d99316e06980cf010a02049944c5587463d2a626c6e1051d30c6371905493af021404189d69293252471b4c2f9b8a3adc0d58e4a983b21a450a4bf1865e3d2a5cbc7251e9d2e3e6c386431b252e060d4820696cf21a42274b53810602045a5c3a307392d2601a856d1a9e4e042e84b198d3e34b257ac21d0276297a562c2a5074a3a04556c2e3154b03d405448df8e621a3c46f4a8f8eea1dac3164a79861e1b224b9c97316d529862f78f20941b1c7c3bb8773010601fc7a582e1001525ce2118b6491ab4dcc72c41c78e3e1ddc0178083003a01fc7a58a0d0015035606a81250e321c7446a8973038e05cc6418a2789161662325ccbb0e26192a0e3c1c712e6235438c87390e3a49cc2cc41c7838e05ac57a4973838e03544a8816b14ad0526084814892a31ce435b8c8291ab071c0b0815f18291cbe2c784968c831944357435d8e864494912435589be342a0e3c0d5024a1dd43b5873b038e05bc03388d50ae60d54303862703fa0554320858f12e631246308c8d087a12fc5138167186d0d5609281c702de055446a835506ba1cbc39c873b16ba092c2b98125038e05bc03380d50e321ddc3b587730e3a19044a891dd02a6164c28b935907da0b7417280f71e2125460e3873911aa0d5439d8b5d0ae6035489388d506aa25442d08b4b0e862dc456286d31c99254639c83550e762d740e3849d11aa15cc4a88b728e5f1ce42a185a116ee2b241288b168a872b145b8825116250d7609281c702de055454788d50ae604940e3816f01aa1dd43b5864106ba189c2c7876b0eea189c0fe80670e7625cc6248c8d18d2016c7d9844286bb071c39c835511aa15cc39d8b5d0a861cbc1ae8b7316e22d2c3a18b1886bb0694092816f0c8205dc2b980670e321ddc3b587730e3a054c2c98a6110a646ac300935907da0d741704a61834a3c8c4a8cc0d1832183c2468c208e5f15cc39c872f14f2168453e472f824a1dd43bb8aa503a9150e39c83550e762d740e388d50ae60354893435591aa15cc09281c702de05dc06a87750eee04b4530872f06aa0754617854312a22a3c552ca5f013e306439d8445006e09846074a8f84ba303a4a8c16f185e07d408c87770eea0754320873902ee019c38d87190ed61c744a883ed154a28d42d09049151e164c5568eed232e0c0c8ef8c190d5e47dc24e4aad8e361dcc5f84a8f8b1e2a3a552c7750e321c7c3bb871d26b20b341cc90db0c02174428d859292a3092c19287190eee) (q (ReplayFast.packedGroup 6 0x366404a840b0f1a367c33186670cd6368417c935b1e1209ac6c18d9120d602041c98073263243923c6c09503de366429092591b0a006404581fb04d60b9c175833ba49e3632135d31f0ca2163c6c081db04d636442058cb326b6362c4f18d82812b07bc6cc92591b0a163c6c081db0b164c7c3288065003230ac060850509fe36846cb89d9067602146cf81fb04d636446fe830f012a0d141e3806d24dd09ae1a58ee5161907ee14182851b0e446c6c641efa4b23614290858f1b02076c98f865100ca006407e80bb1b4227646528d9f1b22022c1a580e102960c243eb8d8b03af43c44c440bba4b236146c081db19ae1efa023d1791b010066651801908d609ac6cc80c91b36371423c8d928033366c00c8d8904d6366402385031b3a07fc6c881fd1b020d2c0f98d8503f23a7c205860f26f9011e1358d99081600646c481d7008e07bc6c280bb0f1a36440fd81f703fe360474f8d9d0c1a366c74e814705f21f6444688a10a7216b42d386d512461cfc96b478d84d636642058047017607bc6c280191b1201840eb82f7236e1fdc3c68d8103fa3674306820c8f1b00646c4826b1b32102c17b8f08817709ac6cc840b0032362403c80bb1b0607d40fb8d811e1236420f7c26b1b32102c00c8d8903ae07bc0f681f11b02360c74f8d9100f20bdc8c8440b81da0d6a023c651008e36541358d990032362465192591b0a102c24584851b3e364c6cd86550c1e368435a80471b2a09ac6cc80191b1201840eb878d102246dc43888b5110a14e425f90670b62180c2fa8d9c9023006456b8d888f1b09ac6cc8d971cf60fdc7608538881749646c280471b2a09ac6cc80191b12037423484cf0802102c6cb84f300fa3fac0a98d811be236440fb81ff1b0617646ce85b317851ad603d807d1b161b0c6cb43db88da1f02023c04702a63602023cd9b06b609ac6cc84730a0200646c4806103ae03b430780470fb24454437888d114211342298fb50a7216b400886d50f7a0bac46f426b803236240648ca324b236141358d9f07b60a0c6c78d87237a058c35a8d8110d6424402343db994649646c283db0fb24e7c6c08047803236247a3804712710f6e43783db0d6b09ac6cf8ca3003236242358489091e36546c986571e790f6e65180c9237a09ac6cf905f171e364c573847d1b3509ae65192591b0a00646c48c2b07b6363417580eb04d50f6e24980dd0192036c190855110224e2a135cca3092600646c486b51b3a0f6c9b38079001a360c0fa81f71b023644614834b04d51ad635a81fd1b011ad60fc8d8303fe364400c8d89069644bc135d0f704d50f6e2868ad91b2909ae6c880191b12328c8158d870462124c1358271050219446c78d8d07b61e3435a5367994600646c4806103ae46dc84891791b02328c92c8d85003236246148e9f03ee37c46c84c2983ae051a56cc5110a1236846cb840913b12b5e17893669597135c2a64939869636421fec0eb06b736141a3d2591945011e0eb81fb03ee011c6c040198032328a15cc35b1b210a4e3368278808f3a7c0a34019a71e00640eb80dd0192036c6148c2b04fa09dc9b989390ca2008411782430482011c6c58d8700e6365423581531b024e840ff81f91b22360c74f83a10702051c56587d10fb233dc301912d10de2b5c56c829308a2155c15c83fd068d4e8600c80db04ee037402381530b35006600c8d81273f45e46514019a71e036c13b8037004209f40648ca300e6006497586750912367c9948da08033036c13b8ca3046e361c13e939f0cd2367c1438d8f1b1a036c13b9373046e28941ed8018a73f365406d827700420324651807326e6362c03d824304fa075c6d0850f05ea3a2c23592591b0a124c6cc80ed1a494e761908d8ca7371f644378452905713d4415807b273300446c584550ca243ea9cbc2cb06414e561a28276a7274dcc9c7c3771b1d4e2627f938587ee129a9bdc501111221a44f653678d86362a9a5c4890ece416a994c6fb1b314c8e37e8d8ca637202c4378f3ca60312246cc51978e02366204ac095029500c618789d90a4600c40704f0983ce017c1a5800f0f7a053489d801304e1003e006800f1e1142ee0ed81dd1b020d9c6c84fafa56236627bec7f7195535368d58d8e93c701ac4f147fb8ff636324f1c395134207fc61589e31b2e17342c690db0d8a42ea4f1c52103fe3c446cd80e300be13fc03e91b70fee183c10647bf85f203f43df8d4d1b2a14547be89e30ca2195482d91971b3d3df60328803100e44b43fe90910296051c1a58003021a3a7c6c88081237a07dc7888d8701c2362c1808faf1b19278e4f191bd1b0d35363df80fd05f219642878f7d208644dc22a8d971b260fcc28984d7009e35327bec86b10da42448788147002609b23dfc46b0912123c6ca8d9307ea143c89b8f7d10d6004c3df4cd780ca36040ed927320be364c97884930912367c6ca859b050a44dc6c6886b1c2a335a978d05f1b2603f403991bd20d6361c6ca8281226e363c6c6886b079e335e8488cd71b2141ae0268d87050236348bc8d811b1e03ec0b58d8503b60a0c6cf823100c2013c6c9802313b2368417c906b1b320f3c0978d910ca20d2c7728270a0d736040ed8d9b01da41ac23c860f0a0a365c28d84cf0ea24d6c6c1927f0a7212fc4c98cfd0b2d49fe4448885222a49fa835c4ff00fa) (ReplayFast.packedGroup 6 0x51606f81211b12003c6ce82eb1b2a05446c08107016a102c1fe8d991b1a0dac18182fd028a36846c587d70cb2075a15cc1211b1205446c080b7020e0c3c1848d911b16079c1a591ac825704846c4800f1b3a237c6c181511b0202dc08385cd1b2e01f409582b91b420c3c6c881e723210ae646f8d83001e36742e68d970b6204846c482eb1b2a1964836412b81be003c6ce81511b02041c05a840b07fa36646c6836b028a1f44439812a824304841828d8b00f602dc17f8d8d07fa05446c0830b1b22079c472412b91be360c1758d950b6217344818d96824300cc9c782768183009c016801901c6102c07085171b31003e019800f1b1203041859395001e3624060830b02a236040f482eb1b2a237c6c18121023e02dc0838033185634243ec886f0256053403d807d0022362c6cb84550ca209fc36283690e5904ae01982b88183003c6c48033018204ac1fe8d8d05fe0ae63f2865104f104ae6c8812b05d6365408381511b02030468487d910de44540078d8903d2237c6c1811f00be02dc019814d233e00446c58455060a19447c8827e82570bac6ca810702a236040608d090fb221bc88a800f1b1207a402f80b7025605348cf93988257237c6c1812118560ff46c682ff025619443f240c1801e36241a2815105d617bc46f8d83024200cc691827a801f05446c0800f06961fec6c8400f91fa36341758d950182368432c82b902a236040f480b7020e1f94007814c8ff723f43fd42b982a2360408382fd0602362c6c8834b05723422490cf091a99030647e8d8d02a236040f480b7020e0c0c060892091fb05446c081e9016e041c1fe88fd1b42248635a8e9c91fb0ff40a88d8103d20bac6ca80b70cb2477413248e5820e3a72132cd7304ca115246fc15102f24d1417592168fcb0bac6ca81511b02041c013802d0032038c20580e11b32145c2898d9d11fa365a175cca305d611840a88035003e025403980cd212a15ac2cb436b82a23604013802d00321f92175c03505d611a41b58d990912328a3f2ce15020636448ca834b1b110dae651803505d611a42458d9f0df636843c988df1b190bae0a88d81016e041c27e85210a3614546ce8d971b3207a403e840b1d390ae687b8988823b0d1413d40c1804e00b400c80e30816038428c8d98817b19c433b872c816f02dc05e82b9066630ac17d82f31b42362c3609312817b02dc173803304ed02de6c482f11b160bdc6c8811d072a00d40168027003e49bc17c8da1006630ac36080b71b3a15ac8ba8591024502de6c482f11b160be46d086c31b2e0bdc6c8811d072a360c1bf82eb1b1a00b405b80271dd636144728d99018202f4083860d0b66267468087e4823b36241758d8d003200b417380b705ee364401380e105e2362c019831f215502de0138d8911ca36641788d8b05d6363417b8d9105f2368405b82e7020e006461585251b3a24841e383d5068a0ccc6c283cf0d82183408e836b26fa3602490c2f91b42147c6cb85231b2a0fec2928d9d05e2362c17b8d910182041c1bf83951b0616cc4ce87e510ee12a2472c2f91b42006428c91248f7f141417d87bc8f4317dc86d46ef8dce18340ef85ef1b2a0fd4280846b08160064227886b116a1bec6cf8d9b0bea1bbc3c085b10f7e1e846c8807b1b06362c2cd839503450d1e6c98d9507ea1404031808508d6102c00c851d11ca36841a38d851946019407d924f232a466c1808d891b16364432c81dd16ce467a472c0190a3a0c0c9278ca291bf3d3c2458ca28f27148c00c8303249e007404588eb1b3d00c603e85030816148c92c8d8500ca00646f88d91061e1e4c6c680fb249e00c40458d9e8f27018403e81df0a06183c205801905d61e4c3e18ce71d3a069442a892d1b051d9e92c8d850926040c0f78d9d0032019493988111b42204c6c9902b1b0e237c6c482310ece3654472830110131e046c84767a4b236140f78d9d03be1d9c40489e091bf040c249938f245d204618191449013202489b47bf8816018c92c88131b0a364c0ef846d22411e6e17a829483df366c07e8517012a365492c8d8500ca00640f78d9f011611dc07087bf1b1a03ac4088ca5061a0c246c88d891b1607740fd86570f6a201c3fb879b041920466c68d9f0dfa36823dfc0650a2e03f400c8d9f011603846ca919506063624490867d03f62ba20f7c0fd0a2e02546ca92591b0a019400c902b1b0e07bc6c6881324e6364c07091951c2a0fd423783031b1236446d081dd12961d9e8bc92f11b0107be82f902b01fa145c04a8d9500ca00646c983f508de1d9c6cb808501c2363c66d92591b0a03ac1898d8702c636040ed878d0a1e368418683091b12362c16d828103dd1e3627a844c8ecf02546ca8d9308de336c92c8d8501d601f42838d8f02c636040ed8d2483df0acc5594095812a008c0f78d9f0f9e0cee01188eb1b1a336c92c8d8501d610246cb807d0802364c6cc84f31cf613fc6cd860f08f214e44f98885239a21c20f7c0950812365c2008d9307e607bc6cc8e7b09fe366423d840b24b236146cd860f0a72222442f8e391b0e446c95841ef812a03f43b340958a424c7c04a8d890cea19b46d08d9f0df607bc6cc426b80320b9c177833a83df367c0458065003203f482f91bd145a46545c792ba812b14842c78d810b164c7c32892591b0a019400c8c2b03de))) (q (ReplayFast.packedGroup 6 0xfc0208d1893c72b8c4f0841d15cd27865708ae2815b03cc056499d8f1e254a4a5c0f9124d24fe2d38899113a21943fa844d017e02e410349398a1a182c22693250b4d24b683384971243144c25e49038a12182c2fa48fd9eae43d478f48e583a201440e74117822e47ba46fcdb721d921b6089819c90a3044c0f6819c905703cc413c0510151204606f830305fa3d22348c6911e6520262fd9098900f1b7c6fd47fb806e0abc1848a648fcb18fc17c47d78d2e3ae23e1c69b0dae1b9c7738fd88f7f1b8415283a505c51e4e36a90fc8ecf10ec6f646ef875a073a35ac56908ca166231cc63908ca19e234ec057009a05ca31ac6d3163116a659e853516591416042851d201109b61368e011bce0acc6fb44f58daa1b4c5f044a987460faa241c77d07d5115698686c8886b1e3c1d58f26881721146b443fd8dc615321f7c12d112e15ea1dbc2c123b60cf21b5c4351a5d0da6092918c86b720c492d43478dc20a94366433b91f210cc182c0390c7e0ab417cc4b503990bae371893e85070c3c805427182263b5a137c3ab07d909b61368f89056e3d32136c2bd056a3d12135c76f1e850996076863484b31bd428f86cc83f701fc1d381fa846f03d41668ffe83f7028499b41ef895e051636f890e808f137c8574031819609da007c00f1945006686a8278801f051432881ef001e08dc6c6400f83de051432880471b2a003c6d080311b3e022c032801903f6366428c905f01c2364c186830908e20fd46c48d8b050a3bfc3da41fb80623d3a0a2c0311b3e05140238d950062367c0fd8d890cae003c6d0808b00ca006411b8d8d0e020a146cc851920be03846c9830908e2362c98d87b4846f011c6ca800f1b4200c46cf808b24b236140328019016e0c0c15c8d9901c2365c205850108ea14941fd8d9d089e077c306869d10d507ee0238d95001e36840188d9f0116019400c830d261a07bc07085191b320964380939c83df00c46cf814581f603f47d740478062367c0078da10f26363402380fd232d011e0078da10f26363429180311b3e022c92c8d8500ca006407082e7061a0c241878d891b1636441428235008e1944136913b104e3cdc6c38701260246f2023c00f1b421e4c6c680311b3e011c8cb400f8062367c00786510ca636540239328812b01cc7198fee808f03f49a5400f8062367c02380951b32417c6cd800f1b1205146c382830b51051604a8d99008e365428780311b3e417c6c9847107ea113c43690f1001e362417c814523da36348bc8d8f1b020d2c8d5414581fa00c46cf826f13120a141418d8b1b1a361c095c2fd272d003e0078447008e365428780311b3e02546cc905f1b2611c41fa844f10de018c92c8d8521f6362c17a814521761f0c1fe8d8d218604aa0a2d0fb1b1600c46cf8fcd1f1a363416d8d87050e0acc55e400f808e00c46cf86e501160194007867d028a013411b80390c723a2a0a2c6e50062011c33e9393025700c46cf80951b32417c5c78d87008e36542878d9308e20fd42278867225a03f46c592bb04660bfc19082b10f35011e02385151b3202560188144808f00c46cf8047012a363414282871b12361c05dc23726e9025602380311b3e022c13592591b0a019400c80fb2336493c8ca8d8b0602362403d823522f2364403081fb1b020774244834b1b3209c4205913b0f7d011e0188d9f011600640238d89012a363407d9194812b00c48ef4047808e367440480311b3e022c00c86fd1b1a0c0492740478062367c92c8d850032011c0ee914f1b21011e0188d9f264600c46cf808b04d6019400c80fb2336493c6c583011b2202541a58046812b1ed44038851100621cc07d800f00320fbc1db8d8306fe436c2d885cd1b2e142c90684a8806302ec6cc91791b0204ac6d080951b2a122c33389d9099e00dc19d8d97230a36746c480311b35025604a8d8d19b645e46c080bb1b3249646c2840b1b36047628081db08e604740088d24825702546c680bb256504762398264812b49646c29273023a02546d0411d8176366492c8d8500321e4c15c8d95183a365a04ac8131b2603ec92c8d8524e602ec6cc812b00e6008c6cd860f08f204746ca809525d61894175411d817636646cd84790a0a102c92c8d8522f236040ed8449183a0fd43c6811d0b3504ae4098d930176366492c8d85091636543778c1d1b3a0d1c6cb411d9b2e147413540bb81761d9c6c640bb823a1a140958da122f2124c07e807300464bac05d411d99b60ff4342812b1b42124c8bc8d8124b236140f78d9d0a22076c6ca87cf0042013c27a8d93226e0fd46c484550ca2047441542eb95ca41ac6c442b98a3e0c0c927426583b61e320ebc50108da3c920a2c6fb1b3d02ee05d8d888257367c6c78ca30f9e124c011816313b207bc2cd41218802120a060c6e105c902de0818810801f00d41758d9511be360c00784fd0a1a141c2808d9d1b2e36642e684bd14de15040f78ca2801f0d6c09581211b421ad40078d9d018205446c080b7020e4c5a090c12b001e36740a28d8d02a236040908d89018202dc1758d950cb224820a2c2eb1b2a04846c48659001e367409580c102a2360405b91dd04ca076c1ad412b824236241758d9502a2360405b812b028a0ae46d086591e12364418083071b1a362c8ee86ff0f6a3664405886f208644dc6cb90591b25) (q (ReplayFast.packedGroup 6 0x16026f8c5a11d19348e691819f03ee3d7a6f6d311007218fc49947418e821a543ad4de38a3e12f26e6c5fd0c4d372682f93689b8f0a3472449f1a17e34e24f3c9f11b8e1b4c4f34dc7811643f26dbc6971df136c601a80230281369e36986d5175d36960aa817126d2368602581409b3f1b548434d9d8e7e33726cdd31f1a6536662008cf49b2f1b4c178441982f604b420c4d958de6243a6c9c27526052df60bd855716f9363e6c787f496fb42dc9c14b4584161abc9854a7f968a29fc0968b7c9b2305447764d8fa22a483a6c6c23304623d826c5c6a3098d225e44b8e8c9b13168481b4d8782aa340a6c2c5670b2d360e07280929b033e148a34d7d8d2e4b7a6b9c6e715b1006639480189adf04b48d14d698da62bc23f5c777017a0dd220cc7eb083135365da83dd15110dce7538df51dea3e3c1b98f7485e70bdc1798f5c8f6b159c9a78f7b0f6a34446a3c0d71b6134ee2b38e55116e16523e9c7250b311ed697a85f70fa50e0e9c18383241e43dc3da4d2d8766472a4f1c9e30bad348e08f81a09a330ecc8634d11826e04f401c4b8183b22e0208ec0ed0239343e23a8e3699ef1cec67b4b4989622d22684c3ab24c9313e3698c4e9a0b1a7c70149fb81ee27ea4bec3ab12f906ee2f381ba9a03141c6e64ce789824e22671c1030655283e3c78988935f1e3c4d7494b80ca252a1edc50107b518e63a886388c3303ec91744e98c3213a215cc0850571201628988049057069c50741c1838220aa428c1b710a1334e2af8cd2834707d40d14cdb81ee47c266bc33524f132ee1d39336974343345d041bb8ee206ea163c6db058d32ce36b8f409963179496942118bc2084231dc3310c7515662ac8dd0994b09741244ca384ba098411c8ce2985703cc6854c298e621cdc5b74c1d938235446ae4bc381e637225c7c05721952e060728b809597144c56543cb87960f5c3bf4b6788e2412a422c7231e7d102e205884508e611bc6af440b9a76102a5a1c30b04f91c3e3988859118222e4477875b0e161c3c3239087082604942c24b0d884616846b745b78c2216dc293849f20a92ba6373911e95cf1b8c1cb921124dd2b9609e84390b092b8e87d839895b31b5493a4a3f8e260d4221ac78f0bce0eac51f843495af05ec96c4ad58bce42ca2dcc5571d1a16e4517c125256928b623087510abe164a4f9c5a321f1268636b879c9313178c44048038826235a3fed23f24010b0e36b82c2883304b40d7432b8a32154212bc32f023e433a093c2810462018415e803f00ee200c20c87af0ffa1e5489c8d0704ae0cac36a8127210d25fe3a8859891474bfc25c80e11067180c84c47c3862a1f0a3ebc7330e6a2f2a3c5c11b06711d7e36686bb8d8e0c2437a46ab855a0922341c833145d0dbe41989bc80330dbc1b8830b00310e067ae83811ecd19ce2f7899e8ccb16843698b308cc30ee41978f5e8c931d0c315c73122b90d5e1d98b20846b08d44cb85a1162e181c9848357163a172c1bb81550eaa1cd43428abf0c5647045a0934704a60ee47178b208c57168414c8b428b971b4c5a04357846a265c30385a12612168430383570bde40942b38641244e2d0a1abc5a1162e2afc34285cb165a1b541ab8b408b971d1c19285a1157e0d1436f864116861d4423086371682094c65d89110f061b94341437b996e219a1abcb1705e3094c06c42998dce1cd4460911f12220a6215dc5671e410a663048d38846b265c59886d3166a2adc3428d2d1621043e020842526ee024206cc73710b21da445c883715061922063c2f90e4e4db2061ced11ddd01a61bd876280572c6456a402980561dac3b9802915ae0c3c0ff8ad919e60eac040852500d2030c5378de309ee35d4081910881871514547406980561c7c3b5877300522b5c18781ff15b233cc1d581d5010214940348a6f2286378c0c98d7522120f3c9ac898d21a501a638c876b0ee61c7408981ff061e14942fb90db072a378c4c98a8f0b32040c877402b80522b5c18781ff15b233cc0bc83af0dca17bc01583c703260e4c764878f05ae26743a886d10c561cb42aa862d0a4e151c0348789122a1e9c381868511a63be2034c78f0fae1e244888915114a1e9c38186850d32234c2dc8bd080572b6467983ab03aa044c1dc8bb300522b5c040875500560b5c315893106c6228c09c932a80571d5456c8cf30772268416b86670cc20d942cc4029861e07fc56c8cf30052450c0c983c70eaa35c2014c2d712c61e3c56c8cf30756031c06c86e105762b64679878f01b20eac0ea80690d76030c36886650ca2181c342806b00ce00ac00d8029022602041d786e50bde06941e7862d0a4e08d49988da506fe49dc087423583fe0c3c2e581930cc20d5c1e340c3818e0eac56c85250ebe351c3c582d70d561b7c2a6862c80d30b5c187852500d601a43a880c2821f01a403380650056006c01486e50dbe1b842228263021e344475c897e821f0a6433989f313120bc411a810e93e7371c5718da68ce740a4658429993e60a6407290291a090a6614c8d0f145a19ca14cc2b70466023c8b5829895c7076c295814a95c3076c1034ad98bc2179c7644ad783fe37f40408cf313be17848a14ab3864e32a2344c6890e8244ca1c2c91110862294965838493c7066c0d081f90ba1142e285938493c327844f18af0945b021c70e8d7c93e7) (ReplayFast.packedGroup 6 0x3ec0b183f0832b171c2b389f50d9e201c364876d0ee61de43bd86e10972046c03280212656059c0ca88d3161e01c42888fb904fa057c0ea825d0492335c68992f51caa163c35e427d8b8e159c4fa86c90d9e201c37084b9023614447dc806500e203843b688d30ee6059c10587790ef600849958195161e1b442d8827d02d60974124872526c216642e685f720b6074c178831104da287c2e082991e0509f640385c70ace27d436486cf0dc212e408d85111f72252c032807101c20b9c235876d11a61dcc0b3820b045e00cc587877b0ef21b442d881d506fa174c9b086270336153c1bf8399060214a413e8373079217d445988b1113a44b414d8f951f463a84734452984163a1c7978e2b19b214a47d2437d961e07547dc8065097201c407088d30416008499581950ace16c42f785cd0bee16342a7908505e20fb4136837c8a231db43b987790ef60194010932b0ace059c0ca8033161e05940ad8ca50e4a4d842cc85cd090a33ec44181408793077c0f48e9486e7140c288902084fb36ac795860924f906564698033161e159c51290d50482065413e80db06160e641e4819b0b1a0dcc7bd43c9a46e0dce0b283ec832b008403980cb04f9059e33d875121a9046e36784b90d921b843bd87730eda201c2b389f50b8e2c340b3872d02363a2c33d846106e6159c032806d032a3c5c13a8dfe832b28942b38dcf04ee036c1e485cd03290f269b0815f07d90dce032932b006300c4039419580ca007c03680e104ea0c2c1ce83388237171c2b389f50d921dcc36788070dc212e4586816704be3ee4396876d11a62c3c3bd86d100ca046c00f806f009a01b423486910b32164c0fe81550bde17340708339073a0ebc180826d06e5046e2e3856713ea1b243b986cf100e1b8425c8b0d02ce097c7dc872d0eda234c587877b0ef21b442d8806500724cac08f811b032a098c97a8e5503a616642f7846920b601c41058d3501c20bc44c6831106fb0ebc1b9cba1147224444918b3485e3082c587830106fa0dcc53182f102d6176439e8dd90792396a39ec60f1d063acc4bd8f008bb328d487e8b7285e30bc46fa828885e337d4566425f80ca012c6e541678eda1dec3bc86d102ce491c4a588d30ea21a443aa8725161e159c032827b04be0bc42e6859502be058c0a9815103aa097401c8d3b00da0e640708301143e27847e542f18ea21d5413d86910e7a1c94587856700ca4bd472a839f0bde180c2c881230072013403680e105e20c041be8373170a17641d98ba315620f461af8ade86e72d147428e291d6a3a6c78142f186220ebc2ec425f8ace056c02581690b2a01cc12f85cd0c06032c07d8e97143e0dca0b3c7510eaa1db44698b0f0ef21b44032807100de082c13d825f0072065407087b5060226340b38137022616320b3c15111a61d441058725161e159c7dc8123129617342cd905b0c46059c7148fbd1f463e0c80e8f5b1b1a03a4140880e82cf082c14c8a1f07a2059c178860b0c123caa178cb3b05e22c4a14ccabd15720a6455b47b585ce054408387510eda234c105846b0e4a2c3c3bd87790b620e643da894b0b1a1734089859b20b6188c1628a0b02d63f8c7f08fe70c1238d4667850318ca3fd271ac1e903d63aaa632c5f51166445444e81470b4e38d42b98eac9417059c5058f310f023c72505c1df1b56333c63280ed0a06282c8df4dab8c1649f2632c1df199e03b42818c651d3a3ab2667d0210f023fca632c4c90a06003c2ac8daa82cf3a1c81190071e5e38ac80f860f0992059a2c6c75125ea39542c686bc832b06543018e54961b2c343a8874d0d5d2c362b389f50b8e2c344cb86b6961b0194037848b26ca00e24fac085269e1de4365498d8562097c136494b809e111235ec0710a9e01bc35792da8b8305e497a85c08b8f18f425d86ce8b8305e476085c1077e0f6418380c712120c3c185830102ca3ee40b585c70da21de437086bd0ec63964357820b1fc6097450f826d159a2ae455f8ab7156a2aec3a38b0c8bb3441489845c7860e0c3c0af89f50d921b2c2e185c70e42165a2e0c15f02ca05ac07c81f100ca08ac1ea83cd0b8217644a580e1010a316c6328779051e0b5c36545d989720f1c66785d70bb21de429286cb0d8e1ca4390863d024626341b84ccf89720194393856f0ada21144c68ed70ef21b324c6c23f131a423437080492311170603292230b82159c25c86010bb117060708e931fda02146328a0d0ef217043928729199d3a4e1dd80e11fda1cac9a746bd8e4e1af42eb49f5861e0c1c74989f49d8305e4768806501f23b94760871b0d7a17844fa4ec182f2019407c8ed11dca178476b80850506031c76086c89dcb178476b85d70e4e1b3c141822518b53b5e06984b90baa175c6fe87270d9d3b462f080f900ca020c4a584b90baa175c6fe8727100e1b1c760c77b0dc2448c0b292869767072c0ea85e117652b3e849920e8207040c2a84acd959e2b4c2d08acc9d3f34048ce8a149cf745641454e399c722fa436e8b409c731b6c36c8b2c9c6f147c4e14e33896a051220cc17b08324d5c30592bf105938be39992069c3b07e40cf4dfb8abe37ea701c74319b937ee2c08cf51bf63352700c5350e1136960aa81711b4a00cc2b581151a064c82666c73119991c3e369870e9bf7100498f4df78abe3dec67a8d110802)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c88c4ba1803639fa05bc01b016d0a0e00d8282968b006c98c4b2580363302111c01b04452c6600d927a9627006c9ac4b0d80364daa583c01b222d2b3600d8cba957b006c99a421b8036086a55cc01b17492ac600d932a94a3006c70c45458036151251ac01b262114ee00d853a9443006c9374a1980363b32493c01b124d282e00d919a9413006c78849eb803627aa501c01b1ac9085600d821493eb006c6fe49e1803638524ebc01b239d038600d80e093a7006c81f4039803600e22b2c01b0ac9272e00d9030937f1a6c6cb49bba12e2f4a426c3ad014a21340e9849f24bd26ce31b9350935b0a34364498d8da635ba4c5c697174d261e37180a505c526160bd808d1b5d25ee0bd808d036525ae369862a92c710cc21d830492bf0a9492583468677006c19d843b11f10b5e16b839526d92556292916e85af1b7c25a82f90d9618dc16b44179e4225b439385df096a0be420b85d492a72f3496a8bd8860b006c220936d03320c124a4c72d07bf006c1ef4853a0c22f323e9c5df0f7118d62ef86df12a516e621989668afb0e540cf401b932e006a02ec3f50849006e02e801b12aa150e39f863480d71b643ce405d8036257a013c72b0fa5006e00d8a0300d61e3c2be801b0456009c4b589630a860ddc09283ab0bce01744c5877f13761b44947457d9a8e006c013857d06ee1d0c90d457d804e25341bb812500ba262c4dd83250d4a337200dc01b00d5083e1408c10841309a43498e7c816b17cc2dc40678dc21b2200dc01b00ce274c3c78985045632c44df86d51632272a033c377004d019610780b50411006e03285ef135e283c00d40658f1e08ac4b58cb1024a01942be88ef11da1d3c81a8743202e43343c183af07661b946ed89ad130e0e8c4ca8a2107d901964d98a19064a367a013c06700ca08ac0ba401b804e006c0a0896a8fd71774732477194a206b465646778a02113233ac5b1097919c634787928c6b1b4c34b862a8c330c9470140d7875a029437182e480d7035c03580671ae2166a2a1c06700ca009c00d814102dd13ce40387271e41088611092f686cf0ab41cf435980b24a5a18dc56120650afe15f8d7886171ca4392872b0cfe4aa496042bf9a1e35aa13fc5eb0b11090e36a82be82cf012c039414d946a150a04ac0951291039e07381ab0352395a073c00f034e375205ec0812201025661781ad034e36ba018c0bd04ea025407d832100e60074025803100ca119c9ac8155042e05c204ac0bd04ea0d144bb80310cea0254032816706ce090c07c816503e201cc3b2801d0482038427e85150a423fa47d68e0d1ce63a9c0738fe705de01dc08481e90299090e05e8273006219c433b809504fe090c3b282db8482320a13fc0bd02ce0d9c018817081cf039c70480ef1bf1039e07380e91f51059e0b386770ce200c405e827302aa3e4438f824302e1097e370831a848f38340d68f188487012c12f80c500e5059e05e82750062019407c8073003a119c8049348817b00c433a80950c321d9412080bd07d208ac82b8242817b00c430c80bd0cea4dcc3388095061609dc010807301f2091c13f8166848f1dac3bb83f084873f847f486ff1f5902f606f80cd141100c633886750062008405e837726e609dc06f827e848336dc7748ef90d362baa11fcb3516222adc31a8b3082372ff42f98c00817b00c400f8021047e090408d937306b202f2120c77b0ee21df405e835912a60ce208dc23f00620084888816b02361db405e83590c320fb211fc6710cea1dcc364812386ee4dca08dc6710cea1b22018c97702c605ac0b486770cea02ec121809500ca01cc06280cb0192033407e80fb023600cc2b580312222165c98887eb024602f43b98775151e0b9427d860514de0664123898d01aa324c64d870118e9046e121816900e6033433a80fd012a03ec06480c512ee05ac33880bb00ca00e4120823f12f6046c16d86710cea3b7427980bd0eee1dd469581cb131a214c06a8a6318cd263661d8c471886003c6208b07187125ee11f86710cea09fe2b38f4884871214200897b131a3e0423484cf2252037c13f82430d9d2636242804f00ca100422186770cea3e5c2af8fbb026e43544eb803892f7013c2428073080212140278f9700ca0314066931108d209cc338876288e311c46dc478da00a4044236901c80233494008878c9297172428e840e92474e6c0a348b3874a0e62407c7550b3234cc39587628f6b13fc261853922da024a3b1d2a11a4114be03c852e8e9b34442c244298ae6011421446b18ade1ac239ecd030ad2474a35ec21f0bce1bba358c56d0071188e6ac859a8bb305a47f045c78c5a07cc31145959b2a1d7a276c4ed1a1516361a3851f1d2114a602982608a231b8431f82a30d91134e1d282a523e5025624592eb0cda00dc04a80cb04f10f2683e867a8727020c269437d83ee0e4c6894373819203742a843118c7a18fc68842f1a1524a4c790427d87460e620cacd9b20f9046e364876d0ee6046c13e81948533168c2d08b2484fb159c13e875121aa265c72c427d8d5e1ac43a687630493122c88641958d92159c370876d0ef61de40ca80db0192180c2e981f703da0c841f641958b8e159c4fa86cf0d921db43b9877b0972046c03280212656059c0ca846900e6032c07d80f9049216542cc85cd0e4a3a5c1f6424981f2) (ReplayFast.packedGroup 6 0x4ec1d28f4b18ca0cd4150839f197221b255ccf15174928de51b8ab905d52c360768ce8901f1d44407422187520882470c0ed11c12b563c78ad48faf38c43eb48538f1e214a2bec1f70af9257e1d2895e904b177c5a44395872a2092573d34f16190e361c68ae69a53017c93f48a38ace228a481c1df12052cbe075924284cb077c132402581d6009219dce3106752b163708ac49647177c6dd48e18a02238214cc29926112c669388b1885332c8c14c85a5165d10162028d2580b21112593ce6d164d2136209884c9a43021c26a4d1182762532687c2d11c4933763c7916099af159c2fb922699a71e3c1158cb097b7159c9134bd3845605da5e8c19717a217543958d1697a3065c2eb430b8e3e0c2a5e7c46117961cac0a98d170b350416038810497971d4423091c293974a544e54ba98e2219320d9c3a30365281650282dc971303cc170402b8eae00aa5c1c6e519d92dee4208fb8931317fc4c44b519a52356c23d8d66968f31947bd4b278ace2e9217fd0fb05fd08b6589822d07520fb2581c05300ae075257cc21b03a928e62b58a3895c7179c3c790ac93171cc43ce468f8d4a1a3c4c58b0285ff09e417f82dc95230bfc1ff4a818196037c2a74455a1f6115251cc7552699281690c82e08faf3ee43eb8882931b0cbc4c649bb8bb61dfa4c6cae32105262e2d08af892cb43ec83a82dc92832c545989221167520ce2b3883291bf05c40ba804b23f5214e1159386908315842ee88de90770eac50245838e76158439643c599a200e21e1c3c3078a03822b2c5e90aca160c2c0843318c915962f485630aca319421d85888a530b7429482e0901f1c9c2c586788ffb1cfc2f990a48cf7334c22086ac85bf158433d42758d2e09d2114c9d30452038213ac75704161d5c13a82de8953055c40742758482055404586851a06118439391e7250217fc2fe827501c2274c038929087730ee425445fb8bb618b431385fb13a51f5e2188c64829f0ccc0a745f98bf212e42e842df85be1c3a33dc73b0ff90b7e33d875704820b7c52a86a50ea6022c3428461218205548f38af71a66487c9408679024a09d413985250e7a086c037816e87830f04070467b8eae090433d875704161af62308cf48cf71af433d870f8d4a2c0237bc327140e29aa35ec6a515ed19ee3ab86a514aa48845354385874a4cba015c24100550cf62b48ba4805745544778fa7048200aa0d9ca51163100ae5c3802b22aa23bc3a78b5f03664abc59341b396be4554477874f170e0c9419e824b0e7e337409281b31e0a2e1c3248e13199d06ce15281b3130e333a0d9c9fd0dc20a9497281b317ae265437886f314a203840c58b4a836723b481a88f50f4e34e48fc85ef0a4e25944a0867b179d06be1d993550be605ec1c240058fda25343568125035e00140d9439389761b1a0ddc3ad014a17b40e8402b837600ac5ec8b8917521ccc36986bd15260e4c5e888ff0ce70ecc81a9135218e17bc33993828d7b43040dd467382f2267a015c241005606ec35e86731a4a1af43878673970e2d7c1d98841147205e43398d108d7b335c5d3402b848206ec0158d13075617ac5c38b5f07662104417817924b900ae5d38b510da600aa33dc5f317a50e4e0bd8d8086d34dcc33d426f8f1e089413741bb8fae06ec5ec8b8917522d84369832d06d2214c3b48e53106e212c37286e7068230b45ed8dc707250da65c483b317b21b4c5e687d706d22f443b4884b228e05e42f0874717b21b4c3eb8d2086d30ecc19687470da6155c82688c1226223fc31789110bde17cc89a878517aa30b437285e7043e0a34313876d0d9106ee0dd8bcb17063d9469241bb8376262c35e86f7065a0ecc41d8d7d0d1e43a434f812d1bb646344168839226a0da241dc98b0376344c35e46f7968e263454045b58f1e16d235ec73f170e2d7c7828a91065a34b450386f7105d06ee0dd8bcb1eca344a1b4c383202506ee0dd86971a2606ee4c58b8716be0ecc9ae8bd70d7a178441d8b7b1376087c2b381bb0bee1f543a886250b2e36d40a18369121520ee5c38b5f076620bc420812502f20eac8b146bd970e262c5af935d17ae0ecc196873f0fae1af43428b7b1376087c41d8ccf271a1bdc52f8785024a499a5bdd2150dee40e235ec98b16be2e1c1d9882f108243f4687812502f24e3435e89ba93172e9c5bd898b1a4b1b4c3244d21a65a44c2689c6d321f9343e3eb8d130e861d6489588ef114a22445e58bcf0aae3a342ba84c71a1e0494209884d2719344e3eb912b170d10d611289df086a26ba426c5ed109934469028bce90771d1c4609131107624442f7835106a61e1413381430dca0f22687c8ef0fae333c4604cfb8de21bcc07049cf8de2273c28d890e99b30b848428528836306c42de470f8d2e1c3c5a34cd796a21c3e2af870e999f1b543698bc49983062c5894cbb9976330426184c11c0933067e384c91c0d32ee7048fd5098a3f22594ce450c590e4e1c98b60930f0eb44c3498b93162ea21c9c2551651006e00d8392817b006c05e480f8036203a358c01b0d611d8e00d87628e9b006c3a6473d80361cf2188c01b062132b600d8df6994b006c6f64b8f80362e3a632c01b1a21310e00d8ed69147006c4514435803610d2573c01b15cd141600d8504822f006c08b4c2f80363b0a5d2c01b259d07ee00d81fa9747)) (q (ReplayFast.packedGroup 6 0x1c6c105831d1a8e273c2fc86cd20ce12f433f803722bd18ae19682bf1656292c31586bd0d4a35a235ec6a515ba1bdc57b462b865a0afc34287570f7e0e4c484820b25ba090215fc73f12d60afc315892d22aa23bc3a78a4b0f262ebc8a6812509dd18ae49686bd0e7e292c37c86d31ab62bb4737862a8df30cb437086bd057e455447690350e7e2bbc3c98a1317ba168487e883317c233b437c87fc95df2c0472d8e4c925b0cb415f88098dc23a043df897d00fe027c6608a510b1a1ca41ef818f1ea517e64ef85e70bf2202235ec32d057e4b9c38d86e1044a179c3c78e951a8e1b24372933b122518ae5d68d0515dd0afe52582bf0c5624b4689915511da40d4477874f21fa396c39f86d5152a2ebc8a681251f722f840d78ced0be62e2c37390a717ce1af45e2462b857e292c1968d130c552eae1a3858d097918ae315839300a23e2a315c73f0c56396c36a8a9524422f7215fca4b065a0afc595892d925a2b166cb8baa925b4554477874f21fa1b5454a8baf26ae2f7215fc32d17561e3c11583b90eae3a04562839300a21efc18e8021003a008c0248277125a1adc15f4bab9ad243f215fce810dc20ea46128d0d0caa0f3c15f895e95db2eac6828aec9d2b0ea474a830687730ddc1dc4b2b8e762caa703cd030d5d292e3ab8a551a26292a660c2a512be2d2c1c2851f1981351e18e85e7044a0ea416681d119ba275c4d74307a5ce1b841d4826f1d020b741839053078d24b618e878f04562f4c2fd892d079e257a525ca4b0f262d8a595c6e11add2aee703862a870709d487e432d865a09d41c1435188b228d2196cec307062aec34b875704821a1476683510e7e1d5c31b82410d0a1cc43a88461165637f4185867f14aa1b949b990df206e1da41d78d47106e09f492d832d15b90d463ab82410d0a2cac1a88dfd0de626bc2ff8ea086a31d5c342824106a23b36230830b1ae10d463ab8a550e6223fc81a8769106e1cfc3ab863704821a143a884611bfa0c2c33f86e526e61e141d7827d06a2482492d931514fd2aee34b86a515753ace75991549d871d5c10583829d832c6c0e18b1e9d77180c2cd4eb3a47223ba187c30f07d922063c788809d5f38c42b08b448f6b03a43da4ead84864aac4a3c6e5128d1d362af874c9d570eac1bb91ae9d43277c4e98ad480331c9c00c4e9386ee08ac6d24d61845605547498d6102e93a6e1bb86609d2f0f54981433d867a00e439584650b393a561bb85b49d2708ac745c15502e1357e10e837726d124a66af90da914714dc3fe4833906625f42f083ad120a228c589829f05b91d66096892920821d62743c22b0c49380636a8e008f533e7c4774393958a01543df42a783f2038204cc099013e33ec1c941b3854e06ca32ac78f13750e0e39f8b2b0c550cb6398876910961ea439f832c86a31cc43b4884b0f521cfc56e8ad1065b0ecc729832d06a20d4c32a83829cff2f7c0468b348ab307a42ac4e7d81924a9a736c09923c5199636b85cb0cca2cea331c6631a6539a633492029ccb059424e492182d64de224cc4af01c10afe8338921057e12640154af38d362bca687c0531a1d396e36a8be29ad31b546b44e5795be1a6c5e04e558dae1b4c55d4e358e4e1b1a6e5c4950936144c6e54e2b97e6108c5f246478d32191a59dc6d31675389695b879c9c33274c24b49539b72254a70ac73321e520a659a8bdf011a2a722f8c8290be2003a704c4390fd5014656280510f7d1fee1ef87fb00710e4e6b3808307be0e4c01c45839c62160a703c70b1b553816318865a9c0714943af4dff8da61b5c58f4b3b8dae2cea6fec637251537e62f684b52686228a063c28d02f2031a6fbc56714c137b63998eba8b070f7c2c144ad895a12d43af4809901203822e5c6d70b953766246862c8d7318fc1ef86b90106359a6eac1930bc215b425d85d69b9f19246a34dcb81fa153a6e3c63d0ff71fec6bb4d7d8196033437a46b987be1b0435c80d11af936ee7df8fb71f891e361558d7688e311c47fb8dbb200611cc7fd44718f1a11c480084751ff136ee23c846f201d115e20484570ebd2ab655682dc9b7336e46dd8bf6855f1b7c0e682af0d8d36ee20e842117d136e620f842117bd2f1e8138bc69b6f150436f90769b6b1b543698be89b571ccc8444d9f806a177425d89e29b3720942ef8c5b007136360f48ef29afb18f46b3908d0de935de25981cc920b12e44824d638ede0f9c6794b2b8dae1b543698b2a9ac3012c83748fba25223ea147c28f197d357e0fc859a859302341644cc39ac6358423e847f1abd136698e8cc309b132fe31b833c8ee31dc465f433d9e2a0cf401c4a4d821229346e84d718c6e33da6b1cd611ac611e46bc4bb3806a110a135c26b17660fb26b0cd611aee11ec6bf4bc7978e14d45ea4aeba1fa2baa6b7c5e31255194e32986550cae3f4a329cf6b0ca63dda6b5cfe11f961324706425984b21b22157c309055d359e36486cb010a0f7a5a8d15f1d5e0fb24e5c05908850ade79a8deb056e3d7215fcb51057d1c8e39387231395359681a92c68e2305948ec46478e6a216445c84210c8e1c448164d5b8db243f26acc6d70c55351e91a8b909a7725dc1724c8d8e2215e2268c5350daa2b6464684d10e124dbc17781df21fd21367468575024a213269ac08300fe0b8a696c9771a4d34ae03f8abc9693) (q (ReplayFast.packedGroup 6 0x3b0e3808f7702423dd24fccf7303be01dc6018f6f0a0611fc07189f910e246fc44285b10a7212fc2618ec293f3080c23f8c031a4e01c431289f888ff300c7b78f7108f211cc23f8d271ed23dac7ba80fb02423b267b186ff1eed3b1e7308b791ed93b0e8338f6c99cf215c673452b835a14ac6f44ebb9806388637f8f6e998b1bfc7b14c5b88061102623ce0f1a0d300e07e8d2697bb406476d4ba19cc206b41024b79834a06a476d8113198928f63618f5c9403182c7b949d794de3b6a4beca1511f31b0c7b648078fba3982393c733140113ce623877e818f12d436f83b3018e1b9427986cb0bde0a34863917318591b0625a82eb0756255462d87270a32029447c856f0dc628f436082f90ebe0a8c3a8880706722e82403c6e3096a165417580a501ae25f46b189d717b91b0639487210c7e1b045d089868e4f029447c856f096a1b8c40385110d961c9c394871b0e420a7c9b68b79174203020e9c1d3051a38822b7c1910ade4db2063c74707661e144888843185a031c8a34b798bda0bac4eb85d09617300c5858b789a831cd490e438d87524d7c152838512be158c1ce851f20d20e32646c3a90dc20a941c2895f0a3e232e6be9069140922563a383b324a50d061a088cb106a193444a8c8c961726fc585499989ae41645658d41087a4dfc4cc8fb891f723ec6614a87950e04b45c94ea58b9a4d8a750c0e504093a5695e80909d2706a47064e8f995a2c5a1b0c25d18d20d7e1b08e2506be493458b4e2596120d7c5a04d1b8dae4a8a67fd0bd2299207612582be88371a941ae42c384a60b0c40e90b1118e4984389841a995f1ccc39b8b5e86af0d5c58e4201842e08023c5c23b0f151906031807d0a0e1ef2140c7b110d219040eb41278462049c140926897c316642cd8567213519ae598923116d1162e03f808509ed13662c5866a825f330c09784d897ab1b4c712496d92da255255dce1b157641125e8cf530e520d1a4b6c3a70bc21b7c25a8be112da2f4438e872720ca346a0bec699083e090c0be864e84a3094456949678e6e33fa350c55f12ce104c7098c3518022f5458286a1024a1b4c5b98253195d0b2e165825c9a2b23bc47688a5206a251a286d11310ca143468a8db29d030a7c1714e6f806a37c25d9c01f17651bd628c86f49c8f1dbc7834dc78a4a46ea6e0cf6b0a1a3dca073c0e71d8e039c6e08e4697130ea41ea8b891409256e4ad87d70ac200848428dc68f7f1d540a745b5845610d42da40ada28202b43df4e5b8bbe12d44f14e4d825a3c3c4b145b7882616da705c5f31c15382636b86930dce382270dc6d71c1345449514e038dce46e23dfcd3702ed16d62da87bf10a5203e342820b101e09026fcc12d15f532b659a812d14ed18ee2af863b1959115e36f8df887e31db43bd83f088231b7c22b84b3082104fe09f8e089bf718dc23284b3086610426f8c349088216126d5c6db1b55191e36986469bdf0eac10e84f89b9f0cbc9af4dab84aa36aa6e4c63d0329120e3b784829b8f42045564d9f8dbe3c8425a8d048e7b0554681873d04e621126cbccfb1d89017692b805c85a71b8c16982be942f1c2c50b4d8d92ee01cc02784fa9b1315a401c480f82aa118468191e70ace4d1c764880e9aef30d42f48dfa826b007c0c88135250d358636f84b3085e4152517c74f108628ba6adc63719f64a2a6a3c5ed0142443a68dc6df20fe1b1c0e6809b0035344e6ea8dc69a1b1c9c1ef819126d9341670186c6998312cc01c4955874e2f843938954895b12cc217863d2549063e0c78135039d116e36f84ac88af116c22b4c43988636347474c4383c20794752445f8d6e1abc22f8496971f2f145c74acd9982134a362ca651d8a0ab401c449999f6126227cc139257112be2578a5083f70eac3948f4b0c7e18f40fd8acd09f2016472744f98c7e18f439486df0bda09f40fd86c509f12f8625a92e089331b7c76286c7055612624aac5ed096a201c4b6819317a225525eec6df096a201c5ee8cfb0ebd2f762f684b5031a17525e2c03722b52be69728a50945f4534517909e89a323dc45f88f50f4e23bc43d8f9909a1160657c8acc891b12342c0496382f63f5a19dc5611c621cec1d186df186a3c849b6865512c6066483880f706751ff63fe8e58975b37bc32c8e1a968b028c2214b19a4a2186257cc2ad1631258e2b0896321512bbe42b915295db028c21b88f8928f33b44a3871685af12d41a3895f0e4e0b5a562cdf11fae069c7e04ac38ac2201c79086e525dd2aee372828d1d891a7e34b8ac515da1a7c15f824b0f262aea34fc69f15852bb634b86d9057e092c55d4a4b8d4a2bf2355c3350d5528e624f828d0d9915e62118578942704b41a18645207525ae13a8d12925b18dc5a248338b62419a3fed3731c9106d685081b48f271b4c3c947bf9b921ab22dac22b02aa3a4c46f8d6119ba1df42da47938daa2d8a3c6c1531d751aae31f86aa8eb315846cf46f9806a28e22dcc63d0f19158e31e8d76872b158c2dc438f871e0e52116c0c50459105e9368af885af0b5c20b46f7819a310a1c6c08107191af63708c4d1a362c4a263cdcf098d18ae2d18758860f1b740bf42bf857e1a5c15f830704ea1a143ab820b04823b3439f8aef0d4a17e657b8d691b110c1e15f8275065a1d5c18386970c550c1e370868525ce25f4183871d0e32) (ReplayFast.packedGroup 6 0x2854435889f10ce21741da8f6907ee3a7c21385b10a8621b42d681f914010ed602e838f871e04ea02ec05d1ed204ec2c88f71093a04ec7b783b50c1e3994786449d80ba3da409d83db890a349a1dacd2702ca01747b48f6f027611ac78680ed1a4e12140ad8f6b1d32140415ac1db02961fc4655414b90ca444c2268015028d01767b88f6f027611ac02e8f73056a3c340a581f785d23a620a5c1df01da140c30483db0bea16c40a58edb021a483c7d087d9034a22340b385388297044c24e8167033a14e40fb88891a523d9c88a83b5029512760d281bd0a5637aa1edc0ed116a215444587f90a720f6c570405d80ba0ad4786405d882604ec02e8e9902b61cba02ecf6f1ee2183c076813b08d612740b3805d1db6044c0fc8ddd110e067202ecf6f0276349c7b8860f08d6017490781750fb23dac450848b08c216b43478f74893b076c7b78f71034a3d5c3f987af062e37ac0de8d8f1db50f6e0d2816682eb2b3c1ed416780ae12fc26488271bd504ee8a486b704823dd202ecd2700ba015c0b3405d8abe3ac40ba813b093a3dac61a846b1ede15c402b88271bd601747b485918922349a02ec3db0082132402e449d8916349a09dcf7102ea3dbc09d8c3520f61274693848502ca220c786860f0b21127683d855f1eea12740ad8d0304151646484906719760df65f2869f17c505d60ba854906fa16447b6846b1ed20fdc2b887e1132237ac02084c5084a216c4328a151ed61224693459182ea11fe02b85130a9d0df61be838f891e349a1bec54902eb015c0ba8f6b0a2a276c71e41759c7a05d4174c15b1a4d05d626b8f6d0a0e139c5118deb056a3c340318f71097e15c474c837d08ee3dd47868e9903b6039402b8137027605d48f488131e6a3d8c01f8d07057a1ec43d68907222a2cbc174920f1ece2f747ae437d87f624e450a8e9f1ee621ac2d885170c0a42440fc8365a41e3b6a15ac1651a4d043e73b8b8e820f0ac43da40ff8cde216a079c4c9021d015e1c782b51ee63b3478681df18063dbc306850308fe038c07f853911161fdc10380f31cc23b347868057019206940d48c5a81ff300c4038f6e81e7300c7b782b51ee63b34786860d0a0611fc071803d035a14ac7b480f325860242079c05718063dbc06684bf0986270c7b64057856a041c3958c031ede16c41b2837d1db6174c3bc877d0bbe03cc6f581a903563c3473080f901fe3d8c2c8805700b234fc79a82e51ed20af42648ab48b23041c2d8836506fa3b6c0798deb0356398408a82b5133e462a079c2b5020e16c41be899f1db60d940d280f31e1a069c73081151dd90df61be838f9dba37aa1bec10706ca06941be8f67056a3dcc0f58c031ede038c69380f91e1a18341c7820c86cb3b446018f6f056a3dcc28180e306c914ae26492c3062d0e3e15a8f7303be300c7b7860d00ee140c23f80e30fe21fe444685390f02130c7bb8f6d0d860bcc4fc887100c63daa1b2c60d03be17d442a87f9040d0ad669383651ed211fc6018f6f01c603ec07880f90b223d8c6f58f0d1ed6163c7b88e990c1e076c29586ff1cc23ddc02582b50f621ecc88a889d0fee483c2d38ae11db615c40d2902e856b041c3928c031ede31b418b852d034a06a415a8edb1eba0e3c767459186ca3da40788deb0082300c7b784c907b6219c43987af12f90d962c88d27020e1c9439580c5009e0d942cc8401144228d4873436581f23c340788deb009e041c23f8c031ede03141b2858f1ed6056c73081ad007a331c7b684031442439a2c8ced10406349c07d83e8820f041c69342ed89fe3db2083cf7105da11fc6018f6f01c6032407880f91bd63c3430781071ed213242c881a5035a06a47308edb16f221b4443cf6d0b6213fc5778df28b2303c46f58c031ede041c7b484c91ee203e4786860f08fe038c18b87b30f6e1fdc4468539017e3d5a26cc58f1d31041e0838f6b01f63d8c1768c031ede03346368401090a136447c410781e237ac07c8f0d1ee20bb46018f6f01c603146368a3d1ed2013c44384bf09863db4201894b19e23a942d88edb035207646808183020e04344a485911d31340630787db2205221e6018f6f0a0203e47868f7105da11fc4708889110e21a443987af1e5225f60788deb01f23c343ee8e6101c60324048897d034a06a42d88c5b90da3b6a51ec0f91e1a03c46f58c031ede13249bd88e092fb038c06487dd01223404763466f90ca0f6a176cc031ede3dcc33782ec91f31c047ba466f8c123dc2176cf7305da3dac76e8deb1da201dc0318c031ede140c23f80e30cde09944428539100f349c25f84c3099203ec7b68f691ec6013c3808f750922316a337c66f18063dbc281847f1a4e03ec7b182e91eba201c444886912f9201e23f8c031ede038c29c84c311f119be7bb8ebb0cdd0bb67b98ed705da3db469380fb1ec60bbc1748a3d1eed0bb66018f6f0a063b0c44388730f5e0bb4337cf6301f6349a176cc031ede31b417682ef05d23d9c7bb8f5d1dba37ac2618d071e6a08e47728f6900b6349c07c866f100e3c32772cdf3062e16c42d981a50afa3b6a337c0cd018a1004242803908d2425433791e49dbb03c46934ec388fe300c7b780e30a72130c2608deb1ed203d47b182ef1d853b5e4fc8deb01ea3d8c6018f6f0dfe1c047bb8f750cce35f24fcc9f91da33c34766c0f91a4d)))) (q (q (ReplayFast.packedGroup 6 0x3dac7b880bf02be3a640208e6108de079c0088321a0e63dca05fcf71008211ac00885270282124c7b48f75017e07a60af8e98817f3dac1fa80411cc215cc0318203007a01dc02b8c6b0212079c7b981f303d227b479e80bf0ca637445268efb00361f443ec83291eba2174450823308521a242d541e98ae600f4433886b10ba227c21285a7099618520f3ccc9212631ea008cf6b1ee201047308f6f002a03a40d281ab1db6057c74c801103ce3dcc30481e883cf173428e908e802314040208e6100ae31b430381e91ee6173428286211bba186c70e82e7006a00449b181e70f720e2c7b341e9821214040f4850d1246221444c85390ce216b2174cd270082398401e8f7100ae03940ef81ad0c160d3c00a8207097e05043fa8f6910d231ec7b58489020d0ade0208e611ee2015c08384d71ed215cc25f84090a36425415b8f731b0a15443038d2702be317c78642b78b620104730858f0b9a3a6476d81e11839041e28d854c812321947b6851b0a3e3dac7bb86e72475005669382e9002a016c0208e610122042474c810b1db607d47b7803d00ae47a47ba807302be11ac7868f710c1e1bec3808f771ec60ae41818f6d020e0c8200ac08700ae3cd400a82b1056e0af47ff8f62802b3dbc07480411cc200f404787b110d20d947ba82e91a4e013c048810b1db602040848e99002a015c039815f08d612147868f711ed6183c40a8501089e07740ef86531ece27d47b943659a4e0ba402b87fe8123349c1748057241602420fbc4031aae419a048cf6f05d23dc41b281b70082398401e8091097e07dc09887c50f9a1f6c45083811ee618242d34381880601047308ea519e23b6c2d8882b13823c340f185c11ecd07de7b7836505d2100c04884bf009e15c421f84911eea1bec3808f771ec638dc3c682b881233dbc7b5850105d23dc41b281b701d20104730803d00ae02443d887b710d21f2444681310a7223842b886091e1a3dcc229850503ee12447ba87010ca60c0c7b1436585d2015c693836508d637121b2c2e90082398401e8f6f1eda349c02b8cc724163daa174cf6f1ed20ba423c8f7085d33dbc7b480411cc23dc4079c3170f621f2407485731e3e005407942838b1e05c2138c4df00ae342c02084ef09be100c02a844483ef36fc6f580e903ee100c7b5850100823984027843f097e3dc4138815f1e1a1f748b688e084e33dac042804100ae3a642cd8d3302e2147428282e700224d6c0f38edb1ece173449382831e9107de7b584731ee106de23580571b8a349a05ec0770082398402b810903d23a746e882e70fa202f43d787dd1e1905d68e491b10345059e74c81db008239840d68de9222a1fd47504159808239840d3810b1ee23c7c69381411ed1051e02b8ba30a26010473087df109e051c7b18a0b06020e020a3c0411cc2042c0ec87df030616c402b8ba302863ddc07582071ee241647b480411cc2042c08a8f1f0c161f147b988650b1e14ac7b541438606024c7b141418806013c2478d7a822b080c020817082273c7c086cdd30f89024e075820480bb31ec94e8f1e808307dc6938093008201740b28f0d1ede03b40898edb03c2181c8d2920e8083024c08a8035003e00b401980411ed631b465f905a81270434049805d1a4e012c356814080830174020810d0d59010604981471bd601046c88e988083050c02080570126051c6f592550dc611240868f6900ba31b42cd85f70bfe0ea413890651db605d47b741478892024c02e8607028e3dbc1748e990b3617dc2ff861f10da3c340b38eda808305647b6850700ae024c4138deb021a3da4262804107ea3dc4237805d0c0e1f04433886b10ba227c21385430b59056602b8093104e37ac0a38f6f0892017430382e91d3205646e0861f1e1a059c6f28eda82cf363c5c0415981263dc40868f6908de017430387c110d6424444f920f0b5a3b6c15f81131bad051e7b8810d1ed211bc049805d0c0e14040b380e926f614e2086c09300ba015c0db84ed0bca176c6f581471ed60ed41b28f6d20b2137471b8f6f1ee618946e08f7701d221440ac8edb18863a64297810d0dd6248a1dac1471ed63dc423982ec86cb024c02b81b709da37ac02e86070a0e0fec693815b1d320594786844d01ca3df443541b7836e0bb61c78f6e836f149c66e805c828f349c02c8057090a01ca09dc4bf09be0bb429c40b9a0ce164a049c43500bb04ec235805d076a3da40a38093034a11fc25f84db1bd60104693848902b63dac74c80b901221ec43d691150a1a483c4eb8f72817304ec02e809308fe051c26d8deb076a3da469384891ed63dc40ad8e99017203944f68f0d10d606dc848836488ff017423f81468127051c02e80570126136c413409380ba051c1da8f69027611ac6f58d27092612247ba8f6b02ca3c3407285911e6a190c1fa8deb0082144c02b854f097e109c42d885f10ca1ec473580931eee1b0c15b45919a4e04ec02e848902b6124c7ba804b028e0214636907b1a66203c1058b970e462ae2295c50f13d9051e1748146893b0b9c07041479ee23a647b683b51ed2017409d846b1a4e12247b58a1510ce21ac3d79091241e3b6c0a381a5036e06f47868deb008203946a44147827611ac02e84891ed628544359091241e3b6c1da8f6902ca3c340ed81470006127425f84c5121237aa24ec13b08d6) (ReplayFast.packedGroup 6 0x398408580111bd63dc478f87c522261f6c66481831d3216c425e84db1ede23f405e4091802237ac6938049002e3dcc0068edb1ee2010473080570152136c26f8f6f1ed211e430485730b4e0104730810b113622643e391131e3e33240d380e880bb00446f58d2700923dc40208e6100ae3dac02e80a9097e136c26f8f6f01663da202ec0171ee63dc47b580411cc2003476d810b002237ac0d2805d04e23da200bcd27012200446f584df1ed2136c7b784bf1ee20104730801701663daa074ce99017b057c7864017812200446f580bd014602940208e611ee2137c7b48573008a136c7b784791a5e12fc00b800d1db6042c20480e91e6a03fc78f8a8d0f9a122c4318f750c8610b207fcf6f01fe122c47589d91d9103fe0208e611e6a3dc47b485731a5e3dd43218bb502f642a45f540e9812200446f580bd014a136c7b7805722ca447447c8f62817b097402080111bd6024426f8f6900ae39840068edb021612fc26d8f6f01d2029c0d280bd1e1a3dc478f8d27008a11e42b987cd10c610941fc842d0f8a1f6c2f7849f18d63cd432290510306057c0f08e98812300446f58091161e349a048c0111bd60244074c0491a4d02460488f69008239840068edb021600446f58f7100ae02a40d28f1f0f8a02f478681c501d102f60208e611ee2003476d810b1e3e1f240ec88fd1ede02f40fe811481d30eb40d28edb0082015c63686ef1c3e141414f8f5d0fc60f647b34091802209c46f54017801a00446f58f710082398402b80170b92170c07480910ae63da402a8ae681d3005c2e185c9001a01047308057007601145738f6881230dfc0208e61001a3b6c08580111bd6015c0488f0d01d21f7c3e480ff02623da40d2835481ff015c2828017008239840068edb021600446f58f711e3e0694693808500924504484829d0962288484e40e980ae141400b85b106fe0104730800d1db6042c0088deb010a06240c381e3034a3d9c4fa83011eee3d8c4fd8e20802f0dfc28e800d1db600446f58f710082398402b89c51ed201142b980911e1a005c28240b381fe27a2048c10b034e354c4274017808239847b880111bd614744e28f690ae601141bf800d1db6042c17382ab1eba005c09887c5227a02cc14b822f04660ac48648f34802f00446f58057034a005c054802326c5005e0208e61001a00446f582ab1eba3dc428e89c51ed215cc0428d2f0966005c3948a211022012405180531ec63cd469f82b3156d005e15583bb074100360088deb010a015c0068f730a3a17340fc80e1002e06946ee819f0066007c08f80a9014e4d7c271829d074a0c04294401781d23dbc7b880111bd600347b9851d0b9a27147b48479008239842b9804503f2015c04280e101223a640848f1f0f8a1f3489e886510c6294c7b59067097e109400b80b31c3a06e4786860f161902ce173837f05560a6c7ae4091801a3dcc0088deb008227fc0dc8177002237ac0068f7313fe06e478681bf0b9a068c08c851d138a3da40fc8057010a03840748f6f1ee2012404884bf09c602cc155858113ea359a059c479008239842b9804507e610242128f6b0163217c44488e0812300446f58f7101d23dbc0068f7313fe06e4786860f0b9a14744e28f6908f20104730857326c6264c1f9893f1ed500360748f6f002237ac7b8849f008239843048d27016202cc0dc8f0d03be043407682070fea1fc488a8cc91d3207d408c800d1ed2137c0db8091010a015c0a080e0801b03b430481df040e1fd43e487f1010a127c0208e6100ae11e478f8009001a024424e8264816702c40088deb01d23dbc6938f710c1217bc0208e611212137c2708f691a5e15cc7bf8a98816300446f580e91ede349c7b886090a06010473081a5121212fc26f8f69008a15cc23c80b10a72222442f889d085a150c2d740b181d23dbc7b880111bd6069424f8d271212137c7b484790082398402284bf228218242818179016602c407680ef1e1a3d8c0af82cd22ca3a647ae8f35046615642ad81b081d300446f584db01d206940a340e9820e173c6368057002237ac07484db028642640a3414380ae00446f584db1746050c0a3c9091a4d050e0838c6d00ae00446f580e91ee6136c7b88085037247fc78681df021a349c0a0c2e700922c3c01c82b1053e08bc2888f5d052a4bb40a1410d8c16010473083f3080610247b48f6b0ae611bc49f410798da015c0088deb01d23dcc26d85131ee2010473089d1138a419c25e81b91ed23dac1f98f0d0ae611bc49c40e989b617340fc8ea513a200d4011863d037e436c05586e11d2241948a140119ee201047308057010e00f40088f0d01ca06b417480151ee603a476d85cd03f241645d18f690ae6041c74c8ce90c0e29ba083c5cd13fe05d40d183a712162a02074c0111e1a0ba47b980411cc206b400a811503fa02f43e48158817b1fd40a340119a4e3dc40208e6100ae31b40088409017e3da42b980bd0912416c08382b702be3a640748edb021a3572074c637010a07b458381411b2e0aac99c40bd802202fc7b4851b010e01047308c6d1ede005426481a503563b6c0f6815f1d320ca405e8f73132617346db8604817b03a428180bc8653102428d9095028237746c2819c8283133c0428033003e047c65f40bf80ae482a008cf7100823dac05f8f6902823dbc2398010817f)) (q (ReplayFast.packedGroup 6 0x15842b78ac31daa0f7a059c269000102c62b784b50dbe28c4175845701420f7c3fd82a905f1024e24f83468123155c426406381863bbc12588ef1086015e2f683ad014a074c4c3404999fa02e2022c09f05c1010e4cb8bef0a862fca020cbf307061b4c5f7401b8e6e0d6a00bc5e5057d0056045807f010645c41368982801b1dec3b683f1102e0faa004c02d006612a2000cd27000202fc7b880091ede00347b680411cc23da402283f708f213042b9842519ce216a004d05f00123c340f48f711ed200042448057237a3cd400b80411cc2042402f800d1eda0fdc02280091e1a01f400d87950fa2005200dc00d1eda0fdc26280411cc215cc0228043085604240048f0d049a04cc00d87c48087010473080091e1a216c00dd113002b3324190400180123c34000815f1a4d00067b5800d1eda0fec2838001002a00347b68f6b1d32000400d8a1508d60fec2838d2700823984084806300fa015c0a4920f21ba0d1476d8f67237a3cd402184a710ea1e5c1198d751eb9006e0068f6d07f6141c1bd4015996e1f42000ce99001a3db47b584bf00023da42628deb1a4e01047308109001a3db428380091e1a01244848bc3034a3b6c7b881e108de3c7c0a587c48027187c98740019d320bb425f80411cc204240068f6d1ed60fec03180091e1a01f402b84c3098237ac7b48055185642bc5e181a51db6078400980ef1ec60b341688f711eba3cd400082331df5004e0f080411cc204247b580091e1a00347b680130fa24454883864103060b9c2d98f7303e6280c2928f7705de0bd47b182cd1eb9004e0f080411ba23982004c009003600546968dea8013002400d8f6f0c1a03b40068f6d0a120104730846b00263da402283f7098214e4444885f13ba3dc2009c01307b63daa009c46b003600546f580091ede183407681df001a3db402b83fb01223da47b8867710d621a43fb888900263d5a048c00d1eda0fec004801b1ede18340768509098214e444488690ced01762628d4a803700347b6838f1ed200240208e611ee215cc693801b1db601742d88091022a47240d1827f012611bc7b590571ee20e3c7b4800d1eda010473085730012006c76d80911a4e045402e85b12392068c13f809308fa3dd41d382031dc2242a049c0091ee2182c5e49333133600ac5e64091801a3db41c78f690012349c0208e610ae60fdc235848912723daa02ec38f1ed200247b880411cc215cc305805d1132024423585a681233dc402e8899008239840068f6d00120e3c7b485090ae6182c1fb80571206169c458846f10e63dac2528515234d01760068f6d001222bc481401b8216069c2d98f1f1aa220aa004cf73001a3db400485071ed6163c08a40099ee6080c004801b00ba3dba00dcd270036417c7b4401b9ee200246938f7308de3dac0598deb0b1e059a004cd2700123ddc0488f671ee6080c0208057016e02f404982f30162006a05ecf7300c63dac02f84d8816f3dcc101804101da03940758f6f1bd63d8c03f80b7016307f40b8409380123ddc0488f6703ba3dc40068f6d00fa010473080570f7a21c442f87f1017a37ac0248093034a02a425f820d0c0e183c0398f6f20ae123c7b589e91ed1024e0ee800d1eda01f443887f1017a37ac3de885f1dfa024c7ab86071ec63dbc6718ee1091e3dd40588f68817b07740208ba0801300247b480bd1bd60e3c00a40bd80123da47b9820300ae31b405e846b00ba3dbc28b91f719b6139c07440bd9a4e00247b480911ece0bec7b88f730406010402b8c6d05063dac03180bd1ede145c8fb8cdb09ce123c074c3ad07fa41942a540bd83ba00347b6807d00ae03b43078a671dfa2234009c1a50276342a004cf71001a3db40208e61082615cc693801300be00240318e991ed602f46f580b301d212fc26089091ede09fc24489f681d300347b683f700823984022842510b6218442b87cb094a04c42d881a5034e472476d40bd898a350a009c00d1eda01f40488f6703ba0bec69380411cc2004c0598deb01ca131464a87ba816711ac4bb40139ee202447b38d27008239842b984131ee6004c07680e501d63dbc6f58f631dc23dd4058885b10ca2d9c7b58489223613a479a85891cb902c60068f6d07ee01047308573008a10a42128643097e343c79a4013801a3db403e81dd05f6349c1fb80411cc215cc02287bd0f7635b43e4885f225a1fc421284bf098a37ac0248909161e069415880931e3e3d8c009901b0f363d72048c203008205dc0208e611ee202c47b485731ee600347b6805701223ddc0e489f51bd602042628d4302163b6a048c0411cc202c47b480451ee607fc02b80910a2e28247ae8203001a3db417a80b313c2020403f8edb03960f8c6f58919098a1572059c00d1eda3d747b480571ec602cc249902b1e6a39e440c8877234e142a059cf630dfa3dd2058c38f0123349c00a8deb1ee23dbc7b9800d1eda010473080911ed602cc7b484c1016202f2059cf6f00ae3dcc00a8deb00fe27d47bb86fb1eea124405940bd898227a2059c015002d024602b807f13ea3ddc0ff852101c20c04662405d9ee2010423982831ed5005e4bb8dea802b010473081ad0029004623685011b661f6443787c0801b01040088deb1a4e012402e800d1ed2137c24281f6801b02440d2805d0812146c693800d1db6005c7b981e50082) (q (ReplayFast.packedGroup 6 0x29641c38821058d03ae137893b075a1e3c03b807b07522cac3708a33070e21241e089ef054a0b0c4dd80eb186626d40cc8eed025a30ea161c93b00f201f403b8a411b5222b43f782c2870f09bc49d807900ee1fb4161cea9136909be1d6807500f201ec13782c3136a4b9c52c871b0da60edc1c389ee876f16341dac6e1054a2be2161c9611302296403d82c3136909be4da83ad076a27bc13782c1a5ce1c7c9af426f876a27bc1d6826f062608943c7807900fa01dc03d898112c2093c16083b710361c5419190b504fa22f417e8a4107fe18a42df43b580f601e41da43c191c626d21d6c3ad0782265c4da8a4100f201f42dd85f3114e22b445590b11096245c47189ef1d3627543a393550f060ebc37283851302496c4b043c1932e293a1d6c997136a1cdc1e08981078a1da441183ac878b1b5c4c043c18e6e0f0443c887f226a216447189ef05ae286c36c8a588783293c03e80771dc6286c03c807b05ae27bc1dac3870da629621d6c07700f60e4e1638a5887031a5c75940a18bda1b7c82a84fb01420e2a19cc3bf07810c1636b8b1485db0bb40c4427980b2491418284b5164509b60f8826084cb336416e425ba2fe0b920c2c20b1bd901460c28883186a01440f8c03703e101460c283a90abe2b943f0825b0e9a06143568c3508b23e2c1d4855f15ca1f8412d8311254a372c4cb805102ba381a028cbc5030a1f843b790d71f1604dc3bc855f0d5a2b948608c35021e0ea439d80511a6a2ab418882a30e9a0ce49628459254a1abc6e541f18dc218fc1da418587020614218855f15ca430461a810f075217742bf81f104b700bc13241f18dc2096c61581f107aa2e24269829f078d096e37083a9078a2ab4151857d007205440b7934504f106164cb8e3b165610c4209855f15ca430461a810f075206141c0876f0bba15fc24183ed04b60f1418f8aa5057e0e4c1368db517960eb21c0c6e10862157c5728c351ef604dc10383d90fae00e4041838087b31b8421890c1186a0ea439d82a30a221b341c084b912b61d4446541858dc210c42af8ae5218230d41d4873b18560f647bd8185026e253c1edd1f305ca08e401c43d9844e085c8608c3518561b84218855f15ca0ea42ee857f078a34d413643c58dc2098411e83b585460e02136c3a904da0e4c76f80e1033e00e422e8151268a16621d6cb0b041637b41d0cb9f18022ff444a8bc0871f00e45108d44871b1dbc03442658ef2098469a410f821e0cc41998265071a021401c840919e90e36087872906620ccc13286e10abe1b340418039071a1004677438d84ca043c19883330dc21ca4366808300724bf423184650d750e2e0428cc084cb04f47dc8cf5021e0994394855f0ece253437083a920ce1b1c3728f8b00b610e402a8121057e0b940f08db5178e0c4c71d8e6687031b246f186cc84cb043c19983310dc20ea41328d35007236647c54265821e0cc4130410f821e24cc31f86e10eaa0ea42af873b02aa3e2c13281570872098469a8948821f1d5449981370c7a18fc37083a90abe1cec0878d3518c909e6242921682af15ac0ab8d0307020efc019827906ee1efa1c0c33325190dee02d804d092d0de622e92171b1216621b2cc3f0efd0d56528839a869f4dcc7e682dc8683016c6f8433d84a61a3434140a7814e02a41d491d68643094c36c84230681047e1a6811e805300a43674209875e082212dd27104b50c6e2178410805b00b49bf43018da64a3a164c31505910bd65a6812d15090bce4fa83ec85db45340b342e98d2e2c2a168c0d3185e371a166c7691c2a20dc54142b7a296059a016c033005a15945d942b39f720c6c737819c85530c948da8dda853b18c46d5429b8832393214bc24f02fd0a5636b801a85130ecc9424283918a094c3254271827a04dc3ac8a350b05043662a810c8013007c0044045875a0112136c6e11d0109ae2af8dfa84cb18dc6e4418f874e063a00cc721003109461d68e6c83ef1cec6b741018f1e07da009c101002507be37881ee849b1d4419e40998dc20262114c78f045106ce06881b284670eac135422d82d21c4200cc71b0031083639d8eae840f18dc35c41f7819208b20f4c3771fc5079636b8d8a83c7265c0ec41e19ef61dbc46941d9830e09043698aea83a709d48aa418783a607645c38377030e19845d34187830e1cfc0ec8b8704ea1d6c477884316be32bc97d882f1182092c09281e11e09061e0f185ef03b22e1c1bc8bd90abe07645c38b5f195e27f439f82750eb6405c4778bd71d362e9c41788c1024a333c3b3818683c7076466a8b8683c34e3402b8cce83b30d1401581d3932e2f620e4c62b008506264cb8188838b0ebc0dfc38d191906e636a87a710fe22e4492841f0c5e3ab20dbc3c31b9d024644888a5012106260c48b7283631b9470d41898a862dc20c3c73b0abe37ec49640b381662c2a0c1c7370dae24020bbd2e50ef208820bac315049e39ec9304167977a2d544df8ada82b32eb4716414b937e2bfa083c107163905261d48e1e828f12fc15f41439cfe02348d44141825a350209dcef51d263c62099ca87169d04c63be8399073a0cdc672411f877a290a08ac28915822abc12a8ad0821b294413e410784a22e7a07fc395078903ae3bb871f073d03a606a8c66818718dc4d640bf99f6265205ec3770b6902e62ab8d14816f) (ReplayFast.packedGroup 6 0x77404187750e361c7c3bb8773162613f412c935f120a43ec11b82cb18e230dc1648c6900c20bdc01f80e5033e042c62987af0352023a1b0c73906c1088e2a183c11d961cec189871b0ee61c745fa915511ea1e9c1118bff017238045fd8d9f17cd088e7658c8306ee020c1e08ecb0e764554477874f17ea2dd438d8773264e2e741ee8aa9044600ac1e2c5a319350f0639c820b0e361dcc993825907821b0c3738ca087831c6c3b987190e3a34143af86c70a46164a041c71b0ee6020c04286cc875b0a7c99391f287270ebc0bc87a283b31cd42f985570f0d061e37387450f3a437c717911f231e234446d81eb1c0a1c1417b81268057265c0ec818712d600aa1c4c4b510810e1e2ab85f30b6e15d20eccb61030e26fc0ec4367a44204b45cc8b011c7e2ffa1a7c18903922a8a194c1d311de1d3c0ce914b1bfd0c866a68a7e862f020c04281cc861f0cd41b343058a86131a0f3c24b03cd0b9e71786d7166105c62d1817085a71b544d342c983a225c40ea409197f2024402142c78aa6184a15bcfc3057d0ad615f824b0e9e1cc446087932296369a114c5c704510a5e0a681e684ff253c73b82d31a69091e181830e846329d453d925b14d5087e3c98cbd0daa2e2a0f3c2b70311078e5a782691591077e2cf864683970e9c2c0401384aa004a0d1c6d7052d0676369830483371b5470841718b4a010a0a3c75726e20e04599413b8e76421496490b90b0901d603a8f54824f01d4875411380ea246a085c0750f7503e63808c7c81e7152421e8bc712a63f22071cd7d0dea1464565859481b3108c12986d906421c4c38a864d23aa15e2044c6d50e6e14d40d1406d9f1a0d3a032ce431615017e2ed85f7110101762b3845d0c02164a01dcaab180206bc5e04031849e0b22009c6db01b1001e5f58a9f025a3672001c6931a3500064bb8e0d0002032407180fd01f603e47f08fad007601b4018815b00263c647538fe30c1e38346418003034a04ec43683290b623f6c27f84c3000e1fcc655400790e61ebc25280071b05000e0ed881515c2000c7c94031800201b401d80f91e3203ec07e89771c1a39cc018824718a21ec488a805d1bd23a9a02ece0d1ce631443d987f71fc23f8c7ab81df0b1e3f9a01dcfd1000203f47f0850101f23c6407d80e312ee01b47f1860f08e600ec0ad82b51d4d00ee78c860f1c1a39cc018824718a21ecc3fb806480633eb4706801385620af4044917d1ea100060398dc500963f2c73980131fce00047e88fe307ea15cc23781e712723a9c0af8f188003004c7f38073009600ec00f8dc5237a25dc01881a5000100c67e58e731fc615cc7068c830062057c7538cc90fa221cc3e38d5d1dea07b40ce83290b623f6c26283f70a121292018cfcb1ce63f8c2b98e0d1e32091c0ef860b1a96205402e84bf1ad6051c1588fdb20ce145469887eb105100060098073009646f401d8023003a25dc089846900623f8c7a88e0d1902194400081271f5a3f9c02f8f1902e2077c3058153102a282c7c3405f8436057c18183c8802701cc0258e731b8a3f2c8de8f510046007c00e802112ee017c0e5801301e63f442c7931f20f61d3475381711fc6194401881090436087c0008f1f05ce2d746dd82310f8a094c40040f3a37a25dc6e28073003a007c011804b00be004c7398fcb1ea23f8c2b9846f04fe078c5ad8253030d017e7398fcb1c1a069412381ab03e63bd47f1819b033a37742d887eb1fb6131402f8fd108de3a7a02fc1f320f6057c290931f01c21f54018922b077637d45c2401380ea01cc0258e731b8a3f2c8de8f510076008c00e802100263f442c7931f0e9a3a9c7f1803100be04242b98f1f1536000454687c5046210543c8401380e6012c7398dc51f9600ec00f801d004225dc70683f501e63f840098f1901ca042c77a81f9033a37742d88fdb0a0e131474a84a4821725dc7068073004200746e28fcb009639cc0798fe100263c640e591bd02163f8c2b9846f1a62350c0a38a928027004c7f18565080d072e29085171fa203cc7f0411380e6012c7398dc51f9625dc0d282c71dea072c085815f1fc6044c75342c7834a037c039804b1ce637147e5801d12ee38341638fd101e63f8415385131fce3f6c26283170f621f7410e8f18862f21a463d8fe281e737147e58073009639cc4bb8e0d08da03cc7f142c789fa3f2c706851b0a2a3f6c7f08d6b07ee383c18b42c584b64dd2160cdf915910a9e28b82a6834705fc91e911f11b60a1c38340eb854a18dc05f83b725d101f6092805680f718dc17c4079862a2aea03bcb6514fa023458b400983460024494407581d601d403b85431dee255a03bc73f01d501d616288ef058e03ac2a188ed206a21ec421807500fa01dc4e6874300f22794152839300f60ebc56682c1014a291c7718a1080f71e1480a838680f301e403d8388872724d447788a50e9e1fa4075807900fa01dc4d48ea9244a28a41258b2b057e291c16b85bb14750e1e3728e49088d0b1e075854312f21b5c3d480ea858b23bc71788ef108626a44718e9b13c90b0e37084b90d8641a4170426f840e0d1a0e0c1c1165103ae4cb89b501d6260403b807b058a09bc1d189ef11c6211c40f839284df03ac4c082c304de24ec1d6878f00f201f403b877f0caa178c5208a331b521f9c75442c380ee01ec39d89b51466))))) (q (q (q (ReplayFast.packedGroup 6 0xfc3bb87390ee61a14095816118ce044c1af812305b9058606a80e8825703a400780250912035401f8c750e02324a089cc6f19361c6c38c8739191e19fc0ee40e9801e020c01287190e3a092400780f90106009401f87750e321ddc3b587390ee61c740b18169187230f427982871612190c62c8c40801f009401f87770ee603a469d800e81d34d04012400f804a25dc012808302d2058c08980f90eea1ddc0ea812b001e03a407c873906bd003e01f8c39187a0af4007412b8056009438c87390e761c745a08b351d1e1084620804f23ea1662089c08302d6009207cc083004a05ac07c40fd804a01c401f87770ed6283417940f981f203f42f786e501aa370a07cc083004a1dd43bb876b0e721dcc07c802b02d21a8c35b84f281f3020c07e8025007e1ddc3b5816300e203e404582f281f3020c07c80250eea1c643bb876b0ee61c7451384f281fb020c01287190e3a058c2cb40f982d20092041c08301f20376047802519061ce406e820a811f00942488c7718fe122c2498c7d0eea1c643bb876b0e761dcc38e808f18ae183c0218573238e0d9207cc083004a03e464180fd18fa04ac63c811318fd04ae63e802b025611b463b412b804a1dd439d8773009e10f4221840312ee13da07ec0fd065503e601580f918f211dc63f40f9805603e463b847d18fd03e6012873b1f39020e012873b010631f407c802b025611ec23a8c771f3a31e2095c95101f3009407c8c830916009438c871d201a166207cc03f18e603e4041c0250e361c6439c8121092612246418083004a04842498c8301160c3410c89d282431ce435b873905b5044e0128121091631dc23c802a80b70bd45c84025807e304c02d8773007e1ddc089825d0a5208bc170873902c20b24328812b004a308460887010dfe49a46128c2710161adc333886f08d6075a0b0c05b059219440958025007e1ddc39c8773038e09741708c21182230541118c250d6e05840cf84611835067e2098449092d05862358bc50e7630648938eb70896306c6118c1f097e0fec9c881a910d23024444816111c2303202dc1ff059e009411c826100b6097415882c90e72067c6108c0518321c0437f852d184a309c1408667183507fe01f8c1302271ce409581c705921944012803f0eee1dcc6078c2118221c0437f926b184a309c40586b70226199c437846b05ca075e60d939103ae41220e3c19f041e303a089c2c9038e04ac01f8c130d0a194437f8c0f01de1ce41af8eb91226140c0f581131821071e0128c2082571ce409586af04163092095c19f025600946128669184e1bfc610419f807e304a095c03f182600943808c20804b067c01282590d0a126c23082c881db1a1c174402581da09640cf8481050a071c3ba87770e76009460f84031d6e135c0958d2506060d6458381d4838f1a1438d8719061a0b2a012c2fb04b200fc60980ed181e0a1c0cf848104fa022c34287750ed6071c07b8f2323ee153c07081a50562181c10a8c0d0c4e00940ff8c16838f0bec0cf8481183603b4607803f182611ac12c8739180a0c0c0d291390f6221a40e393908607303c01f8c13180a0af43b9877705ca1cec25087391d7a0afc7478c0685f7067c2408c1b07f6141c0768c0f007e304c25f84e7188e3012165c7390cf2082a164cecb04b10a1612c86850e361c6439c808284fb1c6438e85170b25096639c8c250d5e295c38e8e4b1a06057460a41bd81aa13ca076c0ed0379088e01f8285182506f60de8739041606f40cf84610d0a126a0eec6571615071e328820a837b067c0de8487184906f60cf846b182a1ce460d8c19184a0fd43578c230ca206a4604815d1aa906a67e1825d007e1ddc39d877301aa1144603886b19c2375c848825b241e06f4605419f9892309439c824082571cec20184d7088903b602d803f0eee1cec3b9825d178a098422284e704b501d66258c5d192631bc6438c8f188a0d2c07682f70a0201d2047c1651ce1020e33f820a807f020c0aa808f010600fc38c871f06e20f3c72f408f810600fc047866d0e3a33ba085c3e107aa3e42047c08306ee00fc04187390e3a320c6c38240810700fc38d8739038e023c1a691930106289492783031cb1020e047825d007e1ce439d810b01060d7c19685430cd604ac669814d0b42308a041c08318c5042e01f87390d0a09040858a91252104ae39c802b0d6e09041e240dd8e3a340c0b1900c811f023c01f871d0256037435e92268257023c0e3803f0e3a2f2c589408f811e0c7c0e387390d6e09040958b130432154464b8bc7184a1dd43b98d8c825700fc38c8773139d023e18f81c7007e1c6439c87730256023c35b819f139e2c4a0cfc7390d6e00ac39d821902e2326a047c03f0e3a2f2c18f808f057e071c58981ef007d04ae39c871d0d0a09045e58d5a811f150c01f871b0e3e1ce4125812b21c63964372810b1d72023c1d78b4d04fa0ecc5ab410b8e361ce434281290481023e2a1871f1d724bec1d7827d06ba2dfa041c7390e3a31a435b8d0302ba3eca030c4bf0fb900fe39c86af0e72082c64183e118c20f3c64481dd0e72088c585871b0ee60d84158831d0106037483482590ebe328487d8237059631c461b8c6900c2196401f80e51922102437482fb01ba241c25f84bd0c061e0464f408384460d8418e82b119060f8463083cf1912) (ReplayFast.packedGroup 6 0x420202fc00f0819015e0079084809b003c3bf403d801e1cb2008c5df000d002e00580110ac238c402685df007a3dec71e843304f10046005802b0022017c0b84011801600f402680110056015c05a87430a86332c3ae88ef1c2e1d3c19080e5214e0372072c00f0f1e18d205ac04d1bee002a02bc543007a00445c8805b2341005e5c8805b243d002e0158011001600f400b873f02e203748b38006802f00f42a1800b002e0134008802b0bca22042f780570b462e4459887430d46356202bc00f0a8602d402d8d8b0da2385c4ce8dfe8017003c2a1804d00ae08ac3c793870bd2005c01e80110eae1ab44c48f7b09ca4164092899d0016151407286191b2a1a42072c00716362a145bf8005830605ec00240b58a86332c0f28b1a80af01342f48543000e005c008802b0abe45a45cc8b3b248100f68608017009a00443ab802b04821adc01e825d00ae045468f4057801e150c8aa88ef108617b410e83ab06ba186433581250b46073c0bc914700ae1e3c3dc40578cd6455447788a5112217b4182814d1bfe02d44b68006809b0cb400bc0110a8600ac00b804d057e092c07285a51732015c1ae40e5857e092c2a187311dde23bc10f88c081bb150c5cc8aa32216010a026c02b01ca005c02680dd0e7e45a4003856114c2429a072c02b0022005c02680dd0bd2150c5808b990d522c6206ec54301ba2c04354834e81bb05c439f88a3000e37dc85340739146001a026d0c1002e013421e8757005609042a486b7007a330a026c02b002e1d5c10e8af514be05c402682410d6e35fa00bc00f25ce005a025c00f25cd005e007878f0752150c01586e11656387c32a85e5000e1cfc00b8a9b1e262a5200bc00f0f1e0ea470f801704962cac00885430eae00ac0258b9104820d72025c5a30d010046007854300562b1c3549155134a00445b485a30096069403081890a6e228c2688cb3000e2d8c58a85e10d81018600783ab0f1e179c70f87b9065900462a18ac70eae1adc01586a900c2062450785ef1226405c3728b750c72004433d40618a862b1c01586a922aa26944d585a51146012c00381a5016e13445b1404b8056150c5a68743009604940308b69129a06244518fb9000d01860078ac70d524554477889111e21cc44d08b15075201840c4878f0dc2387c4dd85e5000e27cc5b140619146429c00385ef0ace3c840cd8b628097150c563802b0d52455447b88bf11de22440258b691d1a001c2bd8577082610742aa805f16c60bc40c4404b801e150c56387570d6e00ac3548e85009606243c788530bc6149c65981491629012e01586070a6e228c80e80070a920cec1c4403d8eae0134025897719be00040b1816b007901360b482410d6e0002025c54300561694026812502d2012c0b2815b00e6237c07d8e4719ba2c045cc81890d521862026c97700c20afc19682b71cee013488d8bc50dc20ea41ed40618056015c06e800f0b46150c0b88af716d22e443c785e5064a05240ba8b30807b38a475a8e851e5a00f40d680e503b632d410282b10fe60cb43d7806081bb25dc7098f8b1ef60afc0278e231945015e351802a800f265c06e854300ae2ee40038e9b172a2cdc57e80dd0e7e3bdc477874f24b62db2003c05717723a6c5ca8b6d01ba1cfc57e8ef711de1d3c00388cd1011015e5b68afd01ba015c59b824f0d4a4bea02bcafd01ba1a9406e800722aa20bc97d88ef024a092c421805709ea48f2061d15511de210c6f080c3185903f61d3832f07860e644c782ab03160382032c6e50dce019207cc699037103a6299802a81ab15940198021072a2d24150838f19720dac159400781aa3a6c07c899701d203540e988ef04ea0e0c71786d717722cdc0878327000d03e64cb80e901aa074c4778e2f16d903a65fe8b6f01f22eec0748aa101aa0c9c3698a07021e2fb207cce9b01a903a657f8b390dae30a43ce90b116de035498a8e9b1775035606a899701bb2ff40a58b6e81871b9406140d58a862e545258b6d064a001c1ae86190177092c0928e13057d02462118ba90af1023e3c782288107197c32e8781147d01d631f8033055a0cd418782f9242500fe721863711a9009648985ef1d720ebc39f875b11ea2324477874f0b6229240c48043004a2e6496683dd1546029456640258e9e1d5c0aa8025012236ec78b859b1c82112423082670cbe2ffa012c04303122a8c1a7812d00560bb48f384611319004631b83691d89003e0478083004a1c6438e8a27004a00440b4800f01061c6c39c80752516082a008c083001e009439c803f092612249198010807f003c01f8c8518e61bfc63e408f810600943ba876b0176124c0b1815f0c5a023a05dc00f0106009438d87190e72058c0af8c8301ba082c3cc8a8e81071ce46248241024200940b4807580ea1dd43bb876b0ee606f203ac73900ea020c1208c9a8107312403ac00f193a00fc63a802500ea124c37f8c9280eb003c64e803f18ea1bf464d40118416320a007c02501061c740b187190b2e009404187730eee004412e804d04c200fc12d816301e239dc0b580bb001e1c6438f89f506ea03f2008c0e901aa044c07c80e9123a04940078083004a00fc3bb87390ee6319c64d8493091612446498c8f19160d7c17282dd01e205ac0b1830918ba312c0ed8109002232644fa80750cd22592089c0f90106)) (q (ReplayFast.packedGroup 6 0x292409686190d0a356c347408982e200ac68184610c45017675a8f2d1c5223cc742403b94d229f2018c41d0055006622e859a800b006400285e7044a00c45e08259173e0ecc5bb83ab145e244468c8019000a179c2f78880800b2aac5bb800517ee04b401d803101a90016555801900622f045bb805d16820224002800681132aac02e8b410032214c2938b770e6e00c44418b7b0826135c46b8be880bb00640188bc116ee0c9c52d83a913d60ddc5cf894d076604947bc833f02f620b4339800680770064368803b03ee172a01dc01916ee2aac0188bc117ee00ec003817b04320ecc05e8b9e8077006436881c70752172a00cc019173e00c404c803b000e159c5558bc107661d1c02e8b77011217747dc8125049902260158b7700622f045fb8dbb025a0fbc12685df1b71006602e815506ee02cc04980190112116c079408981121d540188a5b04e23ee2059c09300ba00ac600803117822ddc52d80890ace2aac04f8bf71b764d5c1f78835082636e445f82f0813f17740f2409386ee1d546008b7700622f0400380931556348c14d817b17ee157c087813b1c4a3b4a049c37702aa01740158c0116ee00c45e083ab218208745fb8dbb2532225c5f4812502da393a02ecc0114b6024c0aa837700ba118439e8d031a6601bc2b38d5f013e2aaa02ecb0b01260ddc0aa8c0100622f045bb801900ba046c04f8aab043a3a2c09289f12299027e0038b7700622f0452d829b17ee157c67a8ae506a224ca02ec15506ee00643aa803117822ddc1938a5b011201740908aab06621f5c5fb8da5140e089c368833908aa0db2049c03117822ddc5cf874707660264555803b000e024c5858b0904d2087c154409380622f045cf83b316ee0c9c049409980622f045cf83b30e8e30045bb83270e6e0224860800707422fdc0ec93550da2155c31789111086229416c8a390e2d024e2b392270f4a340a018cb771d362e7c0758099074600c4049878f0bce067c12d4093800e00c48608bf70aae087474d8b9f0e8e0e8c600811b0126063c08a82a50dc220240328b030f0609bc488849f2305024e01885ed013d00c674d8b9f000e2aac059803102362fdc2ab8c0116ee0c9471d8747022a0a9437080650f06244445288e70e2e18bc049411581d62dda059cb771d362e7c1d1878f0166076c075c249168102ce5bb8e9b173e178c2f28bf7025a36d494740b1870a0a9437086cb013a12ba04cc2d701122aac5bb80eb17ee04b40588099016638e2075c08915562fa404c8c011f72220c2098e3b14b60c4429a868b11ae127c1a38b4081634a3c74d8b9e81330e8c52d826501622ddc04c89eb06ee4a3c5cf40c7806e032c0d940b194b609943c78089155608ac1dc80b11682042406385fb07760c7452140c797ee254c0a08b7681632e7c8828229134102661118089811202c45cf80991bde296c6868d13022902c6058809912aa031c5e040b187561e3c0c1809981120eac2f08a5b045e2f040c98dd5061e087409a88e500710226044804b0bc2026410e8a5f024a06ec0c68def16ee2f04371814b014a0eac52d80eb075e02c468683ad120a07fc29d810323f902660c9821d037502265bb8a5b17d236d4044805f17810226584821d009630041d585e114b602248d186e50dce049458586ef107608442888191013109962e582d71b6903ae0528f7919fe05e41468d63094502ce5bb8e3b013e2aac74d86e1054a2e7c3a383251b6a01949478a07231e04945fb8fb90235027e5848b770746296c74d8b9f04ca2024370805f054a09b40f892e5013e01148af80eb159a0f3c0594265968238e400d425b96ee38ec02582591b6a2d045cf835b161109660258b4116ee3a6c5e081a3161109367bc914d02f220b43d585d284930a54584422f9c722ddc712817e845342c4584925b16ed06562f9925311fe1c3494d41778e6e23fa06ad1a31781017e0c985e1054a2d2c0bb86f714a100c602f802b1c762ddc8608aab00a22d0461a8e3910b2207c5f480311611017e86080d52182296c02f8565074601d202fc46b00be2e7c3a3811b045e2c2c3a890c11556157c6008a5b032a18dc6b883350aca38ec5f485310452119435a91e102a6426c30280bf096e2d0440192fc832b430408d8c0114b62c2c0ca83350aca0354117cc0117d214c471c8e028453296c2b28be921822aac5d5874d10062d020cac46b21822aac2af8a5b007a0c4431e819506923e2c8e48be908263d4c2988b411c76235a02fc55f065e335467781552492017c31b819481ab046c003810f01aa2e7c488803b0e8e431c3c183af0dca0e1206ac00714b643040878b9f007608a406a83350ac908a671d8db51181088e555821f824a04b47dc8bf6843304b47bc41098dc6179408442158816125c015407d8dfe461a007d14b229a092c03e4009801e0022107c00f2591081600782648293003c0a441ff801e1b020f2c00f0c750776007892c83b7003c70f41d7801e09320e3c00f0ca906f600789488353003c20241a5801e0a3a0cfc00f0f71066e0078b268317003c5714183801e1f4a0bac00f0ec505ae00789a282d3003c1e54165801e26720b0c00f1749057e00786328297003c618412b801e4c1a091c00f254104860078930822b003c5584113801e2862084c00f125503ee00790d481cb003c4dc40b5801e) (q (ReplayFast.packedGroup 6 0xf41d180250c6e01843ab873100ea09dc06181291cb21a140d8403d8bca0592012c03d132a1bcc1528637068e16341d28c4d0dc20274005875108c200940538cfd066a08140249047057e0dec130404988c2335c6818e3702a60ae470c4025821200f41528c4d004a052c05284a307ae2b32012c03d05ae001c31b8543013a002c02889950dca0e9403a806702521a1448985f3004900f63ab809d0a86002c05886e500c21a9401e810922aa23b481a8049259a244c67685ef17b6001a058c6370ff9012603086a522aa23b481a873f013a002c2308751007a037431b8785207a1b942888276807b012415f809d001618dc3ab87510ace118402b803d00ce0c2c72c86850dca4bbc31b87510ace00f4230878b0b39012615f8543013a002c1d48c4d0dc218dc3ab800703e2019c3a884610252396434286e50de21bcc81e8913075e17bc2f992cd0f1e0404024859b0d9a398c9a940678c6e4dcc13b86f300cd027604e80b1017204242a1809d065e02e405d86df0646074c477874f03160e0c0ce8329067e19ac0968a62817702e42f28637062e027419983310e5603fa05cc09d06660cc419781d311da40d447788a50e9e23c431b873101760c5c36f80d7052e0abc3fd84b5000e1e744a380b9033a0b9c2f4843b0b0d035e05d81ef013a03bc087802b06660cbc39582750a861d5c6dd80d71cb60d3c29b8e0b000d035e19983311bde098451b810301ad03be3958d8681770274058c32f03a60ad447740a7807a16341a3840f074a0d1c152815e813b029c05883a903de1b7c31b83170242001c67b812b0ea600f42aa81d311de1d3c05d809d019206dc07785ed014a4c140928d1505d9027605380b101ba02ec1d481ef0dbe18dc18b8121000e33dc0958753007a15540e980e1013a0a9415190db02ea03bc2f6825106b24342077c8ed206a23bc452874f0a86251c0218189154604b4176409d81ba18dc18b81ef013a038206ec637062e032c06d829f1b2d02ee05381090163029c0f78637062e33dc0908753007a155405880bd03a623bc3a785430eae0a5c0c4814d01ba0e9c07e83430bda032c04d8125082d02c636f8637000e34540e940a7865a02f431b8121000e048c3a9803d0aaa074c476903511de22943a786e117560afc4a381e6813f04bc0154083986a002a007d15511de210c3a792fb001e2072031c5a11dde23dc45f88ef114a224456240618a86018c5688061057e092c3988ac7244a35a441840639d36018a030c0611dde23c44c5806101063bba030c0610a8616942d0809f0055020e47690350a86256403180611caa0b5c0588b83000d018e0308543014e2b740418af70b4248848d0903714d6049405d80631ca902ee2a180830bf20182041c0bb03a6020a05dc543014e2b74477874f229602ec8a640eb8bde02ce15d800680c301840598543158e2c0453580eb1d362b72075c1d311de1d3c2a19357229a34f457b406180c203aa059c0b30a862c0408480a7057e092c2a1873115a22bc497c922481d7150c58040b38a862c040058cd30659029e2a18ac6813f30d457b40998dc613dc5a284f08127335c003408985461f92020c3ab0bda067a013c5d1000d002611580171d36027c0208093002e05543aa821d0406089c10b80b3004e0f541e680092452053c4228a4504ae4d8468192ad0bde14146e3802b1a9e278c49380990ef22812004c3d5042e0104049801702aa09d41b1808903d23a8c7d586630cda19a4090859b1f9e00247f2905d1de20bbc2878fdf01de4d6a044c27306c605543aa8171011200ac0698e8908ce145c1bc806f092e05cc21b81a8804f02cc0aa8275251a43649819349004e029c290808881670efc6c940a7804e0a4c7f1409f86ee005a020c041002e055410e8377044e027c010833121a6042c87d91c5014e097a04fc01706ee01040aa809f0d3a0ddc1d482bf0dc6028c17f8e9705c9027e00b8377013e0ccc990409f842e005c74d809f02aa1d5410e80390ad2098415f8d9b2559027e02083a904fd0106049801703a623bc3f4821d04061d5c04f85ef1ffa001c05980c30be606240208aa3025a06d2059c5f30702074c47788910e9e09d43ab8189008203cc539409f8126005c0e988f7117e23bc448874f118a09d410e82030eae03ac1c080b3013e062402080f3942643f204fc3810c26027c0a38b11245a26f2075c1d311ee22fc477874f0eae030c06e809f16d22bdc98a8e9b176903760c48041154605348cc40c3928229d2059ca7114e6027e2d08612813309d40b882c7031207241a7838114e5024e00b81550eaa043c66a855f03e64ab4718809f05be35dc15f40178456005c041c00b00a230d41964017801608742a18203044e085c049801716d22d342d087430eba297447a88ed0bde17cc4648839000e159c9138b750ace17bc3a18ac70d2a09a40e1808316ae11241d18f2123a20afc90c832d068e0b0c7484017843a089c10b80930a86005c10e8543044e085c04980990016080c05980d501861a146ad40c38a8619241ae86d10cd6030c05f8bb481ab2bdc39f8bf50e821a540e188ed06ba2ed441c866b038a23a2059c73f0b422974910875d0bde17cc53588ef11da001c3a788390ace08c49138aa911d2070c1d781bf1511026649b92211455024e2a1800b173206240218aa301ba) (ReplayFast.packedGroup 6 0x1b948c789430e161c343a38179036a06c406d810f0256071410981bb01fe054c52a8e5083b31b8471d81c3121e265424f80dd22f6225406b810f01b5074e52a8ad8838b33ec3788b1321b608843b78eab0389072629a8ad911b2285c46d41c58de633ec1e382210ede34220bec6e50dce38cc0b641278096062429a800502fa00ac2b384610386489c67785ef01b61d1c52a88d8822b01440a9406b838638ec460891111b6001403588d100fb0ac408a816d01da1d1431886e715d22f5432d90151a721c1403e82f703d6049a0cdc18900a6066c0e1c6d30009014e2f780528337062461a802b0a6e0014627816d0d3238ec2f486df223e019413587510abe02d408d8b4680f703740ef802b11fe42d481a811b00f6001c2f98963112a34e403180db02da37bc1bb873c80f70ac403d816d1bee34e203dc4b50bbe18dc03d82af004200cc122819a837f0c5403041b78a6a03fa0dac3a50dc20a940328e2f0e4e244485a81b3093e16f40bc8f53073a0cbc1d7928501b506ce1a3895f0c6e0ebc80a816c8363018c2f981b115ae03720d8c5f3054a1b8474d806501b61d1c3c189111c5e00120d7c16d041206fa0bec6990daa090c46d887b083e05f4125873308d61b540158533035e0c4c97941af8752348406041a98d3200aa0cfc41f0055067624a84710055064647d802a820703fc12a8100807703cc08181af01650026004803a831b0024579400580120012032c00900c9060e00481e2830300241e84077801201da099c009026505d600482c0820f00240834015801200520a1c009028505ce0048e8e82e30024543416f80120d5a0b6c009161505ae004835e82cb0024350415f801232b20aac0092499054e0048972829f002472b414d801238aa0a5c009178d051e0048952828300246da413b8012172a09ac0091c7104be00485a8824700240c041218012287208dc009136d045600489b08217002449e410580122f7a081c009171904060048b2c81ff00245b240fd801229b2079c009152d03be0048aa681d7002453b40dd80122d6206dc009169d035e0048b6a81ab00245c940cb80122c12061c00912b902ee0048b3c817300244c140b780122e6a059c0091761029e0048b20813b00245db408f80122c72041c009151501ce0048ade80db002458b406780122afa031c00914f901860048ac880bb0024569405b80122bea022c0091539009685a903524c6431a00bc3771d15003e23184ab25f9002e2f2819e8013005c03086a522aa23b481a88f50f4e011400580090a86012c012805d001e2efc02d816680bb005c2a1818916ea016e373901719da03aa012c009008a012c03086a50016005c2a1805b00ba003c012405d831235cc5ba405b808a002c0048543175e003c5b1404580120184022805b0d4a1b5c19686df0106062c182405b808a002c00b80610a863b0459f4045865a1b7c0058543008a074c47b88bf11de2294448874f04ea002400b80610eae1cc40c58297118206746ff866505ce4c5459f86e712260e1c2f78ffd000d01160e988ef0e9e09d40058009065a1b7c61a8ebf031600ac05b82970b4a01ca005c017008a002c8b8919320d2097400483a7057e05ac53283d707ce13e40e5400b802e002474d80490eae1abc022800b00c2097419686df02d617b475f8a1f19d60f4c1f2806f031e072c01e81fb0d8a16e437a4049a6e609ec5a18cf8808b0a943708009002e01843ab820b1d7e017c8aa88f5101a202402484a3008a09b2024c24b06260a2a005ce9b0015002603385430012002c028805b0092005c3ab820b0c3233345428b910daa0d9c0848b8a80b7150c03380090016014402d804900c2017408482bf0496106a02ec54300ce0024005805100b61d5c00b86e1075201b4024806101aa0d9c5548aa30d2a09a42d086af1f05002602e8067021e00241bb8da480bb019c08780170eae1acc02e8db113961be46d0809e80bb019c08780630012055425f8757002e1acc13a83450a8604246dd816f12ee0172031c757002e1acc033810f07521b8415f8bc500c601d64bb911b0589018e21e809e8093150c00b8b750092074c476903511e2019c3988d390bde3e6c5b181090312014e2f980b28093018c15f824b00ce1b8400b80610a862dd45a68fc30092070c1898b5709a60a9490c80531afa359a031c067002e01842a1806316ea2d3416b81c316ad018e03380070a8629ec0058c3516d20424031818880cf005c030854300ce2c549418b7480cf0cb403086a522aa23bc3a7854300ea093c531806700162c6c61a83dd0cd5019e2a1801700c2093c59f90170bde1b9c74d8b1f26ae3354033407580c21a9400b854325f60d7403a928316363a6c58f4075973a3a6c5df402582ce00945df40498d2a09a48bb8740804b35cc5d74017802e00941964017802e027400581ef0dbe18dc18b80250ea211844d986f3009215042f2808e8093005c36f80250ea2150c04e800b08c226cc3728c3500c2012403385a10e1e4b3475c40678a863f745984049802e1b7c0128751013a002c23089b30dca3bbc47690350a86370c81c85ef259a0aec6768006807b1b7c6a38d610395005e00b8637062e032c06d82ab1b2d005e01e816b013a002c1d18637062e12b400b8def179e072c24c853b07ae026c082403d8a8602740058c350dbe)))) (q (q (ReplayFast.packedGroup 6 0x182026c13500c601dc78d4045828a463a018c0a7011a02ca000c9971a7a000406b805b001326fc00240019a7a03dc000899701fa1e3c1158045077204cc0048173009a018c92d90b1196203cc36e8030809b00044cb80f70456011439a812d0236044c02681fd015a039c66e85fd00e2031a026c0f700021cd40048997008a04b4089811b045601341d1812512d201c4037808919ba17f406381f9214605ac04a40c781c20e8c3c783bb0219022600089971a7a03dc0378071025a046c00481730f1e08ac6588089008a01341dc83a301fa14fc3e78489023e0384063824716a219f40b6869302b1044e4cb81dc821b4a2409840e78002265c096811b001203dc022804d045602b466e81fd024a05446728ca6815b07f41d1878f0a7e151c4e98a5107da0bf4086839d066e1e7a026c78f045632c407b81250099011607b80010f1e08ac6588009024a0114026d1411e760a444b486250b1e0852022c0f700021cd400489971a7a05cc022812d0f1e08ac658804d06ee04cc08980dd0112049405680e712d1044e4cb80dd038605e46c040e7824a18742b985f11242121424781151b7a1894073817b0bde368c6d68b7d07620472056c0f71a7a00044cb80090f1e08ac65880fd008a013409289971a7a03dc11588b70c3a15cc2f8816306ee04cc09680dd0e6a1e3c1d981dd111e17bc1e789c916fa1dc408a8dd8809b08ac07b8125125e02b445b83e2808b34f407b8001132e03f43c7822b196200240b9806301e6020c12783068013265c02a8009132e03dc084812d01e61b54018c7350f39002609690b1132e34f407b822b0f1e00c400480048063452c9128083077204ca000cd3d01ee265c07e81d3220a0494089806300020ddc0998325009a179407980e90062020c36a874707661e7488f8e751f6220f417786ed06324d6c1a9403181ee265c69e8113008a01342f280f3006203a436a8779024a03f40e9800106ee04cc08c81af132a0a9431b86f30b1a1b9489f8703093e236c43d84cc823303dc69e8997024a03f40e9811300020ddc099814700c5013608c80f71a7a265c09280fd03a6044c00083770266018c882878f009a1b440a4835b02e505263c78148828f0a540b941199a7a03dc4cb80fd0226018c1d183a90106068c0b94001932e1adc00041139a7a03dc4cb80fd03a6049400286b700020ddc0f28112800300045e941139a7a03dc4cb80050da61adc07e81d30266044c12e810900aa051c1928ca8822734f407b899701fa074c11581251e16069c0d68ed91bce25dc4b481f50232339448681118326220207ec17501f903de4d78125016308942f383ab039e07e499f878f1b9a2b5407b80b1048e04441f6823703160b54275801f00463a940c981c5021a1ca43674111a67e2b5407b878f0bce08946e683ab039e07e402589df14a204442a08e45003e1e82088d33f15aa03dc3c785e7044a37342a684eb0315016602c81e30222120451691eb0ede1a143b2874b22ae30d45408e7d0a2e2c940f0815d17c101660be851700b21a1408881e30e96455c045876106e615244cc876f038e10cc8b7855f03c2044c43e417d8d0a044483d855f03c20574831411382fa044a02cc685022201640f0418d92ce01da088c0050e660444293841303521a6c61a81eb031a019c46b8d1101f907ae00280510351044612081eb03c630d421c8431090239f404586850abe28b43a8897f038e049c7bd8111185e00e407d812883d7078c28b8a2d048107a639982cc83cf00140f2c25300aa05aa0f1c9970415077e2898674804f03fc0098100802306d400882af0372009c019938083bb07742f2888083bb0154743807701fe149c0e1883f141e076e0a98004828b1b94373816d036a05120eccded02d900ae29b802a83af167c01541d38d4e00aa0e3c5b10c0907162d890da834316c40d040078ba6001a0ddc5d5000d06e62eb8006836b12d400341b18972001a0cbc197000d066625d8006832717dc003417d8332001a0a1c193000d04fe2b680068257178400341278bba001a08ac5db000d03e62b3800681231b6404840ed87460d5205fcc4d017d031e01080c6817b1d4435a40b181020a9a04ccc2f03ad0226158814280fb1b4c68e406b8c7a0c6a02fcb53159901560e18e3b10b201ac00286e100be01f431b808900561a640dc80ff0bbe05f416b84b5104a447c06e85271ca642a4518809901b60154106408980fa1b8471d806b000a022407f80b10dca243c24f83a9038e062408a868a8163022403580ff0dc2070c71d88c111b60ea40e381d3031101f60e18e3b1182244446d88cf00fa0012044c05f038638ec460891100d6046c0be82d70112209457680dd0d62394c79080db0bde077469c816c80bf070c71d806b00be05f425a82eb0a4e295488f405f8dc2070c71d8859000a03fc02f80f90055017e07f806b0236017c06e86e11c76070c47f9135000a02c437286e700ca05b41468637121e30b424f84bb01b602f40a9868b036102f609f820c816301ac0e18e3b1182236c002804b024e06240768ad880d706d40958189021203fc03580bd016106d6372812b03122cac0958189000e38ec00281c301ae155c46081b51222037414480bd01b506c602581888257001c71d80050386046c2f9879d118223fc4638911216a34e40b6863703b2) (q (ReplayFast.packedGroup 6 0x35e44848e27132e00142af807704aa03ac0108e8302b625fc0ec40318062005401c4031a182005433d8f59132e001400e87790efa00c47c59003027a067c081812106fa2ab463282a1007500c600a802f8882013c6bc4021835a06ac7958f0103da243200ac0210bc61ab400a812500a230d44cb855f218234dc0b5825d19ba022424680591bcd008600a801d0abe00bc09b813d08c20084342808b06160582010c55f003a00bc3a88015027a04dc5168051132e05ac0108005005e265c028855f179628b461a8135038e049c3f08413211500be4cb8051186a04d40b68005041618c44cb80050e6605ac84440159f16014461a8997082604d4017825d002a00c4002818502d900c67c58439003a157c2308d03061605440b0402f932e3e2c209800500a230d409a868502d6422a010c0df01ca0b4200ec03d0ede01a400e80330042157c01e810f0bd217ac057875500ae02d409a8005024e25bc0d0802f00610076087801d0eaa157c01b90e1041e1d3201bc03d0bd6049c3be8037008e0cbc66a80491a2e2432024c01d006a1d340ab802c808f17ac2e28cd4806f00f42f4810f0bd600dc1488d371f1500c62f5810f006100de01e85e9021e04d42f58005006e00c6031803101d500de087802f82d600ba018c255006100be01e85e9021e17ac01781268063259c0f48125006d00be017922300620ddc6ef402f826a05ec6d7817f00ed007601e85e9024e17ac3be810f010200bc00e807f17e2098c02380b913ce048409189850215011e1c6803d932e00f201fc6b71eb100f674d8f7b026e1f8467a8401027a043c09d8413194a001404589e702462acc08d403788263e2a014c06d06fe1ccc0e180290312066c03d80d6805301bc31b873300da070c0b5806114aa01e2013c083025a027200cc1e702fd003e0db8188801b26fc039400783a603a43844003874e08740018143025602541878cf311ca34aa001c05f00523a6c01e87510c6e087486083a7004e4dcc0018047179e001c3b68b51004200bc01b80fb088a003c94586cf0cea252c0ef80cd08be00640b1800c801f33ec0388e68800f4dcc3a88637007e1b3437986f119fa0392001c0291d364dcc31b8007000a1b6c39985ed0dbe07340078003093e05e4827402780be00a401e863704ba001c35580270bda1b7c6f78317001e2af40d283970ac5009e31b8e590dca05ac002804702521a1436d8013004e06242f981c8808f052c120806a807b017c74d804902da05ac12e8005000e082c3578f39053a060a01cc55f19a225d2014c05f03161db436f806f0c6e277c11285e7074e220421a80b1027205740e080bd03a22af475281cb055a00a2003c05f000e00040c586df000a04040338d11047e03640364007808e149c02f8039000e430411f8e9b011e02ec05c812f005617b401e8393001d011e02f80bb000e00e42f98e9b011e1d1c860823f008e04042f6800f02f23fc445588a5122e22ec3c18d390c221b940b68299046a37f2023c005097e017c05d80070be6430411f8423218a430402f829900b602ec00385f31d36023c3a38c4f046a05b431b928b0dca236434d80668073001c02f80bb0be6017c86080070dbe04040978005047e108c3bc86d10aae02ec05c83a7218a08d414c821d007205e47f888a71152224c43f857925a2135201cc18f074e0c3c0e888e5161e39149718038800f017c0238005218208fc36f8101084604ac09786d102863a6c04783a701f2001c0dc85ef093e1afc266839d1aca21e2035c6b70a9205ac12e8f5880b7017c09a400380b605b40c5800280b7062c31b80d7008e010c2f9805f047e1b5c1d3873711fe40d402d849f0d8e1b943c1878912861d1c1d78179138e035202dc05f047e1b5c39b80470ed220dc02185f320a21c54930805a8007010c02385f300be08fc3738d39122a1e9c001805a808f050c042400f80be0e9c1878ebf008e033410e81cf11ca247c0f7816d022e063c55e83df00d6003c3488413000a04ec6f6404780be029c1d380851d7e086c0e888e5011a2014023809b01e219d420484030429011e1d3830f008e02ac0768337014102361d3805f1d7e029c10d88e503a2021404681c701920ef40fe80ab03f6072c05e875e811b029c1d38ebf0436073c472830f011a045c053913f07220e9c4728ebf031e06f41ef87510ebd02361d38ebf014e086c0e881cf11ca023407a830f07360fa4394833702ba02643af408d9d7e029c0708a510401021609580a5010a031406780d101a602340c58b24814b04ac05380a5036202340dc85251c69029e1d382ab073e0e743948a78814b04ac04a83a7061e086c472818f0071025609f81990371017e025805f02860e9c1528bd1073a02140d883b480bf017c1d386e1054a3d4c75f839d0e520eda02fc0950196017c0bc809503ce015400290c10d361b4c0a680430506193c48888c3216a4a7c0d9409580aa05e402f8141014a0e143728094814b017c0a08179000a1ccc1d78194812b250c0bb405f854a1b8405285ed094605a402f408d828604ac0dd4089826a0632037c06f021205b40028001011205541b74089800a05b4044806080df00140a0820b00de02340b68001067a0152046c0c305621ccc0c3816c80df0004002816d0c620504105816b00de0dbc044c7c300d901be0028067128a) (ReplayFast.packedGroup 5 0x5e48a38017802e0172012c00900be070c01191a300e5008e0e181e712cd00260018009038601cc0b5817e8043059c29a80b2803703f48d1400d801a001200ad14b004e0d0a005c2a511660cd419b838512be147c1d2839d0dc23afc0058015032e006c051838a803702a40118674802b0a944598337070a257c28f83a5073a1b8405f890d20d206d4502400b854a22cc19b83a5073a257c0648097121a0664510400380063a6c00d801500161b5c4b382550009006e033800900150056005801102be04cc36b801b01f9004e082812d01e5002e009801101ae018c0e1806d220a1e7448088ff118e22fc81a800b03123a6c06d8747002a34e48c7816d0dca00740eb80210c21007631b81c300da00448828dfd0d0a00140b580610c9e01e40a940158386441442c87a70c1a17cc00e8145002a235c07f401d838606fc3834015828a076a005c01100160454088400b80021e3c0e191050f3a224c1d180d7267a002c0ed40138746004488280130f1e0004005804c802701b40098189002a070c0089105120222fc00e861700a6003a00ec5ef01f2004488280d703ae489c0b68e0900c1005600881c3220a0b4c07f80451d361d1c06d40138312070c008910511fe240445f83a301ae01b42ab85f320f2003c74d80db004a05ac0308a550e5201e2008c997002a090400a80110abe2f1400983411f15004e0088015178a39dc4cb80130d6e0ea4632823d047608e467b801d013e491437186c901c6064200ec0750eda08b2009c25d002300442938853132e0054008814b0a4e17a400986e30b160ea471e801d1ef5004e4cb80150022149c4298013005602ea009c997002a004429388530042004c00240218056062200ec0310ac9004601080150abe00bc2f490c11c7a334401684d709ca004429e8ebf040e1594366875f0ea202d2008ce3d0bd23dec00a91b30aca00441d48030802300542f491b30aca265c0b28e3d08263dec00e855f02760c4436682ad002100be01080150a92265c017803301fd00be3568413218200bc4cb80050e6600cc02a8077107d00ce3568413129a04940178997000a1ccc3a440318dc634d4151831105c6137c3664011800a1ccc00888c121162444083803126a9008601085e91ef604944cb8005003a00cc0b581e700aa0c0402e4033802a265c01f4031820e05bc1d98180805f265c0a040218042265c00a86b6804300840938f7b0bb235e2010c015004220cc0ce8403005d00868608031004600d47ac8997000a0074010810310a60df401d86e104dd00868608031006a3d644cb8005002a1b640cf9003080235e448480210752388c0604021a182))) (q (ReplayFast.packedGroup 3 0x154004c01500160024013802300e5002e74d800d00121cdc0e18769106e002c02180ef07ba02da005c0090e6e070c46088db00063a6c15286e1002e05c40328747231e437c02983af0026002c29a918109a5005e39b81c30ed220dc74d80170685003600680010386259c00bd28f03ce0172006c0151d36003200ac0090e6e070c3b4883706fe00540f3801a8013005c01281250012012c02f83ab0032027410e8a5f0166008400281e7029e108c03e88dd0626021c11980c103aa007c6514019802e070c00c4017804a0494004805f00961cdc0e180cb00e60874015812b112a005a015c1c311fe44d410e83ab039e) (q (ReplayFast.packedGroup 2 0x2488281c31182236c03680611c1205b43ce88c7062a03fc00780070e0e1b9400e4001a20a002c00481c30f3a224c46380d700021e3c0068041000a05ac04880fe801b0004004800b00da000c88280611c1205b40e187690fde230446d80dd00c6003407f80290009003618a800712f6024a001c0030017) (ReplayFast.packedGroup 1 0x132e00440058003001201b406b9105038600040c4800700f60012003c0010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36251 : (runProg 6 (evenMask 217) (s36251,get4 s36251 0) p36251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h46 h56 h63 h64 h76 h84 h90 h96 h107 h108 h114 h117 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36251 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,(R Z7808 u108 108),(R u1 Z3 1)⟩,⟨Z754,Z4495,Z754,Z754⟩,⟨(R u65 Z1689 65),(R Z5841 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2438 107),Z6990,(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3677,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z971,Z4954,Z971,Z971⟩,⟨Z1845,(R Z6561 u28 28),Z1845,Z1845⟩,⟨Z2664,Z7162,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z369 71),Z3874,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1163 71),(R (R Z5172 u84 84) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1984 7),(R Z6780 u4 4),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u56 Z2897 56),Z7390,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z620,Z4247,Z620,Z620⟩,⟨Z1461,Z5429,Z1461,Z1461⟩,⟨(R Z2183 u108 108),Z6884,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3231 63),Z7622,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3533,Z7848,(R u65 Z22 65)⟩,⟨(R u96 Z798 96),Z4560,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1726,(R Z6010 u4 4),Z1726,Z1726⟩,⟨Z2490,Z7024,Z2490,Z2490⟩⟩,⟨⟨Z291,Z3732,Z291,Z291⟩,⟨Z1054,Z5034,Z1054,Z1054⟩,⟨Z1873,Z6710,Z1873,Z1873⟩,⟨Z2682,(R Z7251 u28 28),Z2682,Z2682⟩⟩,⟨⟨(R u65 Z431 65),(R Z4052 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5233,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u71 Z2021 71),(R Z6805 u4 4),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2955 121),Z7468,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z650,(R Z4287 u90 90),Z650,Z650⟩,⟨(R Z1499 u125 125),Z5501,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2254,Z6900,Z2254,Z2254⟩,⟨Z3328,Z7677,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z851 65),Z4643,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1761 u114 114),Z6138,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2567,Z7059,Z2567,Z2567⟩⟩,⟨⟨(R u7 Z316 7),Z3763,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1097 u30 30),(R (R Z5073 u84 84) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1925,(R Z6737 u4 4),Z1925,Z1925⟩,⟨(R u117 Z2758 117),Z7299,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4127 u84 84) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1312 u28 28),(R Z5301 u114 114),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2067,(R Z6830 u4 4),Z2067,Z2067⟩,⟨(R u57 Z3020 57),Z7506,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z689,Z4328,Z689,Z689⟩,⟨(R u96 Z1585 96),(R Z5575 u114 114),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2322,Z6927,Z2322,Z2322⟩,⟨Z3388,(R Z7735 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3637,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4704,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u107 Z1799 107),Z6342,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2640,(R Z7097 u28 28),Z2640,Z2640⟩⟩,⟨⟨(R u71 Z333 71),Z3830,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1126,(R Z5127 u84 84),Z1126,Z1126⟩,⟨Z1959,(R Z6758 u4 4),Z1959,Z1959⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7333 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4183 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1376,(R Z5361 u90 90),Z1376,Z1376⟩,⟨(R u121 Z2115 121),(R (R Z6859 u4 4) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3118 u108 108),(R Z7574 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u7 Z716 7),Z4392,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 Z1649 96),(R Z5726 u114 114),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u126 Z2384 126),Z6950,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3446,(R Z7761 u28 28),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3505,(R Z7819 u108 108),(R u1 Z9 1)⟩,⟨(R (R Z781 u12 12) u32 32),Z4524,(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨(R u65 Z1698 65),(R Z5962 u4 4),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2459,(R Z6996 u28 28),Z2459,Z2459⟩⟩,⟨⟨Z263,Z3691,Z263,Z263⟩,⟨(R Z992 u28 28),(R Z4973 u114 114),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1851,Z6594,Z1851,Z1851⟩,⟨Z2668,Z7172,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z389 1),Z3878,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),(R (R Z5181 u84 84) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1992 7),(R Z6786 u4 4),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u56 Z2904 56) u64 64),Z7405,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z625,(R Z4260 u90 90),Z625,Z625⟩,⟨(R Z1473 u61 61),Z5452,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2188 u108 108),Z6888,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7641,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3548,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z802 76),(R Z4567 u114 114),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1736,Z6029,Z1736,Z1736⟩,⟨Z2504,(R Z7032 u108 108),Z2504,Z2504⟩⟩,⟨⟨Z295,Z3738,Z295,Z295⟩,⟨(R u117 Z1062 117),(R Z5042 u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1897 u53 53),(R Z6716 u4 4),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2686,Z7259,Z2686,Z2686⟩⟩,⟨⟨Z447,Z4068,Z447,Z447⟩,⟨(R u57 Z1244 57),Z5256,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2031,(R Z6810 u4 4),Z2031,Z2031⟩,⟨(R u121 Z2962 121),Z7478,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z654,(R (R Z4291 u90 90) u114 114),Z654,Z654⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5530,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R (R Z2265 u12 12) u43 43),Z6911,(R (R Z2265 u12 12) u43 43),(R (R Z2265 u12 12) u43 43)⟩,⟨Z3339,(R Z7692 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3595,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z859,(R Z4652 u114 114),Z859,Z859⟩,⟨Z1765,Z6178,Z1765,Z1765⟩,⟨Z2582,(R Z7064 u108 108),Z2582,Z2582⟩⟩,⟨⟨(R u71 Z320 71),Z3780,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1102 u30 30),(R (R Z5086 u84 84) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1937,(R Z6743 u4 4),Z1937,Z1937⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7303 u108 108),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z4148 u84 84),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1355,(R Z5317 u90 90),Z1355,Z1355⟩,⟨(R Z2077 u120 120),(R (R Z6835 u4 4) u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3033 57),Z7513,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z696,Z4344,Z696,Z696⟩,⟨(R u96 Z1633 96),Z5665,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2332,Z6934,Z2332,Z2332⟩,⟨Z3415,(R Z7743 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3645,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z926,(R Z4914 u84 84),Z926,Z926⟩,⟨Z1814,Z6394,Z1814,Z1814⟩,⟨Z2646,Z7116,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z338 7),Z3837,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1132 7),(R Z5133 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1965,(R Z6765 u4 4),Z1965,Z1965⟩,⟨(R u56 Z2831 56),(R Z7349 u108 108),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u76 Z586 76),Z4196,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1385,(R (R Z5376 u90 90) u114 114),Z1385,Z1385⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z6865 u4 4) u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z7589 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4402,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u96 Z1653 96),(R Z5741 u114 114),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u126 Z2391 126),Z6959,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3452,(R Z7768 u28 28),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3519,(R Z7828 u108 108),(R u1 Z14 1)⟩,⟨(R u76 Z785 76),(R Z4531 u114 114),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1706,(R Z5978 u4 4),Z1706,Z1706⟩,⟨(R (R Z2475 u46 46) u64 64),Z7003,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z269,Z3708,Z269,Z269⟩,⟨Z1028,(R Z4996 u114 114),Z1028,Z1028⟩,⟨Z1860,Z6646,Z1860,Z1860⟩,⟨(R u56 Z2672 56),Z7182,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u65 Z415 65),Z3882,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1177,(R Z5198 u90 90),Z1177,Z1177⟩,⟨(R u7 Z1997 7),(R Z6794 u4 4),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),Z7428,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z632,(R Z4271 u90 90),Z632,Z632⟩,⟨Z1484,(R Z5467 u114 114),Z1484,Z1484⟩,⟨(R u107 Z2234 107),Z6892,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3317,Z7654,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z814 1),Z4582,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1740,Z6046,Z1740,Z1740⟩,⟨(R u57 Z2509 57),Z7038,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z302 7),Z3752,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1076,(R Z5059 u84 84),Z1076,Z1076⟩,⟨Z1902,(R Z6720 u4 4),Z1902,Z1902⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z7282,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R Z462 u12 12),Z4092,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1276 121),(R Z5271 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2041,(R (R Z6814 u4 4) u108 108),Z2041,Z2041⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7488,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4305 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1564,Z5540,Z1564,Z1564⟩,⟨Z2295,Z6919,Z2295,Z2295⟩,⟨Z3375,Z7706,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3610,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z877,Z4668,Z877,Z877⟩,⟨(R Z1789 u43 43),Z6269,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2613,Z7073,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z325 71),Z3787,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1114,(R (R Z5096 u84 84) u114 114),Z1114,Z1114⟩,⟨(R Z1948 u46 46),(R Z6748 u4 4),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2772,Z7309,Z2772,Z2772⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z4162 u84 84),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R Z1363 u28 28),(R Z5328 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2081 u120 120),(R (R Z6843 u4 4) u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7529 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z702,Z4350,Z702,Z702⟩,⟨(R u96 Z1638 96),Z5685,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2342 u125 125),Z6939,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3424,(R Z7752 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3661,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z943,Z4927,Z943,Z943⟩,⟨Z1821,Z6442,Z1821,Z1821⟩,⟨Z2655,(R (R Z7133 u28 28) u108 108),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z361 71),Z3860,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),(R (R Z5142 u84 84) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1971,(R (R Z6769 u4 4) u28 28),Z1971,Z1971⟩,⟨(R u117 Z2863 117),(R (R Z7358 u28 28) u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4216,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1391,(R (R Z5397 u90 90) u114 114),Z1391,Z1391⟩,⟨Z2136,(R Z6871 u4 4),Z2136,Z2136⟩,⟨(R u126 Z3203 126),(R (R Z7593 u28 28) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z739 71),Z4416,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u96 Z1658 96),Z5769,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2403,(R Z6972 u28 28),Z2403,Z2403⟩,⟨Z3469,(R Z7783 u108 108),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3525,(R Z7838 u108 108),(R u1 Z18 1)⟩,⟨(R u76 Z791 76),Z4546,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1718,(R Z5998 u4 4),Z1718,Z1718⟩,⟨Z2482,Z7016,Z2482,Z2482⟩⟩,⟨⟨Z287,Z3725,Z287,Z287⟩,⟨(R Z1048 u53 53),Z5014,(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨Z1867,(R Z6690 u108 108),Z1867,Z1867⟩,⟨(R u56 Z2678 56),(R Z7217 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u65 Z424 65),Z3898,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u56 Z1201 56),Z5212,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u71 Z2013 71),(R Z6798 u4 4),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2949 121),(R Z7451 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z644,(R Z4276 u90 90),Z644,Z644⟩,⟨(R Z1495 u125 125),(R Z5488 u114 114),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R u107 Z2239 107) u108 108),Z6896,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3322,Z7673,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z843 65),Z4624,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1753,Z6114,Z1753,Z1753⟩,⟨(R u121 Z2547 121),Z7055,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3757,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1083,(R Z5066 u84 84),Z1083,Z1083⟩,⟨(R u117 Z1911 117),(R Z6729 u4 4),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2746 117),Z7294,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u76 Z477 76),Z4103,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1282 u90 90),Z5290,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2052,(R Z6820 u4 4),Z2052,Z2052⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7499,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z680,Z4316,Z680,Z680⟩,⟨(R u96 Z1580 96),(R Z5560 u114 114),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6923,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3382,Z7720,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3627,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z887,(R Z4687 u114 114),Z887,Z887⟩,⟨(R u107 Z1793 107),Z6318,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2632,(R Z7078 u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z329 71),Z3826,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1121,(R Z5107 u84 84),Z1121,Z1121⟩,⟨Z1953,(R Z6753 u4 4),Z1953,Z1953⟩,⟨(R u62 Z2789 62),Z7318,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4168 u84 84) u114 114),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1369,(R Z5338 u90 90),Z1369,Z1369⟩,⟨(R u57 Z2091 57),(R Z6850 u4 4),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3092 u64 64),Z7559,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4376,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 Z1642 96),(R Z5696 u114 114),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R Z2347 u125 125),Z6944,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3430,(R Z7756 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3671,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z966 u84 84),(R Z4945 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1829,(R Z6542 u28 28),Z1829,Z1829⟩,⟨Z2660,Z7152,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z365 71),Z3864,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1148 7),(R Z5152 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1975,(R (R Z6775 u4 4) u108 108),Z1975,Z1975⟩,⟨(R u56 Z2881 56),(R Z7366 u108 108),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z599,(R Z4231 u114 114),Z599,Z599⟩,⟨(R u96 Z1427 96),(R Z5410 u90 90),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2161 u46 46),(R Z6876 u4 4),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3207 126),Z7599,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4485,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1668 1),(R Z5817 u114 114),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2429,(R Z6982 u28 28),Z2429,Z2429⟩,⟨Z3475,(R Z7799 u108 108),Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,Z7810,(R u1 Z5 1)⟩,⟨Z758,Z4506,Z758,Z758⟩,⟨(R u65 Z1692 65),(R Z5855 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2440 107),(R Z6992 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3679,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z974,Z4959,Z974,Z974⟩,⟨Z1847,(R Z6562 u28 28),Z1847,Z1847⟩,⟨Z2665,Z7165,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z370 71),Z3875,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),(R Z5173 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1986 7),(R Z6781 u4 4),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7393 u108 108),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z621,Z4248,Z621,Z621⟩,⟨(R (R Z1469 u30 30) u61 61),Z5444,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2185 u108 108),Z6885,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7628 u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3534,(R Z7849 u108 108),(R u65 Z23 65)⟩,⟨Z799,Z4562,Z799,Z799⟩,⟨Z1729,(R (R Z6014 u4 4) u108 108),Z1729,Z1729⟩,⟨(R Z2501 u108 108),Z7025,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨Z292,Z3733,Z292,Z292⟩,⟨(R u117 Z1056 117),(R Z5036 u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1876,(R Z6713 u4 4),Z1876,Z1876⟩,⟨(R u56 Z2683 56),(R (R Z7253 u28 28) u108 108),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z436,Z4056,Z436,Z436⟩,⟨Z1235,Z5248,Z1235,Z1235⟩,⟨(R u71 Z2022 71),(R Z6806 u4 4),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2956 121),Z7474,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z651,(R Z4288 u90 90),Z651,Z651⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5522,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2256,Z6901,Z2256,Z2256⟩,⟨Z3331,(R Z7683 u108 108),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z853 65),Z4644,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1762 u114 114),Z6146,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2576,Z7060,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z317 7),Z3775,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1098 u30 30),(R (R Z5077 u84 84) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1928,(R Z6740 u4 4),Z1928,Z1928⟩,⟨(R u117 Z2761 117),Z7300,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z493,(R Z4132 u84 84),Z493,Z493⟩,⟨(R (R Z1314 u28 28) u30 30),Z5305,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2069,(R Z6831 u4 4),Z2069,Z2069⟩,⟨(R u57 Z3022 57),(R Z7508 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z692,Z4332,Z692,Z692⟩,⟨Z1590,Z5655,Z1590,Z1590⟩,⟨Z2323,(R Z6928 u108 108),Z2323,Z2323⟩,⟨Z3390,(R (R Z7737 u28 28) u108 108),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3641,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z4904 u84 84),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u107 Z1802 107),(R Z6362 u28 28),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2642,Z7101,Z2642,Z2642⟩⟩,⟨⟨Z334,Z3832,Z334,Z334⟩,⟨Z1127,(R Z5128 u84 84),Z1127,Z1127⟩,⟨Z1960,(R (R Z6760 u4 4) u108 108),Z1960,Z1960⟩,⟨(R u126 Z2818 126),Z7337,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4184 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1378,(R (R Z5367 u90 90) u114 114),Z1378,Z1378⟩,⟨(R u121 Z2117 121),(R Z6861 u4 4),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3120 u108 108),(R Z7578 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z719 7),Z4396,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u96 Z1650 96),(R Z5732 u114 114),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u126 Z2386 126),Z6953,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3447,(R (R Z7764 u28 28) u108 108),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3506,Z7821,(R u1 Z10 1)⟩,⟨(R Z782 u32 32),Z4525,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u65 Z1700 65),(R Z5966 u4 4),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2461,(R (R Z6997 u28 28) u108 108),Z2461,Z2461⟩⟩,⟨⟨Z266,Z3692,Z266,Z266⟩,⟨(R (R Z996 u4 4) u28 28),Z4977,(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z1854,(R Z6614 u108 108),Z1854,Z1854⟩,⟨Z2669,Z7173,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z392 1),Z3879,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),(R Z5185 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1993 7),(R Z6787 u4 4),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2939 57),Z7409,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z628,(R Z4266 u90 90),Z628,Z628⟩,⟨Z1476,(R Z5458 u114 114),Z1476,Z1476⟩,⟨(R u107 Z2226 107),Z6889,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3302 126),(R Z7646 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3550,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 (R u76 Z803 76) 96),(R Z4568 u114 114),(R u96 (R u76 Z803 76) 96),(R u96 (R u76 Z803 76) 96)⟩,⟨Z1737,Z6030,Z1737,Z1737⟩,⟨(R Z2505 u108 108),Z7034,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨Z296,Z3739,Z296,Z296⟩,⟨(R u117 Z1064 117),(R Z5045 u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1898,(R Z6717 u4 4),Z1898,Z1898⟩,⟨Z2700,Z7263,Z2700,Z2700⟩⟩,⟨⟨Z458,Z4080,Z458,Z458⟩,⟨(R u57 Z1245 57),(R Z5262 u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2032,(R Z6811 u4 4),Z2032,Z2032⟩,⟨(R u121 Z2963 121),Z7481,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z657,(R (R Z4292 u90 90) u114 114),Z657,Z657⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5532,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R (R Z2266 u12 12) u43 43),Z6915,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3341,(R (R Z7693 u28 28) u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3596,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z864,Z4655,Z864,Z864⟩,⟨Z1777,(R Z6218 u108 108),Z1777,Z1777⟩,⟨Z2584,Z7068,Z2584,Z2584⟩⟩,⟨⟨(R u71 Z321 71),Z3782,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1103,(R Z5088 u84 84),Z1103,Z1103⟩,⟨Z1943,(R (R Z6744 u4 4) u108 108),Z1943,Z1943⟩,⟨(R (R u117 Z2769 117) u125 125),Z7305,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4150 u84 84),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1358,(R Z5320 u90 90),Z1358,Z1358⟩,⟨Z2078,(R Z6837 u4 4),Z2078,Z2078⟩,⟨(R u121 Z3046 121),(R Z7518 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z699,(R Z4346 u114 114),Z699,Z699⟩,⟨(R u96 Z1634 96),(R Z5666 u114 114),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2334,(R Z6936 u28 28),Z2334,Z2334⟩,⟨Z3417,(R Z7746 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3647,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z938,(R (R Z4915 u84 84) u114 114),Z938,Z938⟩,⟨Z1818,(R Z6409 u28 28),Z1818,Z1818⟩,⟨Z2647,Z7122,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z342 7),Z3854,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),(R Z5136 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1966,(R Z6766 u4 4),Z1966,Z1966⟩,⟨(R u56 Z2832 56),(R Z7353 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u76 Z589 76),Z4200,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1386,(R Z5380 u90 90),Z1386,Z1386⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6867 u4 4),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3200 126),(R Z7590 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4403,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u96 Z1655 96),(R Z5762 u114 114),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u126 Z2393 126),(R Z6961 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3454,Z7770,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3521,(R Z7833 u108 108),(R u1 Z15 1)⟩,⟨(R u96 Z787 96),(R Z4532 u114 114),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1712,(R Z5986 u4 4),Z1712,Z1712⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7005 u108 108),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z270,Z3710,Z270,Z270⟩,⟨Z1044,Z5000,Z1044,Z1044⟩,⟨Z1863,(R Z6674 u108 108),Z1863,Z1863⟩,⟨(R u56 Z2673 56),Z7196,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u65 Z418 65),Z3883,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,(R Z5201 u90 90),Z1182,Z1182⟩,⟨(R u71 Z2007 71),(R Z6795 u4 4),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2946 57),Z7438,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z635,(R Z4272 u90 90),Z635,Z635⟩,⟨Z1485,Z5471,Z1485,Z1485⟩,⟨(R (R u107 Z2236 107) u108 108),Z6893,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3318,Z7661,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3568,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),Z4583,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1743,Z6054,Z1743,Z1743⟩,⟨(R u57 Z2515 57),Z7047,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z303 7),Z3753,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1077,(R Z5061 u84 84),Z1077,Z1077⟩,⟨(R u117 Z1903 117),(R Z6723 u4 4),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2716 u84 84) u114 114),Z7285,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R Z464 u12 12),Z4096,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1277 121),Z5272,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u56 Z2042 56),(R Z6816 u4 4),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7489,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4306 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u63 Z1566 63),Z5544,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2310,Z6920,Z2310,Z2310⟩,⟨Z3376,Z7712,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3611,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z879,(R Z4674 u114 114),Z879,Z879⟩,⟨(R Z1790 u43 43),Z6286,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2619,Z7074,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z326 71),Z3789,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1115,(R Z5100 u84 84),Z1115,Z1115⟩,⟨(R Z1949 u46 46),(R Z6750 u4 4),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7310 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z4164 u84 84),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R Z1364 u28 28),(R Z5330 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2082 u120 120),(R (R (R Z6844 u4 4) u28 28) u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z3059 121),Z7533,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z703,Z4362,Z703,Z703⟩,⟨(R u96 Z1639 96),(R Z5687 u114 114),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R Z2344 u125 125),Z6940,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3425,(R Z7753 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3663,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z958,Z4930,Z958,Z958⟩,⟨Z1823,(R Z6494 u28 28),Z1823,Z1823⟩,⟨Z2656,(R Z7135 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z362 71),Z3861,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1143 7),(R Z5146 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1972,(R Z6770 u4 4),Z1972,Z1972⟩,⟨(R u117 Z2864 117),(R Z7359 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4224,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1392,(R Z5401 u90 90),Z1392,Z1392⟩,⟨Z2151,(R Z6872 u4 4),Z2151,Z2151⟩,⟨(R u126 Z3204 126),(R Z7594 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z740 71),Z4469,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,Z5772,Z1659,Z1659⟩,⟨(R u63 Z2404 63),Z6976,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3470,Z7789,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3527,(R Z7839 u108 108),(R u65 Z19 65)⟩,⟨(R u76 Z795 76),Z4547,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1720,(R Z6002 u4 4),Z1720,Z1720⟩,⟨Z2484,Z7020,Z2484,Z2484⟩⟩,⟨⟨Z288,Z3726,Z288,Z288⟩,⟨(R Z1049 u53 53),(R Z5015 u114 114),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1868 u108 108),(R Z6694 u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2679 56),Z7221,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u65 Z427 65),Z3907,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1203 u32 32),(R Z5216 u114 114),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u71 Z2016 71),(R Z6799 u4 4),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2951 121),Z7455,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z646,(R Z4283 u90 90),Z646,Z646⟩,⟨(R Z1496 u125 125),Z5492,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6897 u108 108),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3323,(R Z7674 u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3574,Z35,Z35⟩,⟨(R u65 Z845 65),(R Z4627 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1756,Z6122,Z1756,Z1756⟩,⟨(R u121 Z2548 121),Z7056,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3759,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1086,(R (R Z5067 u84 84) u114 114),Z1086,Z1086⟩,⟨(R u117 Z1914 117),(R Z6732 u4 4),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2749 117),Z7295,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u76 Z479 76),Z4115,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1296,(R Z5292 u114 114),Z1296,Z1296⟩,⟨Z2057,(R Z6822 u4 4),Z2057,Z2057⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7501,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z681,Z4322,Z681,Z681⟩,⟨(R u96 Z1581 96),Z5564,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6924,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3384,Z7722,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4688 u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1794,Z6330,Z1794,Z1794⟩,⟨Z2635,Z7080,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z330 71),Z3827,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1123,(R Z5108 u84 84),Z1123,Z1123⟩,⟨Z1954,(R Z6755 u4 4),Z1954,Z1954⟩,⟨(R u62 Z2790 62),(R Z7322 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4171 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1372,(R Z5353 u90 90),Z1372,Z1372⟩,⟨(R u57 Z2100 57),(R Z6856 u4 4),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7562 u108 108),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4380,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u96 Z1643 96),Z5700,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u126 Z2377 126),Z6947,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3441,(R Z7757 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3672,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z967 u84 84),(R (R Z4946 u90 90) u114 114),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1830,(R Z6546 u28 28),Z1830,Z1830⟩,⟨Z2661,Z7158,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z366 71),Z3866,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),(R Z5155 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1976,(R Z6777 u4 4),Z1976,Z1976⟩,⟨(R u56 Z2884 56),Z7377,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z609,(R Z4232 u114 114),Z609,Z609⟩,⟨(R u76 Z1430 76),Z5419,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2162 u46 46),(R Z6877 u4 4),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3208 126),Z7612,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4490 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),(R Z5823 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2431,Z6983,Z2431,Z2431⟩,⟨Z3488,Z7801,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3501,(R Z7813 u108 108),(R u1 Z6 1)⟩,⟨(R (R Z779 u12 12) u32 32),Z4508,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u65 Z1694 65),(R Z5954 u4 4),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2451 u127 127),(R Z6993 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3689,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z977,(R Z4960 u114 114),Z977,Z977⟩,⟨Z1848,(R Z6566 u28 28),Z1848,Z1848⟩,⟨Z2666,(R Z7168 u108 108),Z2666,Z2666⟩⟩,⟨⟨Z386,Z3876,Z386,Z386⟩,⟨(R u71 Z1167 71),(R Z5176 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1987 7),(R Z6782 u4 4),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u56 Z2900 56) u64 64),Z7399,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z623,(R Z4254 u90 90),Z623,Z623⟩,⟨(R (R Z1470 u30 30) u61 61),Z5447,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2186 u108 108),Z6886,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7637,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3545,(R Z7851 u108 108),(R u65 Z24 65)⟩,⟨(R u96 Z800 96),Z4563,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1734,(R Z6022 u4 4),Z1734,Z1734⟩,⟨(R Z2502 u108 108),(R Z7027 u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨Z293,Z3735,Z293,Z293⟩,⟨(R u117 Z1058 117),Z5037,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1893,(R Z6714 u4 4),Z1893,Z1893⟩,⟨(R u56 Z2684 56),(R Z7254 u28 28),(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨Z440,(R Z4060 u90 90),Z440,Z440⟩,⟨(R u57 Z1239 57),Z5251,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2023 71),(R Z6807 u4 4),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),Z7476,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z652,(R (R Z4289 u90 90) u114 114),Z652,Z652⟩,⟨(R u126 Z1535 126),Z5525,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2259,Z6902,Z2259,Z2259⟩,⟨Z3333,Z7685,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3593,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z854 65),(R Z4650 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1763 u114 114),(R Z6154 u108 108),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2579,Z7062,Z2579,Z2579⟩⟩,⟨⟨(R u71 Z318 71),Z3776,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1099,(R (R Z5081 u84 84) u90 90),Z1099,Z1099⟩,⟨Z1931,(R Z6741 u4 4),Z1931,Z1931⟩,⟨(R u117 Z2764 117),Z7301,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4136 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1341,(R Z5313 u90 90),Z1341,Z1341⟩,⟨Z2071,(R Z6832 u4 4),Z2071,Z2071⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7510,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z693,Z4340,Z693,Z693⟩,⟨Z1591,(R Z5657 u114 114),Z1591,Z1591⟩,⟨Z2325,Z6932,Z2325,Z2325⟩,⟨Z3412,(R Z7739 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3642,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4905 u84 84) u90 90),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u107 Z1805 107),Z6382,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2644,Z7112,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z336 7),Z3833,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1128,(R Z5131 u84 84),Z1128,Z1128⟩,⟨Z1962,(R Z6762 u4 4),Z1962,Z1962⟩,⟨Z2825,(R Z7339 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u76 Z583 76),(R Z4191 u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1379,(R Z5371 u90 90),Z1379,Z1379⟩,⟨(R u121 Z2119 121),(R Z6863 u4 4),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3121 u108 108),Z7582,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4399 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 Z1651 96),Z5736,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u126 Z2388 126),(R Z6955 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3449,(R (R Z7765 u28 28) u108 108),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3512,(R Z7823 u108 108),(R u1 Z12 1)⟩,⟨(R (R Z783 u12 12) u32 32),Z4528,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u65 Z1701 65),(R Z5970 u4 4),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2463,(R Z6999 u28 28),Z2463,Z2463⟩⟩,⟨⟨Z267,Z3696,Z267,Z267⟩,⟨Z1023,Z4992,Z1023,Z1023⟩,⟨Z1856,Z6622,Z1856,Z1856⟩,⟨Z2670,Z7174,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z398 1),Z3880,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),(R Z5193 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1995 7),(R Z6791 u4 4),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2940 57),(R Z7413 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z629,(R Z4267 u90 90),Z629,Z629⟩,⟨Z1479,Z5462,Z1479,Z1479⟩,⟨(R u107 Z2232 107),Z6890,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R u96 Z3303 96) 126),(R (R Z7648 u28 28) u108 108),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3563,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z804 96),Z4570,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1738,Z6038,Z1738,Z1738⟩,⟨(R Z2506 u108 108),Z7036,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨Z297,Z3741,Z297,Z297⟩,⟨(R u117 Z1067 117),Z5049,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1899,(R Z6718 u4 4),Z1899,Z1899⟩,⟨(R (R Z2713 u114 114) u120 120),Z7270,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨Z459,Z4082,Z459,Z459⟩,⟨(R u57 Z1248 57),Z5266,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u56 Z2036 56),(R Z6812 u4 4),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7484 u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z663,(R Z4294 u90 90),Z663,Z663⟩,⟨(R u126 Z1546 126),Z5535,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2267 u12 12) u43 43),Z6917,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3372,(R Z7695 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3608,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z873,Z4666,Z873,Z873⟩,⟨(R Z1787 u43 43),Z6226,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2585,Z7070,Z2585,Z2585⟩⟩,⟨⟨(R u71 Z322 71),Z3783,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,(R Z5092 u84 84),Z1105,Z1105⟩,⟨(R Z1945 u46 46),(R Z6745 u4 4),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7307,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4152 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1360,(R (R Z5321 u90 90) u114 114),Z1360,Z1360⟩,⟨(R Z2079 u120 120),(R (R Z6841 u4 4) u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7520,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z700,(R Z4347 u114 114),Z700,Z700⟩,⟨(R u96 Z1635 96),Z5670,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2336,Z6937,Z2336,Z2336⟩,⟨Z3420,(R Z7748 u28 28),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3649,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z940,(R Z4919 u84 84),Z940,Z940⟩,⟨Z1819,(R Z6410 u28 28),Z1819,Z1819⟩,⟨Z2649,(R Z7128 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z343 7),Z3858,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),(R Z5138 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1968,(R Z6767 u4 4),Z1968,Z1968⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z7355 u28 28),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u76 Z593 76),Z4211,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1388,(R (R Z5391 u90 90) u114 114),Z1388,Z1388⟩,⟨(R u121 Z2126 121),(R Z6869 u4 4),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3201 126),(R Z7591 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z733 71),Z4404,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u96 Z1656 96),Z5766,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u126 Z2394 126),Z6965,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3456,Z7776,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3522,Z7834,(R u1 Z16 1)⟩,⟨Z788,Z4534,Z788,Z788⟩,⟨Z1715,(R (R Z5990 u4 4) u28 28),Z1715,Z1715⟩,⟨(R (R Z2478 u46 46) u64 64),Z7010,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z271,Z3713,Z271,Z271⟩,⟨(R Z1046 u53 53),(R Z5006 u114 114),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1865 u108 108),Z6678,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2675,Z7200,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z421 65),Z3884,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u56 Z1195 56),(R (R Z5202 u90 90) u114 114),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u71 Z2010 71),(R (R Z6796 u4 4) u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2947 57),(R Z7444 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z638,(R Z4274 u90 90),Z638,Z638⟩,⟨Z1487,(R Z5482 u114 114),Z1487,Z1487⟩,⟨(R (R u107 Z2237 107) u108 108),Z6894,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3319,Z7665,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3569,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z823 1),Z4584,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1749,Z6077,Z1749,Z1749⟩,⟨(R u57 Z2521 57),Z7051,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z304 7),Z3754,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1079,(R Z5062 u84 84),Z1079,Z1079⟩,⟨(R u117 Z1905 117),(R Z6724 u4 4),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7288 u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4099 u114 114),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1279 121),Z5275,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u56 Z2044 56),(R Z6817 u4 4),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7491 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4307 u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u63 Z1571 63),(R Z5545 u114 114),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2313,Z6921,Z2313,Z2313⟩,⟨Z3378,Z7718,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z882,(R Z4675 u114 114),Z882,Z882⟩,⟨(R Z1791 u43 43),Z6294,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2620,Z7076,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z327 71),Z3792,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1118,(R Z5103 u84 84),Z1118,Z1118⟩,⟨(R Z1950 u46 46),(R Z6751 u4 4),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7314,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R (R Z4166 u84 84) u114 114),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R Z1365 u28 28),(R Z5333 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2083,(R (R Z6846 u4 4) u28 28),Z2083,Z2083⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7537,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z704,Z4363,Z704,Z704⟩,⟨(R u96 Z1640 96),Z5691,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2345 u125 125),Z6941,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3427,(R Z7754 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z194,Z3665,Z194,Z194⟩,⟨Z961,(R Z4931 u114 114),Z961,Z961⟩,⟨Z1824,(R Z6518 u108 108),Z1824,Z1824⟩,⟨Z2658,Z7139,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z363 71),Z3862,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),(R Z5150 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1973,(R Z6772 u4 4),Z1973,Z1973⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7360 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4227,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1393,(R (R Z5403 u90 90) u114 114),Z1393,Z1393⟩,⟨(R Z2157 u46 46),(R Z6873 u4 4),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3205 126),(R Z7595 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4470,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),(R Z5774 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2423 u43 43),(R Z6978 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3471,(R Z7792 u108 108),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3530,(R Z7844 u108 108),(R u65 Z20 65)⟩,⟨(R u96 (R u76 Z796 76) 96),Z4548,(R u96 (R u76 Z796 76) 96),(R u96 (R u76 Z796 76) 96)⟩,⟨Z1723,(R Z6005 u4 4),Z1723,Z1723⟩,⟨Z2488,Z7022,Z2488,Z2488⟩⟩,⟨⟨Z289,Z3727,Z289,Z289⟩,⟨Z1051,Z5019,Z1051,Z1051⟩,⟨(R Z1869 u108 108),(R Z6698 u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2680,Z7232,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z428 65),Z3914,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1210 96),Z5220,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u71 Z2018 71),(R Z6800 u4 4),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2952 121),Z7459,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z647,(R Z4284 u90 90),Z647,Z647⟩,⟨(R Z1497 u125 125),(R Z5494 u114 114),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u107 Z2241 107),Z6898,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3325,Z7675,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z847 65),(R Z4628 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1759 u114 114),Z6126,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7057,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3760,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1088,(R Z5068 u84 84),Z1088,Z1088⟩,⟨Z1919,(R Z6733 u4 4),Z1919,Z1919⟩,⟨(R u117 Z2751 117),(R Z7297 u28 28),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u76 Z481 76),Z4116,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5296,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2058,(R Z6823 u4 4),Z2058,Z2058⟩,⟨Z3018,(R Z7502 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z683,Z4324,Z683,Z683⟩,⟨(R u96 Z1582 96),(R Z5566 u114 114),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6925,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3385,(R Z7728 u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z88,Z3633,Z88,Z88⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4702,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u107 Z1796 107),(R Z6334 u108 108),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2637,Z7089,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z331 71),Z3828,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1124,(R (R Z5109 u84 84) u114 114),Z1124,Z1124⟩,⟨Z1955,(R Z6756 u4 4),Z1955,Z1955⟩,⟨(R u62 Z2792 62),Z7326,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4181 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1373,(R Z5356 u90 90),Z1373,Z1373⟩,⟨(R u57 Z2102 57),(R Z6857 u4 4),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7568 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4382,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u96 Z1644 96),(R Z5711 u114 114),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u126 Z2380 126),Z6948,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3443,(R Z7758 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3674,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z968 u84 84),(R Z4950 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1832,(R Z6550 u28 28),Z1832,Z1832⟩,⟨Z2662,Z7160,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z367 71),Z3868,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),(R (R Z5166 u84 84) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1977,(R Z6778 u4 4),Z1977,Z1977⟩,⟨(R u56 Z2885 56),Z7383,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z615,Z4235,Z615,Z615⟩,⟨(R u96 (R u76 Z1439 76) 96),Z5421,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2171,(R (R Z6878 u4 4) u108 108),Z2171,Z2171⟩,⟨(R u126 Z3209 126),Z7618,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4492 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1675 1),(R Z5826 u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u107 Z2432 107),Z6986,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3489,(R Z7804 u108 108),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3503,Z7815,(R u1 Z7 1)⟩,⟨(R Z780 u12 12),Z4516,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1695 65),(R Z5958 u4 4),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,(R Z6995 u28 28),Z2454,Z2454⟩⟩,⟨⟨Z247,Z3690,Z247,Z247⟩,⟨Z983,Z4964,Z983,Z983⟩,⟨Z1850,(R Z6586 u108 108),Z1850,Z1850⟩,⟨(R u56 Z2667 56),Z7170,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z387,Z3877,Z387,Z387⟩,⟨(R u71 Z1169 71),(R (R Z5178 u84 84) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1990 7),(R Z6785 u4 4),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7401 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z624,(R Z4258 u90 90),Z624,Z624⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5448 u114 114),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2187,Z6887,Z2187,Z2187⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7639 u108 108),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3547,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 (R u76 Z801 76) 96),Z4564,(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,⟨Z1735,(R Z6026 u4 4),Z1735,Z1735⟩,⟨(R Z2503 u108 108),Z7029,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨Z294,Z3737,Z294,Z294⟩,⟨Z1060,Z5040,Z1060,Z1060⟩,⟨(R Z1894 u53 53),(R Z6715 u4 4),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u56 Z2685 56),(R Z7255 u28 28),(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨Z446,Z4064,Z446,Z446⟩,⟨(R u57 Z1242 57),(R Z5252 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2030,(R (R Z6808 u4 4) u28 28),Z2030,Z2030⟩,⟨(R u121 Z2961 121),Z7477,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z653,(R (R Z4290 u90 90) u114 114),Z653,Z653⟩,⟨(R u126 Z1536 126),(R Z5526 u114 114),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2264 u12 12) u43 43),Z6904,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3335,(R Z7691 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3594,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z856 65),(R Z4651 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1764 u114 114),Z6162,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2581,Z7063,Z2581,Z2581⟩⟩,⟨⟨(R u71 Z319 71),Z3778,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1101 u30 30),(R (R (R Z5082 u84 84) u90 90) u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1934,(R Z6742 u4 4),Z1934,Z1934⟩,⟨(R (R u117 Z2766 117) u125 125),Z7302,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4142 u84 84),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1353,(R Z5315 u90 90),Z1353,Z1353⟩,⟨Z2074,(R Z6833 u4 4),Z2074,Z2074⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7512 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z695,Z4342,Z695,Z695⟩,⟨(R Z1605 u127 127),Z5661,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2326,Z6933,Z2326,Z2326⟩,⟨Z3413,(R Z7742 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3644,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z917,(R Z4909 u84 84),Z917,Z917⟩,⟨(R u107 Z1808 107),(R Z6386 u108 108),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2645,(R Z7114 u108 108),Z2645,Z2645⟩⟩,⟨⟨(R u7 Z337 7),Z3835,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1129,(R (R Z5132 u84 84) u114 114),Z1129,Z1129⟩,⟨Z1963,(R Z6764 u4 4),Z1963,Z1963⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7347,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4192 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1384,(R Z5375 u90 90),Z1384,Z1384⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6864 u4 4),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3123 u108 108),(R Z7588 u28 28),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4400 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 Z1652 96),(R Z5738 u114 114),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u126 Z2390 126),Z6957,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3451,(R Z7766 u28 28),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3517,Z7825,(R u1 Z13 1)⟩,⟨(R (R Z784 u12 12) u32 32),(R Z4530 u114 114),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨(R u65 Z1703 65),(R Z5974 u4 4),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2472,Z7001,Z2472,Z2472⟩⟩,⟨⟨Z268,Z3707,Z268,Z268⟩,⟨Z1025,Z4995,Z1025,Z1025⟩,⟨Z1857,(R Z6638 u108 108),Z1857,Z1857⟩,⟨(R u56 Z2671 56),(R Z7178 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u1 Z405 1),Z3881,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1175 71),(R Z5194 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1996 7),(R Z6793 u4 4),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2941 57),Z7417,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z631,(R Z4270 u90 90),Z631,Z631⟩,⟨Z1481,Z5466,Z1481,Z1481⟩,⟨(R u107 Z2233 107),(R Z6891 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z7650 u28 28),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3564,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z811,Z4571,Z811,Z811⟩,⟨Z1739,Z6042,Z1739,Z1739⟩,⟨Z2507,Z7037,Z2507,Z2507⟩⟩,⟨⟨Z298,Z3750,Z298,Z298⟩,⟨Z1070,(R Z5058 u84 84),Z1070,Z1070⟩,⟨(R u117 Z1900 117),(R Z6719 u4 4),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z7278,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R Z461 u12 12),Z4084,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1274 121),Z5270,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u56 Z2038 56),(R Z6813 u4 4),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2965,Z7486,Z2965,Z2965⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4295 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1553,(R Z5536 u114 114),Z1553,Z1553⟩,⟨(R Z2268 u12 12),Z6918,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3373,Z7699,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3609,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z875,Z4667,Z875,Z875⟩,⟨Z1788,Z6234,Z1788,Z1788⟩,⟨Z2586,(R Z7072 u28 28),Z2586,Z2586⟩⟩,⟨⟨(R u71 Z324 71),Z3786,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1108,(R Z5095 u84 84),Z1108,Z1108⟩,⟨(R Z1946 u46 46),(R Z6746 u4 4),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7308,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4160 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1361,(R Z5325 u90 90),Z1361,Z1361⟩,⟨(R Z2080 u120 120),(R (R Z6842 u4 4) u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z3048 121),(R Z7525 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z701,(R Z4348 u114 114),Z701,Z701⟩,⟨(R u96 Z1637 96),(R Z5681 u114 114),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2339,Z6938,Z2339,Z2339⟩,⟨Z3422,(R (R Z7750 u28 28) u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3651,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z942,(R Z4921 u90 90),Z942,Z942⟩,⟨Z1820,(R Z6434 u108 108),Z1820,Z1820⟩,⟨Z2651,(R Z7131 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z344 7),Z3859,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),(R Z5141 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1969,(R Z6768 u4 4),Z1969,Z1969⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z7356 u28 28),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4212,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1390,(R Z5395 u90 90),Z1390,Z1390⟩,⟨(R u121 Z2128 121),(R (R Z6870 u4 4) u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3202 126),(R Z7592 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z736 71),Z4415,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u96 Z1657 96),(R Z5768 u114 114),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2401,Z6969,Z2401,Z2401⟩,⟨Z3458,Z7782,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3524,(R Z7837 u108 108),(R u1 Z17 1)⟩,⟨(R u96 (R u76 Z790 76) 96),Z4535,(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,⟨Z1717,(R Z5994 u4 4),Z1717,Z1717⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7012 u108 108),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z285,Z3715,Z285,Z285⟩,⟨(R Z1047 u53 53),Z5010,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z1866 u108 108),Z6682,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2677 56),Z7203,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u65 Z422 65),Z3885,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u56 Z1198 56),(R Z5206 u90 90),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u71 Z2012 71),(R Z6797 u4 4),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7447 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z641,(R Z4275 u90 90),Z641,Z641⟩,⟨Z1490,Z5486,Z1490,Z1490⟩,⟨(R (R u107 Z2238 107) u108 108),Z6895,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3321,Z7667,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3570,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),Z4623,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1751,Z6094,Z1751,Z1751⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7054,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3756,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1082,(R Z5063 u84 84),Z1082,Z1082⟩,⟨(R u117 Z1909 117),(R Z6725 u4 4),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z7293,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4100 u114 114),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1280 121),(R Z5286 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u56 Z2047 56),(R Z6818 u4 4),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7495,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z679,(R Z4308 u90 90),Z679,Z679⟩,⟨(R Z1574 u32 32),Z5549,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6922 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3380,(R Z7719 u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z885,(R Z4686 u114 114),Z885,Z885⟩,⟨Z1792,(R Z6310 u28 28),Z1792,Z1792⟩,⟨Z2623,Z7077,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z328 71),Z3823,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1119,(R Z5105 u84 84),Z1119,Z1119⟩,⟨Z1951,(R Z6752 u4 4),Z1951,Z1951⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7316 u108 108),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4167 u84 84) u114 114),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1368,(R (R Z5334 u90 90) u114 114),Z1368,Z1368⟩,⟨(R u57 Z2089 57),(R Z6849 u4 4),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,Z7555,Z3071,Z3071⟩⟩,⟨⟨Z705,Z4364,Z705,Z705⟩,⟨(R u96 Z1641 96),(R Z5693 u114 114),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R Z2346 u125 125),(R Z6942 u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3428,(R (R Z7755 u28 28) u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3670,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z964 u84 84),Z4935,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1826,(R Z6538 u28 28),Z1826,Z1826⟩,⟨Z2659,(R Z7141 u108 108),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z364 71),Z3863,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),(R (R Z5151 u84 84) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1974,(R Z6773 u4 4),Z1974,Z1974⟩,⟨(R u56 Z2879 56),Z7364,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4228,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R (R Z5406 u90 90) u114 114),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R Z2159 u46 46),(R (R Z6874 u4 4) u108 108),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3206 126),(R Z7596 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4473,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),(R Z5777 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2428 107),Z6980,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3472,Z7798,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,Z7846,(R u65 Z21 65)⟩,⟨(R u76 Z797 76),Z4558,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1724,(R Z6006 u4 4),Z1724,Z1724⟩,⟨Z2489,(R Z7023 u108 108),Z2489,Z2489⟩⟩,⟨⟨Z290,Z3729,Z290,Z290⟩,⟨(R u117 Z1053 117),(R Z5030 u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1871,Z6702,Z1871,Z1871⟩,⟨Z2681,Z7242,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z430 65),Z3966,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1222 96),(R Z5229 u114 114),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u71 Z2019 71),(R Z6804 u4 4),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2953 121),Z7462,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z649,(R Z4286 u90 90),Z649,Z649⟩,⟨(R Z1498 u125 125),(R Z5497 u114 114),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2253,Z6899,Z2253,Z2253⟩,⟨Z3326,Z7676,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3579,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),Z4631,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1760,(R Z6130 u28 28),Z1760,Z1760⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7058 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3762,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1095,(R Z5071 u84 84),Z1095,Z1095⟩,⟨Z1924,(R Z6735 u4 4),Z1924,Z1924⟩,⟨(R u117 Z2755 117),Z7298,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z484,(R Z4124 u84 84),Z484,Z484⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5298 u114 114),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2061,(R (R Z6829 u4 4) u28 28),Z2061,Z2061⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7503,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z686,Z4326,Z686,Z686⟩,⟨(R u96 Z1584 96),(R Z5572 u114 114),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2321 u61 61),Z6926,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3386,Z7730,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3635,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z913 u84 84) u114 114),Z4703,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1797,Z6338,Z1797,Z1797⟩,⟨Z2638,Z7093,Z2638,Z2638⟩⟩,⟨⟨(R u71 Z332 71),Z3829,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1125,(R Z5113 u84 84),Z1125,Z1125⟩,⟨Z1957,(R Z6757 u4 4),Z1957,Z1957⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7332,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4182 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1374,(R (R Z5357 u90 90) u114 114),Z1374,Z1374⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6858 u4 4),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7572,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4384,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u96 Z1646 96),Z5715,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u126 Z2382 126),(R Z6949 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3445,(R (R Z7759 u28 28) u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3675,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z969,Z4952,Z969,Z969⟩,⟨Z1835,(R (R Z6554 u28 28) u108 108),Z1835,Z1835⟩,⟨Z2663,Z7161,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z368 71),Z3873,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),(R Z5170 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1981 7),(R Z6779 u4 4),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u56 Z2888 56),Z7386,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z618,Z4246,Z618,Z618⟩,⟨Z1447,(R Z5425 u114 114),Z1447,Z1447⟩,⟨Z2180,(R (R Z6879 u4 4) u108 108),Z2180,Z2180⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7620,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4494,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1680,(R Z5838 u114 114),Z1680,Z1680⟩,⟨(R u107 Z2434 107),(R Z6988 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3491,Z7806,Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36251 ok36251)
