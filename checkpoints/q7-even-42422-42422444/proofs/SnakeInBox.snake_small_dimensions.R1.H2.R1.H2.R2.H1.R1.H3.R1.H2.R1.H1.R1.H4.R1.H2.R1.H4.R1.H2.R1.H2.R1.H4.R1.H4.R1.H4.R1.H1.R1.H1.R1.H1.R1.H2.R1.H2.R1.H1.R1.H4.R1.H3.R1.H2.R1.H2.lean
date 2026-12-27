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
private def s40453 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162407) (lf 90117) (lf 90117)) (node (lf 15100813469) (lf 1117002668079775816) (lf 15100813469) (lf 15100813469)) (node (lf 15235342531) (lf 1103496267310956556) (lf 15235342531) (lf 15235342531)) (node (lf 53332689952801) (lf 7305649325995941199894) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 80999653353768227677749252) (lf 3539277) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 32438613270563) (lf 9150422815860589019164) (lf 32438613270563) (lf 32438613270563)) (node (lf 128106595147973) (lf 1103492971191943216) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500755045) (lf 8560081968405024210970) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12013707411) (lf 3391869) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 94564711301164) (lf 12819226791) (lf 12819226791)) (node (lf 7449862223) (lf 7305586270103599759372) (lf 7449862223) (lf 7449862223)) (node (lf 1657385143260479536) (lf 7010555471708161441828) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 8043618171440365453450) (lf 1116987273641295883) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105016045559963) (lf 9150539923744552026166) (lf 105016045559963) (lf 105016045559963)) (node (lf 14161600663) (lf 8560226075896518934540) (lf 14161600663) (lf 14161600663)) (node (lf 210014640652350) (lf 7453340386469849055280) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1138823) (lf 3506477) (lf 1138823) (lf 1138823)) (node (lf 11476983971) (lf 116554944118795) (lf 11476983971) (lf 11476983971)) (node (lf 117111747322053) (lf 1103469879971020826) (lf 117111747322053) (lf 117111747322053)) (node (lf 9445746397716005126304) (lf 8560081966206000955414) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 139275) (lf 3391835) (lf 139275) (lf 139275)) (node (lf 1417261) (lf 819749693805658152) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 1103490773510832196) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500509225) (lf 8191264180520473935898) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14295408787) (lf 85771235524636) (lf 14295408787) (lf 14295408787)) (node (lf 12282388643) (lf 9150539918246993887276) (lf 12282388643) (lf 12282388643)) (node (lf 5436465225) (lf 828750301761896460) (lf 5436465225) (lf 5436465225)) (node (lf 2023603) (lf 909817290588504100) (lf 2023603) (lf 2023603))) (node (node (lf 103914386186381) (lf 123154362794036) (lf 103914386186381) (lf 103914386186381)) (node (lf 12684992669) (lf 981886980059775034) (lf 12684992669) (lf 12684992669)) (node (lf 1549304248486494280) (lf 828750302298767380) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3482023) (lf 107764488273988) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 1409392645) (lf 1409392645)) (node (lf 11074289796) (lf 123154631262304) (lf 11074289796) (lf 11074289796)) (node (lf 12027736546106405347394) (lf 1103473179177041956) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 107598678058756990325784612) (lf 6125039693076896153626) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1695883) (lf 3391845) (lf 1695883) (lf 1695883)) (node (lf 130304007577771) (lf 1008906378532012072) (lf 130304007577771) (lf 130304007577771)) (node (lf 12248998395249496195084) (lf 1103509465611436106) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 130857723248810) (lf 7453277327278972731424) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1499287) (lf 100064886702120) (lf 1499287) (lf 1499287)) (node (lf 11437512780695877238806) (lf 1008908577555300404) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 941365585509941392) (lf 7305658327697637818380) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974951) (lf 936849888703545382) (lf 974951) (lf 974951))) (node (node (lf 6375612447) (lf 954863185889493046) (lf 6375612447) (lf 6375612447)) (node (lf 12819341489) (lf 9150620998433449492552) (lf 12819341489) (lf 12819341489)) (node (lf 999920078253867210) (lf 765693306419363860) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211535) (lf 8560181067388035842110) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1188989886728896516) (lf 3162439) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 819750800901554310) (lf 85768618180636) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964805) (lf 1103489671985922086) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407277777063) (lf 8560027925209495666714) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3288604689) (lf 3359091) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 1117004865827602472) (lf 3288719399) (lf 3288719399)) (node (lf 121509793800333) (lf 6493920523659648335884) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927759) (lf 6494001601647080685604) (lf 7449927759) (lf 7449927759))) (node (node (lf 32437673615379) (lf 136347495235595) (lf 32437673615379) (lf 32437673615379)) (node (lf 7010591510958326464662) (lf 1117015860944044084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698569875) (lf 909828289194442764) (lf 14698569875) (lf 14698569875)) (node (lf 1121531563521933496) (lf 1044926379995103270) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14966841503) (lf 1008908580441292858) (lf 14966841503) (lf 14966841503)) (node (lf 1153025970829459632) (lf 1035947767908565082) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 53332690034767) (lf 909808494495481876) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195163) (lf 8191291226307494019142) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 155659) (lf 3309863) (lf 155659) (lf 155659)) (node (lf 1319057) (lf 112159246549068) (lf 1319057) (lf 1319057)) (node (lf 42336097181763) (lf 1103464382010146836) (lf 42336097181763) (lf 42336097181763)) (node (lf 1585320401457250336) (lf 828753600967917590) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 95118293082253) (lf 3260753) (lf 95118293082253) (lf 95118293082253)) (node (lf 10994520700901422022666) (lf 918820092602056732) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 114362699792580) (lf 1103512762401538096) (lf 114362699792580) (lf 114362699792580)) (node (lf 7047274569) (lf 101165405241370) (lf 7047274569) (lf 7047274569))) (node (node (lf 14161207443) (lf 3506557) (lf 14161207443) (lf 14161207443)) (node (lf 26941189365801) (lf 9150404810258172526636) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040730831) (lf 6272586616372495335436) (lf 16040730831) (lf 16040730831)) (node (lf 974931) (lf 792723700276658212) (lf 974931) (lf 974931))) (node (node (lf 18143888236557) (lf 102263641554996) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911211163) (lf 8486511180285328752694) (lf 105015911211163) (lf 105015911211163)) (node (lf 16577519767) (lf 6051225691885624573972) (lf 16577519767) (lf 16577519767)) (node (lf 2105593) (lf 891809489148756016) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1204363) (lf 3244337) (lf 1204363) (lf 1204363)) (node (lf 15235113123) (lf 1117009264881107028) (lf 15235113123) (lf 15235113123)) (node (lf 954875284611965122) (lf 1103509462390210586) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6913040483) (lf 7305766419586253045782) (lf 6913040483) (lf 6913040483))) (node (node (lf 385035) (lf 3539291) (lf 385035) (lf 385035)) (node (lf 24741897609229) (lf 954857684640038952) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698520779) (lf 1103503967650562116) (lf 14698520779) (lf 14698520779)) (node (lf 15638249672) (lf 1044919782925336602) (lf 15638249672) (lf 15638249672))) (node (node (lf 117108525670533) (lf 954848892238331932) (lf 117108525670533) (lf 117108525670533)) (node (lf 837769598262853778) (lf 9150593961442522431532) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510223437) (lf 7453205258689818394636) (lf 6510223437) (lf 6510223437)) (node (lf 1108019663920054450) (lf 6494019617145101828134) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 103914386137229) (lf 6711312395) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309039) (lf 1116994970223149114) (lf 4228309039) (lf 4228309039)) (node (lf 50033349713947) (lf 7674566191972782178324) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211529) (lf 999907981276201030) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3506491) (lf 10000375941) (lf 10000375941)) (node (lf 30239724216359) (lf 1117015862219309152) (lf 30239724216359) (lf 30239724216359)) (node (lf 113812943986883) (lf 1103486373316771876) (lf 113812943986883) (lf 113812943986883)) (node (lf 61029942616135) (lf 7231844337501482516506) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433759) (lf 3539301) (lf 1433759) (lf 1433759)) (node (lf 130304007577765) (lf 1008908577555300392) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082885) (lf 1103512764549021776) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 1044936279357980704) (lf 1941613) (lf 1941613))) (node (node (lf 12416376981) (lf 112159514787880) (lf 12416376981) (lf 12416376981)) (node (lf 105015777091751) (lf 1008916274136809524) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728595) (lf 7010528436916257636364) (lf 1728595) (lf 1728595)) (node (lf 2040055) (lf 1071957877524906022) (lf 2040055) (lf 2040055))) (node (node (lf 4228112407) (lf 100064618643510) (lf 4228112407) (lf 4228112407)) (node (lf 17248542905) (lf 1008918473428697164) (lf 17248542905) (lf 17248542905)) (node (lf 999919527894007962) (lf 909828289731313684) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326223) (lf 8781560010671462629438) (lf 3326223) (lf 3326223)))) (node (node (node (lf 106507) (lf 3293511) (lf 106507) (lf 106507)) (node (lf 8486322024707295297670) (lf 8264916049926136627228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745223) (lf 134701315194918) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407143526599) (lf 7305658335394219212826) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11879456909) (lf 3539315) (lf 11879456909) (lf 11879456909)) (node (lf 4228243499) (lf 1117009263874179112) (lf 4228243499) (lf 4228243499)) (node (lf 8707854107422429315212) (lf 7305577262904345001996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927759) (lf 7453232293481722200100) (lf 7449927759) (lf 7449927759))) (node (node (lf 85232590831888008332066826) (lf 819749699509993516) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653868811560468630) (lf 7379535399074901999670) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544308436063486623764) (lf 7231979437793722482700) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2105581) (lf 792726998811541546) (lf 2105581) (lf 2105581))) (node (node (lf 10625756950164884652048) (lf 1035930175722176523) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1153024871049330848) (lf 1117019159478976612) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 12913153249393756454942) (lf 1044916484390453268) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326235) (lf 936859779073704010) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 548883) (lf 3195179) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 1035940071326973963) (lf 1335331) (lf 1335331)) (node (lf 55531042054213) (lf 1103478675661520916) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345490641) (lf 747680007421476886) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 112710479093893) (lf 3424597) (lf 112710479093893) (lf 112710479093893)) (node (lf 102815948431523) (lf 981870487385358364) (lf 102815948431523) (lf 102815948431523)) (node (lf 1663051) (lf 134704134553680) (lf 1663051) (lf 1663051)) (node (lf 7047258185) (lf 855768597501820954) (lf 7047258185) (lf 7047258185))) (node (node (lf 1220629) (lf 3408255) (lf 1220629) (lf 1220629)) (node (lf 11879702701) (lf 8265042159511796252716) (lf 11879702701) (lf 11879702701)) (node (lf 14966972615) (lf 7231817308207136849932) (lf 14966972615) (lf 14966972615)) (node (lf 679987) (lf 7305766427282834440228) (lf 679987) (lf 679987))) (node (node (lf 1279039888305635348) (lf 112159246352436) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 855787295844155546) (lf 900822186766958650) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 135254024700054) (lf 828747003763834900) (lf 135254024700054) (lf 135254024700054)) (node (lf 3195139) (lf 8191264192615101841456) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3424565) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 1008926172627337306) (lf 29140078370853) (lf 29140078370853)) (node (lf 954875284410613892) (lf 1103489671583268896) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15504007331) (lf 7674737329858134196246) (lf 15504007331) (lf 15504007331))) (node (node (lf 9961593105864873607178) (lf 3277151) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 59926403915789) (lf 1116987273641295912) (lf 59926403915789) (lf 59926403915789)) (node (lf 8043708269824413548682) (lf 1103496271203270726) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040960203) (lf 8560027928508030550048) (lf 16040960203) (lf 16040960203))) (node (node (lf 152834129715218) (lf 85771235917852) (lf 152834129715218) (lf 152834129715218)) (node (lf 1387172460461588500) (lf 837769590141796404) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123709085573325) (lf 6493992581253686394892) (lf 123709085573325) (lf 123709085573325)) (node (lf 958549) (lf 828759099599880230) (lf 958549) (lf 958549))) (node (node (lf 8117414157133615939732) (lf 136348502523956) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819325103) (lf 954873078876897352) (lf 12819325103) (lf 12819325103)) (node (lf 1558295504352788506) (lf 6494001592850987663380) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326217) (lf 1044946176573243466) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3277119) (lf 13221666949) (lf 13221666949)) (node (lf 10846928735012546469922) (lf 136347495727115) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 127007486189767) (lf 1103492970386636836) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563847118798886) (lf 720660608680460314) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1187857) (lf 3539303) (lf 1187857) (lf 1187857)) (node (lf 6936768500368374268044) (lf 954873077803057192) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793849541) (lf 1103509466953613406) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315693645) (lf 891800693055733792) (lf 7315693645) (lf 7315693645))) (node (node (lf 10738647188) (lf 123154362794024) (lf 10738647188) (lf 10738647188)) (node (lf 135802102669479) (lf 1117004865827602484) (lf 135802102669479) (lf 135802102669479)) (node (lf 1745107) (lf 7010555458514021908492) (lf 1745107) (lf 1745107)) (node (lf 2023607) (lf 7674737338654227218470) (lf 2023607) (lf 2023607))) (node (node (lf 10805829783) (lf 1116992772206690358) (lf 10805829783) (lf 10805829783)) (node (lf 12685090993) (lf 981901273710936148) (lf 12685090993) (lf 12685090993)) (node (lf 14832853149) (lf 855765298966937620) (lf 14832853149) (lf 14832853149)) (node (lf 3326229) (lf 8191246189211708604484) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1155211) (lf 3244363) (lf 1155211) (lf 1155211)) (node (lf 7046766631) (lf 85768618278940) (lf 7046766631) (lf 7046766631)) (node (lf 5436416069) (lf 1103489672254357546) (lf 5436416069) (lf 5436416069)) (node (lf 135805726941351) (lf 6494019610548032061466) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14027202705) (lf 3424633) (lf 14027202705) (lf 14027202705)) (node (lf 7449600047) (lf 1035951066443415592) (lf 7449600047) (lf 7449600047)) (node (lf 5436465223) (lf 8191020978444014092300) (lf 5436465223) (lf 5436465223)) (node (lf 7449976937) (lf 828755800930730020) (lf 7449976937) (lf 7449976937))) (node (node (lf 102814874558611) (lf 954857688331354156) (lf 102814874558611) (lf 102814874558611)) (node (lf 2039993) (lf 7822320307239519846454) (lf 2039993) (lf 2039993)) (node (lf 121510330671253) (lf 882782498684698636) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007261) (lf 1044936280029069354) (lf 2007261) (lf 2007261))) (node (node (lf 10805829789) (lf 1116994971498381370) (lf 10805829789) (lf 10805829789)) (node (lf 5033746499) (lf 1103469879031496716) (lf 5033746499) (lf 5033746499)) (node (lf 15101321423) (lf 828747003898052630) (lf 15101321423) (lf 15101321423)) (node (lf 3490077) (lf 1044957166320730200) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3375405) (lf 1138821) (lf 1138821)) (node (lf 11208532131) (lf 981901276328181844) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115941660810297348) (lf 1103509461987557396) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345375905) (lf 8560054944608236683286) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 7526974222789667537028) (lf 3227993) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745452195) (lf 9150593952646429409308) (lf 11745452195) (lf 11745452195)) (node (lf 12175202411205714526218) (lf 1103490773108179006) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 57731139051561) (lf 891797394520850458) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 46732801122309) (lf 3539327) (lf 46732801122309) (lf 46732801122309)) (node (lf 3691421747) (lf 9150503889449974857772) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 693631314334793740) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 7674737337554715590692) (lf 2007251) (lf 2007251))) (node (node (lf 88521223397525) (lf 116553870114827) (lf 88521223397525) (lf 88521223397525)) (node (lf 12685107373) (lf 918836585276473402) (lf 12685107373) (lf 12685107373)) (node (lf 66526963769429) (lf 7674539170375017906196) (lf 66526963769429) (lf 66526963769429)) (node (lf 3318163) (lf 909831590682116158) (lf 3318163) (lf 3318163)))) (node (node (node (lf 106501) (lf 3359031) (lf 106501) (lf 106501)) (node (lf 88255274378863047984037892) (lf 1117012562409111563) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56629748359235) (lf 1103496268653133856) (lf 56629748359235) (lf 56629748359235)) (node (lf 57731139018789) (lf 8191264178321450680342) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1433745) (lf 3440993) (lf 1433745) (lf 1433745)) (node (lf 11068532857727317475340) (lf 123151745187880) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 42336231399437) (lf 1103512763877933126) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040878251) (lf 747685504979615776) (lf 16040878251) (lf 16040878251))) (node (node (lf 12282159251) (lf 1116978478823964700) (lf 12282159251) (lf 12282159251)) (node (lf 65425170161703) (lf 100062269456436) (lf 65425170161703) (lf 65425170161703)) (node (lf 123709085556881) (lf 738667310608580620) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023543) (lf 855785095410728998) (lf 2023543) (lf 2023543))) (node (node (lf 1302559) (lf 900819990092513334) (lf 1302559) (lf 1302559)) (node (lf 105015911309487) (lf 1008916274405441608) (lf 105015911309487) (lf 105015911309487)) (node (lf 121510733373595) (lf 7674593213570546450452) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260685) (lf 127555697705048) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1630343) (lf 3457347) (lf 1630343) (lf 1630343)) (node (lf 10847144912193109418018) (lf 1117019160754192486) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15503843527) (lf 1103509463061299236) (lf 15503843527) (lf 15503843527)) (node (lf 128108608643271) (lf 828752501724708890) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 5435957261) (lf 3441009) (lf 5435957261) (lf 5435957261)) (node (lf 8707709974640019669132) (lf 1117002666804314152) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323589) (lf 5903624713299868942348) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941677) (lf 8560226086891635212320) (lf 1941677) (lf 1941677))) (node (node (lf 12349341844) (lf 9328951336) (lf 12349341844) (lf 12349341844)) (node (lf 105015642742935) (lf 119853479051316) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794259) (lf 792710506137124876) (lf 1794259) (lf 1794259)) (node (lf 1693419988264583256) (lf 909818390100131878) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12819095707) (lf 918836587893719098) (lf 12819095707) (lf 12819095707)) (node (lf 17248493745) (lf 9150593983432754987092) (lf 17248493745) (lf 17248493745)) (node (lf 14832804045) (lf 7674737328758622568468) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 8560226106682844512324) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1155085) (lf 3391821) (lf 1155085) (lf 1155085)) (node (lf 7046832169) (lf 8264961085922410414108) (lf 7046832169) (lf 7046832169)) (node (lf 5973352521) (lf 134702523875376) (lf 5973352521) (lf 5973352521)) (node (lf 9076843046387410583718) (lf 765696604954247194) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1812111379) (lf 3539321) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 1117019159478976552) (lf 16040468655) (lf 16040468655)) (node (lf 6375989323) (lf 5903633720499123699724) (lf 6375989323) (lf 6375989323)) (node (lf 7449747505) (lf 7453250307880231714852) (lf 7449747505) (lf 7449747505))) (node (node (lf 120409073868947) (lf 94564711235595) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414164371814629418) (lf 918834386253217846) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9003002017000365523092) (lf 8191246158425383026700) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1810621) (lf 909828291610361904) (lf 1810621) (lf 1810621))) (node (node (lf 15100813471) (lf 109960491728968) (lf 15100813471) (lf 15100813471)) (node (lf 13624713411) (lf 1103478675124649996) (lf 13624713411) (lf 13624713411)) (node (lf 1008928926708908190) (lf 693636811892932630) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244321))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 155653) (lf 155653)) (node (lf 10805813393) (lf 954875280517398604) (lf 10805813393) (lf 10805813393)) (node (lf 14161633475) (lf 134699570364428) (lf 14161633475) (lf 14161633475)) (node (lf 53332287299617) (lf 7453223278585886048278) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 81000833945388945089052676) (lf 3178833) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90067113590792198824411146) (lf 8265042150715703230492) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107132035271) (lf 1103496269726875696) (lf 128107132035271) (lf 128107132035271)) (node (lf 57731273498697) (lf 855785094605422618) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14161191059) (lf 3416479) (lf 14161191059) (lf 14161191059)) (node (lf 16040452263) (lf 1116987273641361452) (lf 16040452263) (lf 16040452263)) (node (lf 14027448523) (lf 7453160222693544607756) (lf 14027448523) (lf 14027448523)) (node (lf 1657385143260282928) (lf 7231916400593078714404) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 8043618172539877081226) (lf 1116987274916986924) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 103916399648923) (lf 981884781036519478) (lf 103916399648923) (lf 103916399648923)) (node (lf 16577716423) (lf 5682272796012252938260) (lf 16577716423) (lf 16577716423)) (node (lf 210014640521278) (lf 7453367408067613327408) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 1204359) (lf 3522861) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 116557561495636) (lf 12013854883) (lf 12013854883)) (node (lf 112713432342661) (lf 909811794976522266) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153045214564843680) (lf 909828289865531414) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 253969) (lf 3440987) (lf 253969) (lf 253969)) (node (lf 26941055131685) (lf 837764092583575592) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893214411) (lf 1103492972534120516) (lf 13893214411) (lf 13893214411)) (node (lf 136904835915977) (lf 8560199061995336056858) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10537312389) (lf 819740903416971292) (lf 10537312389) (lf 10537312389)) (node (lf 12282388627) (lf 981879283478380588) (lf 12282388627) (lf 12282388627)) (node (lf 6510223439) (lf 7010483400919983849484) (lf 6510223439) (lf 6510223439)) (node (lf 1859795) (lf 936838888352776228) (lf 1859795) (lf 1859795))) (node (node (lf 88521223348365) (lf 123151745187851) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564735) (lf 9150566947541339553850) (lf 1564735) (lf 1564735)) (node (lf 1549304248956297288) (lf 7010483405318030360596) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3547567) (lf 909835988728627270) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 2483134469) (lf 2483134469)) (node (lf 94569074278532) (lf 1035951066443415563) (lf 94569074278532) (lf 94569074278532)) (node (lf 1468229558448218178) (lf 1103475378200330276) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 107598678076771388835266596) (lf 6272613645666841002010) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1302663) (lf 3424613) (lf 1302663) (lf 1302663)) (node (lf 95119232770189) (lf 100062269456424) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531386380) (lf 1103512764146368586) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 130857723052202) (lf 8560081971703559094304) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 100615985488019) (lf 102263909990440) (lf 100615985488019) (lf 100615985488019)) (node (lf 11437512784544503480342) (lf 102261292744756) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1008921229322190992) (lf 7453232280287582666764) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974903) (lf 101166210547750) (lf 974903) (lf 974903))) (node (node (lf 2080595991) (lf 981884783653765174) (lf 2080595991) (lf 2080595991)) (node (lf 12819341473) (lf 954875277900152908) (lf 12819341473) (lf 12819341473)) (node (lf 999920078253867162) (lf 7453277320681902964756) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244303) (lf 7674755366246876266558) (lf 3244303) (lf 3244303)))) (node (node (node (lf 145140367032324) (lf 3211591) (lf 145140367032324) (lf 145140367032324)) (node (lf 1035923583015338118) (lf 1116978477548240924) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4899528773) (lf 1103490771497566246) (lf 4899528773) (lf 4899528773)) (node (lf 135805324288199) (lf 6272640667264605274138) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5436088337) (lf 3391859) (lf 5436088337) (lf 5436088337)) (node (lf 4228259887) (lf 1008922871206674472) (lf 4228259887) (lf 4228259887)) (node (lf 130305886822541) (lf 828743704692031500) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927727) (lf 828753601907441700) (lf 7449927727) (lf 7449927727))) (node (node (lf 50031738740763) (lf 136348770959400) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651925142) (lf 126450683117620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1744981) (lf 936849886958714892) (lf 1744981) (lf 1744981)) (node (lf 1153058410180968632) (lf 7010555475006696325162) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 8191210140627843104918) (lf 102261292744715) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1153025970829459616) (lf 1117012562409193562) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 6510338139) (lf 8781559987581718446100) (lf 6510338139) (lf 6510338139)) (node (lf 3244315) (lf 8560226107782356140102) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 286731) (lf 3326247) (lf 286731) (lf 286731)) (node (lf 15100813457) (lf 112156897542155) (lf 15100813457) (lf 15100813457)) (node (lf 46734412128323) (lf 1103472078591655956) (lf 46734412128323) (lf 46734412128323)) (node (lf 1585320401054597152) (lf 7010510428015306260502) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 112710479126669) (lf 3342673) (lf 112710479126669) (lf 112710479126669)) (node (lf 10994520702000933650442) (lf 9150503880653881835548) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1044949476249747652) (lf 134703329247300) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7047274537) (lf 999900282681540634) (lf 7047274537) (lf 7047274537))) (node (node (lf 12013756563) (lf 3539325) (lf 12013756563) (lf 12013756563)) (node (lf 3288703017) (lf 837764095402262572) (lf 3288703017) (lf 3288703017)) (node (lf 13893198023) (lf 6493947545257412608012) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 8560081973902582349860) (lf 974899) (lf 974899))) (node (node (lf 15944730714125) (lf 102263909990452) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816351084699) (lf 9150593966940080570422) (lf 102816351084699) (lf 102816351084699)) (node (lf 135254830104774) (lf 6125012668180596998164) (lf 135254830104774) (lf 135254830104774)) (node (lf 2105569) (lf 8781541988576371720240) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1335435) (lf 3309873) (lf 1335435) (lf 1335435)) (node (lf 8338730055520019054755) (lf 1117009263874179083) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7822338331541218279556) (lf 1103472079396962336) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6913024067) (lf 7453340372176197894166) (lf 6913024067) (lf 6913024067))) (node (node (lf 385055) (lf 3162463) (lf 385055) (lf 385055)) (node (lf 59926403964965) (lf 1008900880973791272) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893198019) (lf 1103509465208782916) (lf 13893198019) (lf 13893198019)) (node (lf 136355080093896) (lf 6272631663363885400096) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 954848892909928580) (lf 981870490002604060) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1387172460461703204) (lf 1035922479141126188) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510223433) (lf 7674566187574735667212) (lf 6510223433) (lf 6510223433)) (node (lf 2007157) (lf 828755801064947750) (lf 2007157) (lf 2007157))) (node (node (lf 121506572181645) (lf 9328951348) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228309023) (lf 918844281857867848) (lf 4228309023) (lf 4228309023)) (node (lf 1558297154224275530) (lf 720657310145576980) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227913) (lf 1044943977549987910) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074117765) (lf 3522875) (lf 11074117765) (lf 11074117765)) (node (lf 56628003282983) (lf 126452897726564) (lf 56628003282983) (lf 56628003282983)) (node (lf 13490512067) (lf 1103489671851704356) (lf 13490512067) (lf 13490512067)) (node (lf 61029942616103) (lf 7305631313796454940698) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695903) (lf 3408231) (lf 1695903) (lf 1695903)) (node (lf 130304007577741) (lf 102261292744744) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301387) (lf 134705073340504) (lf 121510062301387) (lf 121510062301387)) (node (lf 893029) (lf 7453340377673756033056) (lf 893029) (lf 893029))) (node (node (lf 12416458903) (lf 116557292929064) (lf 12416458903) (lf 12416458903)) (node (lf 105015777091735) (lf 109957874253876) (lf 105015777091735) (lf 105015777091735)) (node (lf 6107603027) (lf 7453250294686092181516) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 7453340380972290916390) (lf 16712130743) (lf 16712130743))) (node (node (lf 6375596055) (lf 100062269456395) (lf 6375596055) (lf 6375596055)) (node (lf 12819243169) (lf 9150593979034708475980) (lf 12819243169) (lf 12819243169)) (node (lf 15101305051) (lf 101165002588180) (lf 15101305051) (lf 15101305051)) (node (lf 3178773) (lf 1044939574134636606) (lf 3178773) (lf 3178773)))) (node (node (node (lf 221195) (lf 3342663) (lf 221195) (lf 221195)) (node (lf 26940786663461) (lf 774704904525938716) (lf 26940786663461) (lf 26940786663461)) (node (lf 5973286983) (lf 1103509463195516966) (lf 5973286983) (lf 5973286983)) (node (lf 131407143526567) (lf 7453232287984164061210) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14026940557) (lf 3252619) (lf 14026940557) (lf 14026940557)) (node (lf 7449468971) (lf 119853479051304) (lf 7449468971) (lf 7449468971)) (node (lf 8707854109071898083468) (lf 7453151215494289850380) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911055) (lf 747687704002871332) (lf 16040911055) (lf 16040911055))) (node (node (lf 85232590957989897410068490) (lf 837764098019508268) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1515703) (lf 7822257256844736544822) (lf 1515703) (lf 1515703)) (node (lf 12544308434414017740820) (lf 7453340366678639755276) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105565) (lf 8560081977201117233194) (lf 2105565) (lf 2105565))) (node (node (lf 10625756950164884652048) (lf 1035930178205564986) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1597507) (lf 666609718516678668) (lf 1597507) (lf 1597507)) (node (lf 15101321435) (lf 5903651740395191353366) (lf 15101321435) (lf 15101321435)) (node (lf 3375389) (lf 8560226109981379395658) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548899) (lf 3244331) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 1117004866834595916) (lf 2617548835) (lf 2617548835)) (node (lf 55531042086981) (lf 1103489670777962516) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025113761) (lf 7305676347593705472022) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 112711552835717) (lf 3490133) (lf 112711552835717) (lf 112711552835717)) (node (lf 11611234467) (lf 9150566931048665137180) (lf 11611234467) (lf 11611234467)) (node (lf 50033081294923) (lf 134705074077790) (lf 50033081294923) (lf 50033081294923)) (node (lf 7047258153) (lf 8560145018799807512602) (lf 7047258153) (lf 7047258153))) (node (node (lf 46731190509587) (lf 3441023) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879686289) (lf 900814490185564204) (lf 11879686289) (lf 11879686289)) (node (lf 16040714439) (lf 7305604284502109274124) (lf 16040714439) (lf 16040714439)) (node (lf 13651122103079349665842) (lf 7453340379872779288612) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1279039888305635340) (lf 112155286732811) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 846779546229620890) (lf 9150485882748046737466) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 135254830006422) (lf 7010456383720266088468) (lf 135254830006422) (lf 135254830006422)) (node (lf 3227907) (lf 8560199074089963962416) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597603) (lf 3473717) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 119853479051275) (lf 55528357437477) (lf 55528357437477)) (node (lf 954875284611965060) (lf 1103490771094913056) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1859779) (lf 891795195497594902) (lf 1859779) (lf 1859779))) (node (node (lf 1187979) (lf 3318163) (lf 1187979) (lf 1187979)) (node (lf 11068262641749675245580) (lf 100059182432296) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1679437) (lf 134703462678598) (lf 1679437) (lf 1679437)) (node (lf 16040960171) (lf 6494001599448057430048) (lf 16040960171) (lf 16040960171))) (node (node (lf 152835740327954) (lf 1035913683047514123) (lf 152835740327954) (lf 152835740327954)) (node (lf 1499191) (lf 900819985864507444) (lf 1499191) (lf 1499191)) (node (lf 123709085573321) (lf 828752500785184780) (lf 123709085573321) (lf 123709085573321)) (node (lf 958517) (lf 7305703377987562766374) (lf 958517) (lf 958517))) (node (node (lf 8117414157133615939724) (lf 136347495333899) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325087) (lf 9150539933640156676168) (lf 12819325087) (lf 12819325087)) (node (lf 12765570287405265141786) (lf 828753600833699860) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178765) (lf 1071967774337515594) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221798021) (lf 3309887) (lf 13221798021) (lf 13221798021)) (node (lf 10847144907794660253730) (lf 136348770959460) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 15503794375) (lf 1103496268921569316) (lf 15503794375) (lf 15503794375)) (node (lf 108203214755541699262988326) (lf 6125057707475405668378) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 139277) (lf 3285391) (lf 139277) (lf 139277)) (node (lf 8707709976289488486564) (lf 1008916274136809512) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 1103512766159634536) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693613) (lf 8560181050895361425440) (lf 7315693613) (lf 7315693613))) (node (node (lf 101165808402580) (lf 123154631229480) (lf 101165808402580) (lf 101165808402580)) (node (lf 105015642841255) (lf 1008922871206674484) (lf 105015642841255) (lf 105015642841255)) (node (lf 14698586323) (lf 7305703363693911605260) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 891803991590617126) (lf 2039929) (lf 2039929))) (node (node (lf 12819112095) (lf 1116992771199516683) (lf 12819112095) (lf 12819112095)) (node (lf 12685090977) (lf 9150566961834990714964) (lf 12685090977) (lf 12685090977)) (node (lf 15101305045) (lf 7453367392674450538516) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 8560181070686570725444) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1269899) (lf 3293515) (lf 1269899) (lf 1269899)) (node (lf 3288670245) (lf 1116978477548339228) (lf 3288670245) (lf 3288670245)) (node (lf 57730333745221) (lf 1103490771766001706) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407143297191) (lf 828755800259641370) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 936845490254913676) (lf 3449251) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 11879702699) (lf 1117015860944044072) (lf 11879702699) (lf 11879702699)) (node (lf 6376005711) (lf 8559955859918876213260) (lf 6376005711) (lf 6376005711)) (node (lf 7449976913) (lf 7010528450110397169700) (lf 7449976913) (lf 7449976913))) (node (node (lf 120407060603027) (lf 981879286095626284) (lf 120407060603027) (lf 120407060603027)) (node (lf 1531963) (lf 8265042165009354391606) (lf 1531963) (lf 1531963)) (node (lf 1098999269653364932) (lf 7453376395475658784780) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007229) (lf 7453340383171314171946) (lf 2007229) (lf 2007229))) (node (node (lf 10805829789) (lf 918844284206678088) (lf 10805829789) (lf 10805829789)) (node (lf 6644359235) (lf 1103472078054785036) (lf 6644359235) (lf 6644359235)) (node (lf 15101321375) (lf 7010456384819777716246) (lf 15101321375) (lf 15101321375)) (lf 3522845)))) (node (node (node (node (lf 1204357) (lf 3391789) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 1008922873824018516) (lf 11476967587) (lf 11476967587)) (node (lf 112713432342723) (lf 1103473178237517846) (lf 112713432342723) (lf 112713432342723)) (node (lf 1153045214564942032) (lf 7305703369191469744150) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7527046280383705464964) (lf 3277145) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550791339) (lf 1035913683048103964) (lf 12550791339) (lf 12550791339)) (node (lf 12175256455500821782538) (lf 909831586185822270) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 8121032777) (lf 8560181047596826542106) (lf 8121032777) (lf 8121032777))) (node (node (lf 10182836931262867980292) (lf 9060024331) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3959857203) (lf 8265096202707324796972) (lf 3959857203) (lf 3959857203)) (node (lf 44535523156041) (lf 6051252709085342334988) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007219) (lf 891802892078989348) (lf 2007219) (lf 2007219))) (node (node (lf 88521223397517) (lf 116557561364532) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685107357) (lf 9150503897146556252218) (lf 12685107357) (lf 12685107357)) (node (lf 66526426865737) (lf 693635712381304852) (lf 66526426865737) (lf 66526426865737)) (node (lf 3350935) (lf 104465953390654) (lf 3350935) (lf 3350935)))) (node (node (node (lf 172037) (lf 3408183) (lf 172037) (lf 172037)) (node (lf 94569074278532) (lf 1117012563684425818) (lf 94569074278532) (lf 94569074278532)) (node (lf 56630151028807) (lf 134700912541728) (lf 56630151028807) (lf 56630151028807)) (node (lf 59930162274341) (lf 8781559988681230073878) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1695889) (lf 3490145) (lf 1695889) (lf 1695889)) (node (lf 11068532859376786243596) (lf 6711312424) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 59928551710733) (lf 936859781019861066) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040681643) (lf 8560036935707285307424) (lf 16040681643) (lf 16040681643))) (node (node (lf 1237139) (lf 94567328481320) (lf 1237139) (lf 1237139)) (node (lf 11437260579116744491030) (lf 1116992771199516724) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123709085524113) (lf 8560027917512914272268) (lf 123709085524113) (lf 123709085524113)) (node (lf 991351) (lf 882806693175001126) (lf 991351) (lf 991351))) (node (node (lf 2214846491) (lf 900819990360948790) (lf 2214846491) (lf 2214846491)) (node (lf 105015911309471) (lf 9150593976835685220424) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610245066907) (lf 8560036929110215540756) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293453) (lf 130854232637528) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4899282961) (lf 3178821) (lf 4899282961) (lf 4899282961)) (node (lf 127005338427555) (lf 774704900767809564) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486430125394151096454) (lf 1103512761596231716) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608643239) (lf 7305649328194964455450) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 270353) (lf 3457393) (lf 270353) (lf 270353)) (node (lf 8707709976289488437388) (lf 954875276826345512) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724033677) (lf 6051198665889813790732) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906480301) (lf 1044923081460219936) (lf 15906480301) (lf 15906480301))) (node (node (lf 1269787) (lf 126450682626059) (lf 1269787) (lf 1269787)) (node (lf 135802505322663) (lf 1117012562409111604) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728707) (lf 8560081960708442816524) (lf 1728707) (lf 1728707)) (node (lf 1693419988130267224) (lf 8191264187117543702566) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14966579355) (lf 954865384644313146) (lf 14966579355) (lf 14966579355)) (node (lf 17248493729) (lf 1035944469373681748) (lf 17248493729) (lf 17248493729)) (node (lf 14832803997) (lf 891794095985967124) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 999906875724726340) (lf 3293463) (lf 3293463)))) (node (node (node (lf 42334217707533) (lf 3440973) (lf 42334217707533) (lf 42334217707533)) (node (lf 10920940892388331929636) (lf 819740900799725596) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7047094345) (lf 1103489672657010736) (lf 7047094345) (lf 7047094345)) (node (lf 9076870067985174806694) (lf 7305703371390492999706) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 819749693805723692) (lf 11745452199) (lf 11745452199)) (node (lf 7449731147) (lf 6124994649384040972300) (lf 7449731147) (lf 7449731147)) (node (lf 7315529777) (lf 765702102512386084) (lf 7315529777) (lf 7315529777))) (node (node (lf 6862900449933387776138) (lf 94567328940076) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1414164371814629402) (lf 9150503894947532996662) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1098999269653250196) (lf 909804096448970764) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1153055660864929980) (lf 101166881636400) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 15100813471) (lf 1035937874518523976) (lf 15100813471) (lf 15100813471)) (node (lf 14161584323) (lf 1103490769752735756) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 8559982887014198624278) (lf 1843297) (lf 1843297)) (lf 3277089))))) (node (node (node (node (node (lf 286725) (lf 3227943) (lf 286725) (lf 286725)) (node (lf 123705863938193) (lf 981896878281670732) (lf 123705863938193) (lf 123705863938193)) (node (lf 8338874188302428700867) (lf 1103509461450686476) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457315920) (lf 738672808166719510) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 81000834017446539126980612) (lf 3211601) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10994466657705893576714) (lf 900805694092541980) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 128107132035269) (lf 134701986283568) (lf 128107132035269) (lf 128107132035269)) (node (lf 57731273498665) (lf 891813891624452122) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10403111059) (lf 3441021) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 7822239236948668891180) (lf 16040583343) (lf 16040583343)) (node (lf 14027448519) (lf 6051225687487578062860) (lf 14027448519) (lf 14027448519)) (node (lf 1657384043480219696) (lf 7305703376888051138596) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1286173) (lf 100064618266676) (lf 1286173) (lf 1286173)) (node (lf 105015911276715) (lf 9150566945342316298294) (lf 105015911276715) (lf 105015911276715)) (node (lf 14966907031) (lf 5903633724897170210836) (lf 14966907031) (lf 14966907031)) (node (lf 210014103650366) (lf 7453376415266868084784) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 1335431) (lf 3178801) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 1035944471588290644) (lf 15235080355) (lf 15235080355)) (node (lf 117111478853765) (lf 1103492969715548186) (lf 117111478853765) (lf 117111478853765)) (node (lf 1153045214430625952) (lf 101165136805910) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 385041) (lf 3473755) (lf 385041) (lf 385041)) (node (lf 26941055131661) (lf 900814488306286632) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410282221763) (lf 1103496271069052996) (lf 120410282221763) (lf 120410282221763)) (node (lf 136355080093896) (lf 8781559990880253329434) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 14295474325) (lf 837755301926486044) (lf 14295474325) (lf 14295474325)) (node (lf 12550824099) (lf 9150566939844758159404) (lf 12550824099) (lf 12550824099)) (node (lf 53331750395977) (lf 7231844329804901122060) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859763) (lf 8560226089090658467876) (lf 1859763) (lf 1859763))) (node (node (lf 103914654638221) (lf 123154631229492) (lf 103914654638221) (lf 103914654638221)) (node (lf 4228341815) (lf 1008908577824047162) (lf 4228341815) (lf 4228341815)) (node (lf 1794139) (lf 7231844334202947633172) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 936857586492899398) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630618117) (lf 3440955) (lf 4630618117) (lf 4630618117)) (node (lf 11544076420) (lf 1117015861950873696) (lf 11544076420) (lf 11544076420)) (node (lf 1468229558850879559) (lf 1103478676735262756) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 107598678076773038304034852) (lf 828750302701420570) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1433735) (lf 3457381) (lf 1433735) (lf 1433735)) (node (lf 103915728511141) (lf 1116992771199516712) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124496039062568972) (lf 1103503968455868496) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 129757540335786) (lf 855785095008075808) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 12282159251) (lf 109960223064104) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091763) (lf 1116994970222805044) (lf 105015777091763) (lf 105015777091763)) (node (lf 1008921229322158224) (lf 8560036924712169029644) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986798647) (lf 999900283486847014) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228112411) (lf 1008906381149601846) (lf 4228112411) (lf 4228112411)) (node (lf 12819308721) (lf 9150539935839179931724) (lf 12819308721) (lf 12819308721)) (node (lf 999920078253801626) (lf 8560081965106489327636) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260687) (lf 909831584239665214) (lf 3260687) (lf 3260687)))) (node (node (node (lf 145140367032336) (lf 3227975) (lf 145140367032336) (lf 145140367032336)) (node (lf 1035927981061849222) (lf 774704901304713244) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852103) (lf 1103492970520854566) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805324288167) (lf 6494001596149522546714) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 5436219409) (lf 3424627) (lf 5436219409) (lf 5436219409)) (node (lf 7449485359) (lf 116554944118824) (lf 7449485359) (lf 7449485359)) (node (lf 8707854109071898132676) (lf 7010429357724455305228) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909391) (lf 7231871364596804927524) (lf 909391) (lf 909391))) (node (node (lf 50031738707987) (lf 94561490010123) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076626847213796245654) (lf 136347495727156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48933972254741) (lf 101164465717260) (lf 48933972254741) (lf 48933972254741)) (node (lf 25502318700) (lf 7305703380186586021930) (lf 25502318700) (lf 25502318700))) (node (node (lf 1318945) (lf 102263910334522) (lf 1318945) (lf 1318945)) (node (lf 1153025970829394080) (lf 1035951066443448416) (lf 1153025970829394080) (lf 1153025970829394080)) (node (lf 6510338127) (lf 8560226080294565445652) (lf 6510338127) (lf 6510338127)) (node (lf 3277083) (lf 999907975236354118) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548875) (lf 3457321) (lf 548875) (lf 548875)) (node (lf 1843361) (lf 112159514984524) (lf 1843361) (lf 1843361)) (node (lf 46734412161093) (lf 1103473178103300116) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025212113) (lf 7305658333195195957270) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 112711552868493) (lf 3375445) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816082665643) (lf 954848889621086236) (lf 102816082665643) (lf 102816082665643)) (node (lf 127556839325892) (lf 134703463465030) (lf 127556839325892) (lf 127556839325892)) (node (lf 66527500754985) (lf 1044936278955327514) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14161240211) (lf 3359103) (lf 14161240211) (lf 14161240211)) (node (lf 3288670225) (lf 9150422824656682041388) (lf 3288670225) (lf 3288670225)) (node (lf 14966972619) (lf 828747003226963980) (lf 14966972619) (lf 14966972619)) (node (lf 811091) (lf 909828290805055524) (lf 811091) (lf 811091))) (node (node (lf 18143888187405) (lf 109960223064116) (lf 18143888187405) (lf 18143888187405)) (node (lf 855787295844221098) (lf 1035927976699265078) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122059885166742) (lf 6272586620770541846548) (lf 122059885166742) (lf 122059885166742)) (node (lf 3162371) (lf 7674755358550294872112) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3375413) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 1117009265149542484) (lf 1351717) (lf 1351717)) (node (lf 918844288368394372) (lf 1103473178908606496) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892579) (lf 8560145016600784257046) (lf 1892579) (lf 1892579))) (node (node (lf 647199) (lf 3211615) (lf 647199) (lf 647199)) (node (lf 59926403964941) (lf 94564711235624) (lf 59926403964941) (lf 59926403964941)) (node (lf 14698537163) (lf 1103512763743715396) (lf 14698537163) (lf 14698537163)) (node (lf 16644907208) (lf 828752502127362080) (lf 16644907208) (lf 16644907208))) (node (node (lf 1237015) (lf 1008892087766876188) (lf 1237015) (lf 1237015)) (node (lf 1387172460461703188) (lf 1116987273641754668) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 101553310987325458780586000) (lf 720652912099065868) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 991349) (lf 7010528451209908797478) (lf 991349) (lf 991349))) (node (node (lf 6936696433977169445004) (lf 126452897726516) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11732412989545260630046) (lf 9150503904843137646664) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1558297154224275482) (lf 7453223277486374420500) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260681) (lf 936859785516154954) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221601413) (lf 3162431) (lf 13221601413) (lf 13221601413)) (node (lf 56628540153895) (lf 126450683117579) (lf 56628540153895) (lf 56628540153895)) (node (lf 127007083520195) (lf 1103490771363348516) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731273252903) (lf 7453205266386399789082) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695919) (lf 3424615) (lf 1695919) (lf 1695919)) (node (lf 103915460010125) (lf 1116994970222805032) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323595) (lf 134705744511064) (lf 130306155323595) (lf 130306155323595)) (node (lf 893005) (lf 7453367399271520305184) (lf 893005) (lf 893005))) (node (node (lf 12416458901) (lf 116557561364520) (lf 12416458901) (lf 12416458901)) (node (lf 135802505339063) (lf 1117002666804314164) (lf 135802505339063) (lf 135802505339063)) (node (lf 5704933443) (lf 765688908372852748) (lf 5704933443) (lf 5704933443)) (node (lf 2023655) (lf 7453367402570055188518) (lf 2023655) (lf 2023655))) (node (node (lf 6375858207) (lf 100064887078966) (lf 6375858207) (lf 6375858207)) (node (lf 17248542897) (lf 1035940071327170636) (lf 17248542897) (lf 17248542897)) (node (lf 14832853205) (lf 7305766418486741418004) (lf 14832853205) (lf 14832853205)) (node (lf 3195157) (lf 7674737355146901635140) (lf 3195157) (lf 3195157)))) (node (node (node (lf 352267) (lf 3162443) (lf 352267) (lf 352267)) (node (lf 2751782949) (lf 9150359765465805717532) (lf 2751782949) (lf 2751782949)) (node (lf 7047028807) (lf 1103512761730449446) (lf 7047028807) (lf 7047028807)) (node (lf 127008828350631) (lf 747682206444732442) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 11879587985) (lf 3375481) (lf 11879587985) (lf 11879587985)) (node (lf 4228243495) (lf 1117012562409111592) (lf 4228243495) (lf 4228243495)) (node (lf 1695823) (lf 7674512144379207122956) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 8560036937906308562980) (lf 16040911023) (lf 16040911023))) (node (node (lf 102815008792731) (lf 918828887084204043) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622839) (lf 837769592960401462) (lf 16711622839) (lf 16711622839)) (node (lf 12544308436063486509076) (lf 855760900920426508) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2105533) (lf 909828291207708714) (lf 2105533) (lf 2105533))) (node (node (lf 1297089471455674384) (lf 1116994971229945914) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 4765294659) (lf 1103463281961631756) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195727) (lf 6051225692985136201750) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391773) (lf 1044949469739286608) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 9518817198302440800260) (lf 3260715) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 2885984291) (lf 1117004865827602443) (lf 2885984291) (lf 2885984291)) (node (lf 97926090784102505085681668) (lf 1103490770289606676) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 141302345490593) (lf 7453250300183650320406) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 112711552966797) (lf 3539285) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550774955) (lf 1008892085149630492) (lf 12550774955) (lf 12550774955)) (node (lf 50032947060803) (lf 134705745166440) (lf 50032947060803) (lf 50032947060803)) (node (lf 66527500738633) (lf 7453367395972985421850) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 46731190509573) (lf 3473791) (lf 46731190509573) (lf 46731190509573)) (node (lf 97318457409680) (lf 9150485875051465343020) (lf 97318457409680) (lf 97318457409680)) (node (lf 16040845519) (lf 7453178237092054122508) (lf 16040845519) (lf 16040845519)) (node (lf 2023669) (lf 7453367401470543560740) (lf 2023669) (lf 2023669))) (node (node (lf 1279038238836817932) (lf 112159514787892) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 855786745484361882) (lf 7822338323837052616762) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1108007568218308758) (lf 7231817312605183361044) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3252619) (lf 8781560002974881234992) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 3506485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894308389) (lf 119856096378970) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 909815093511405600) (lf 1630279) (lf 1630279)) (node (lf 1859747) (lf 8560181045397803286550) (lf 1859747) (lf 1859747))) (node (node (lf 1187975) (lf 3342687) (lf 1187975) (lf 1187975)) (node (lf 11068532859376786292772) (lf 112155286732840) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535388921925) (lf 1103503967784779846) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906463915) (lf 828753601639006240) (lf 15906463915) (lf 15906463915))) (node (node (lf 152835740385303) (lf 1116978478555529244) (lf 152835740385303) (lf 152835740385303)) (node (lf 30239992635415) (lf 954863182198259764) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709085556937) (lf 7010501415318493364236) (lf 123709085556937) (lf 123709085556937)) (node (lf 2040053) (lf 7453277330577507614758) (lf 2040053) (lf 2040053))) (node (node (lf 8117414155484147122316) (lf 136348770959412) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292335) (lf 981894676641169480) (lf 12819292335) (lf 12819292335)) (node (lf 122610379350219) (lf 7010510426915794632724) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195149) (lf 114361558040656) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1237127) (lf 3350935) (lf 1237127) (lf 1237127)) (node (lf 10847144912192706764834) (lf 1117019160485757030) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 13893165251) (lf 134701180977188) (lf 13893165251) (lf 13893165251)) (node (lf 108203214782563847118569510) (lf 6272631660065350516762) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 2214731789) (lf 3375473) (lf 2214731789) (lf 2214731789)) (node (lf 8707655931444491223180) (lf 109957874253864) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871693) (lf 5534689831825006821388) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315497005) (lf 7674755349754201849888) (lf 7315497005) (lf 7315497005))) (node (node (lf 12349259924) (lf 9060515880) (lf 12349259924) (lf 12349259924)) (node (lf 105015642841239) (lf 116554944118836) (lf 105015642841239) (lf 105015642841239)) (node (lf 14295916739) (lf 7453277316283856453644) (lf 14295916739) (lf 14295916739)) (node (lf 13872496543863466164312) (lf 8560181054193896308774) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14966595743) (lf 1116992772475125814) (lf 14966595743) (lf 14966595743)) (node (lf 12685025441) (lf 1008922871475208276) (lf 12685025441) (lf 12685025441)) (node (lf 15101305037) (lf 7674728321559367811092) (lf 15101305037) (lf 15101305037)) (node (lf 3211543) (lf 909834882774548548) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1400971) (lf 3342667) (lf 1400971) (lf 1400971)) (node (lf 57727649128485) (lf 6863008536317934354460) (lf 57727649128485) (lf 57727649128485)) (node (lf 5973286981) (lf 1103492970789290026) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266394310) (lf 7010528444612839030810) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1204243) (lf 3473785) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 126450683117608) (lf 11879702695) (lf 11879702695)) (node (lf 7449747535) (lf 8781316788803793485836) (lf 7449747535) (lf 7449747535)) (node (lf 7449944145) (lf 7231889378995314442276) (lf 7449944145) (lf 7449944145))) (node (node (lf 120409073885339) (lf 1008900880973791243) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576050203) (lf 900819987743703094) (lf 34638576050203) (lf 34638576050203)) (node (lf 1098999269653364884) (lf 7674737324360576057356) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1941725) (lf 7674755355251759988778) (lf 1941725) (lf 1941725))) (node (node (lf 123705863954589) (lf 1008916274136809483) (lf 123705863954589) (lf 123705863954589)) (node (lf 97322144410151951708749891) (lf 1103473177566429196) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 14967070927) (lf 7305604289999667413014) (lf 14967070927) (lf 14967070927)) (lf 3178785)))) (node (node (node (node (lf 1335429) (lf 3440941) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 1008922871206674443) (lf 12013838499) (lf 12013838499)) (node (lf 117111478853827) (lf 1103478675795738646) (lf 117111478853827) (lf 117111478853827)) (node (lf 1013431976714698912) (lf 7453277321781414592534) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 7527046286980976582794) (lf 3342681) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550758563) (lf 1116978477548732444) (lf 12550758563) (lf 12550758563)) (node (lf 12175256455500754599946) (lf 1103492972131467326) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121032745) (lf 7674755346455666966554) (lf 8121032745) (lf 8121032745))) (node (node (lf 10182981046450943836164) (lf 85771235426332) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959873587) (lf 954857685714108460) (lf 3959873587) (lf 3959873587)) (node (lf 53331750412365) (lf 6125039685380314759180) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023651) (lf 8560181053094384680996) (lf 2023651) (lf 2023651))) (node (node (lf 103914654638235) (lf 119852807651339) (lf 103914654638235) (lf 103914654638235)) (node (lf 1548461) (lf 954865382295502906) (lf 1548461) (lf 1548461)) (node (lf 66526963769417) (lf 6125039689778361270292) (lf 66526963769417) (lf 66526963769417)) (node (lf 3416479) (lf 909834889216999492) (lf 3416479) (lf 3416479)))) (node (node (node (lf 303109) (lf 3424567) (lf 303109) (lf 303109)) (node (lf 11544076450) (lf 123154362826848) (lf 11544076450) (lf 11544076450)) (node (lf 56630151012419) (lf 1103503965234642976) (lf 56630151012419) (lf 56630151012419)) (node (lf 107598678076773038304280644) (lf 1044917583902081046) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1302667) (lf 3514795) (lf 1302667) (lf 1302667)) (node (lf 97318390292645) (lf 136347495333928) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 1103496271471706186) (lf 44535388872717) (lf 44535388872717)) (node (lf 15235375275) (lf 8781397864592202580000) (lf 15235375275) (lf 15235375275))) (node (node (lf 12282224791) (lf 3489988619) (lf 12282224791) (lf 12282224791)) (node (lf 11437512784544503578662) (lf 900822184887795764) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008921229322191048) (lf 6494001588452941152268) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121147495) (lf 891813892429758502) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214846487) (lf 918834388602028086) (lf 2214846487) (lf 2214846487)) (node (lf 860289795624386718) (lf 1035937872303915080) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 122610245001371) (lf 7010528441314304147476) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326221) (lf 7453367415764194721854) (lf 3326221) (lf 3326221)))) (node (node (node (lf 145138219352068) (lf 3195205) (lf 145138219352068) (lf 145138219352068)) (node (lf 127005875298467) (lf 85765396955164) (lf 127005875298467) (lf 127005875298467)) (node (lf 1646665) (lf 1103478676869480486) (lf 1646665) (lf 1646665)) (node (lf 135805726957799) (lf 7453223280784909303834) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 401425) (lf 3482023) (lf 401425) (lf 401425)) (node (lf 1433647) (lf 1008918473160097832) (lf 1433647) (lf 1433647)) (node (lf 121510062301325) (lf 6124985642184786214924) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 8560289137286418513952) (lf 1957999) (lf 1957999))) (node (node (lf 32437673631771) (lf 126453166161960) (lf 32437673631771) (lf 32437673631771)) (node (lf 135802505322647) (lf 123152013983796) (lf 135802505322647) (lf 135802505322647)) (node (lf 1728659) (lf 855785093665898508) (lf 1728659) (lf 1728659)) (node (lf 1153058410315284712) (lf 8560199068592405823526) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12819095703) (lf 954865384912748602) (lf 12819095703) (lf 12819095703)) (node (lf 17248428193) (lf 1117009263874310228) (lf 17248428193) (lf 17248428193)) (node (lf 14832738461) (lf 8191246162823429537812) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 1044942872669519940) (lf 3326231) (lf 3326231)))) (node (node (node (lf 42334217674757) (lf 3457357) (lf 42334217674757) (lf 42334217674757)) (node (lf 1400875) (lf 9150404801462079504412) (lf 1400875) (lf 1400875)) (node (lf 7047159881) (lf 1103490772168654896) (lf 7047159881) (lf 7047159881)) (node (lf 1908841) (lf 7453277323980437848090) (lf 1908841) (lf 1908841))) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 954857684640104492) (lf 12819226795) (lf 12819226795)) (node (lf 6375989319) (lf 6272568601973985820684) (lf 6375989319) (lf 6375989319)) (node (lf 7047094321) (lf 8560054952304818077732) (lf 7047094321) (lf 7047094321))) (node (node (lf 8043492070650799079562) (lf 1035922479140667403) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1414162721943142426) (lf 8265096208204882935862) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14967005383) (lf 8560199054298754662412) (lf 14967005383) (lf 14967005383)) (node (lf 7449862207) (lf 1044936280431722544) (lf 7449862207) (lf 7449862207))) (node (node (lf 10805813393) (lf 1035937872303685643) (lf 10805813393) (lf 10805813393)) (node (lf 15235326147) (lf 909804098395127820) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018385) (lf 7453205264187376533526) (lf 53332690018385) (lf 53332690018385)) (lf 3326241))))) (node (node (node (node (node (lf 548869) (lf 3260711) (lf 548869) (lf 548869)) (node (lf 15100813469) (lf 1008918476045942860) (lf 15100813469) (lf 15100813469)) (node (lf 1613893) (lf 1103512759985618956) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315872) (lf 8560027923010472411158) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 95117487743109) (lf 3244369) (lf 95117487743109) (lf 95117487743109)) (node (lf 10994520702001000833034) (lf 9150485866255372320796) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1044949476249747652) (lf 1103509463866605616) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8121032807) (lf 909828290133966874) (lf 8121032807) (lf 8121032807))) (node (node (lf 12013723795) (lf 3473789) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 819749696892747820) (lf 1450033) (lf 1450033)) (node (lf 14966989007) (lf 6125012663782550487052) (lf 14966989007) (lf 14966989007)) (node (lf 974947) (lf 7453277329477995986980) (lf 974947) (lf 974947))) (node (node (lf 18143888236565) (lf 100064886702132) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276699) (lf 1008906378800791606) (lf 105015911276699) (lf 105015911276699)) (node (lf 16577716375) (lf 7453160227091591118868) (lf 16577716375) (lf 16577716375)) (node (lf 17249018081) (lf 7674737344151785357360) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597575) (lf 3211569) (lf 1597575) (lf 1597575)) (node (lf 12013887651) (lf 1035944469373550603) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289221) (lf 1103496268250480666) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859683) (lf 999900282413105174) (lf 1859683) (lf 1859683))) (node (node (lf 647185) (lf 3490139) (lf 647185) (lf 647185)) (node (lf 59926672416811) (lf 918828887084204072) (lf 59926672416811) (lf 59926672416811)) (node (lf 13758980291) (lf 134703328460868) (lf 13758980291) (lf 13758980291)) (node (lf 16644907238) (lf 8560226083593100328986) (lf 16644907238) (lf 16644907238))) (node (node (lf 14295408773) (lf 918820095219302428) (lf 14295408773) (lf 14295408773)) (node (lf 12550824083) (lf 1008900881242652716) (lf 12550824083) (lf 12550824083)) (node (lf 5436448841) (lf 7305631306099873546252) (lf 5436448841) (lf 5436448841)) (node (lf 1728691) (lf 1044925280483475492) (lf 1728691) (lf 1728691))) (node (node (lf 121506840682637) (lf 9060515892) (lf 121506840682637) (lf 121506840682637)) (node (lf 4228341791) (lf 1035930175722520634) (lf 4228341791) (lf 4228341791)) (node (lf 52232909840411) (lf 7453205263087864905748) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 108863999901766) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630683653) (lf 3473723) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 1117015860944044043) (lf 1368103) (lf 1368103)) (node (lf 1468229558850871362) (lf 134702523777060) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 1892455) (lf 7010483408616565243930) (lf 1892455) (lf 1892455))) (node (node (lf 1695879) (lf 3506533) (lf 1695879) (lf 1695879)) (node (lf 97318390243469) (lf 900822184887795752) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124497688531337228) (lf 1103509466014089296) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 130857051963562) (lf 909828290536620064) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10805764245) (lf 109960491499560) (lf 10805764245) (lf 10805764245)) (node (lf 101717107957927) (lf 954873077803057204) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008921229187940496) (lf 828755799320117260) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16712130791) (lf 1044936279760633894) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375596059) (lf 1008906381418037302) (lf 6375596059) (lf 6375596059)) (node (lf 12819308705) (lf 981896875664425036) (lf 12819308705) (lf 12819308705)) (node (lf 990912328639266970) (lf 855785094202769428) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293455) (lf 8191264200311683235902) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1138699) (lf 3260743) (lf 1138699) (lf 1138699)) (node (lf 1035927981531652230) (lf 7822194192156302082076) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436416071) (lf 1103496269055787046) (lf 5436416071) (lf 5436416071)) (node (lf 128108608413863) (lf 828753601236353050) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10805715085) (lf 3473779) (lf 10805715085) (lf 10805715085)) (node (lf 3154468903) (lf 1035944469373550632) (lf 3154468903) (lf 3154468903)) (node (lf 8707854109071898132620) (lf 7231790286609372577804) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909359) (lf 7305658340891777351716) (lf 909359) (lf 909359))) (node (node (lf 85231410240267290920763402) (lf 94567328546860) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653869361651826838) (lf 1117019159478976564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544308436063486623812) (lf 1044936278015803404) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2105589) (lf 7453277332776530870314) (lf 2105589) (lf 2105589))) (node (node (lf 1297054836638056464) (lf 1035930177937129530) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1153025970560958624) (lf 1117015860944076896) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 6376087631) (lf 999880487445659668) (lf 6376087631) (lf 6376087631)) (node (lf 3293467) (lf 1044943972181147718) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 286739) (lf 3162411) (lf 286739) (lf 286739)) (node (lf 15100813457) (lf 1035940073541779532) (lf 15100813457) (lf 15100813457)) (node (lf 55530505183301) (lf 1103475377126588436) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025212065) (lf 7453232285785140805654) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 95118293049477) (lf 3391829) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745468587) (lf 9150539909450900865052) (lf 11745468587) (lf 11745468587)) (node (lf 127557309112518) (lf 111063023394890) (lf 127557309112518) (lf 127557309112518)) (node (lf 8121032805) (lf 7453340374375221149722) (lf 8121032805) (lf 8121032805))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215841098488869093392) (lf 7822320301741961707564) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16040714443) (lf 7010456379322219577356) (lf 16040714443) (lf 16040714443)) (node (lf 811059) (lf 1044936279626416164) (lf 811059) (lf 811059))) (node (node (lf 10477894764999764770828) (lf 109955995041803) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 855787295844221082) (lf 1116992771199893558) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 135254830104726) (lf 6493947549655459119124) (lf 135254830104726) (lf 135254830104726)) (node (lf 3187075) (lf 909823887658270768) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3391797) (lf 1335443) (lf 1335443)) (node (lf 29139809902627) (lf 1008926169741606923) (lf 29139809902627) (lf 29139809902627)) (node (lf 954873085387358340) (lf 1103478676466827296) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15504007363) (lf 7453367393773962166294) (lf 15504007363) (lf 15504007363))) (node (node (lf 647215) (lf 3244383) (lf 647215) (lf 647215)) (node (lf 26941055082509) (lf 1035922479140667432) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504387) (lf 1103492972668338246) (lf 14698504387) (lf 14698504387)) (node (lf 16040960227) (lf 7453223284083444187168) (lf 16040960227) (lf 16040960227))) (node (node (lf 1252030385236402194) (lf 85768618082315) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 11363716796102272647188) (lf 9150620983040286703660) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 114912858317001) (lf 6272631652368769122316) (lf 114912858317001) (lf 114912858317001)) (node (lf 958565) (lf 7453250308979743342630) (lf 958565) (lf 958565))) (node (node (lf 8117288054694580748428) (lf 126450682724363) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819325111) (lf 8265096218100487585864) (lf 12819325111) (lf 12819325111)) (node (lf 1558297154224209946) (lf 7674584206371291693076) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293449) (lf 111063023157322) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3244351) (lf 11074183301) (lf 11074183301)) (node (lf 56628540203047) (lf 136348502524004) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893181639) (lf 909817292534661156) (lf 13893181639) (lf 13893181639)) (node (lf 61029808136231) (lf 7674566195271317061658) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7600842271574581133446) (lf 3457383) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130303739076749) (lf 918844280247222312) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 134706147213400) (lf 114912724082829) (lf 114912724082829)) (node (lf 892973) (lf 7453376406470775062560) (lf 892973) (lf 892973))) (node (node (lf 101165808402580) (lf 119856096297000) (lf 101165808402580) (lf 101165808402580)) (node (lf 101717107859607) (lf 112156897542196) (lf 101717107859607) (lf 101717107859607)) (node (lf 6107586627) (lf 8560054939110678544396) (lf 6107586627) (lf 6107586627)) (node (lf 16577781943) (lf 7453376409769309945894) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805829787) (lf 1035927978913873974) (lf 10805829787) (lf 10805829787)) (node (lf 17248542881) (lf 1117004865827799116) (lf 17248542881) (lf 17248542881)) (node (lf 14832853197) (lf 7453340371076686266388) (lf 14832853197) (lf 14832853197)) (node (lf 3227925) (lf 891820484265033796) (lf 3227925) (lf 3227925)))) (node (node (node (lf 614411) (lf 3195211) (lf 614411) (lf 614411)) (node (lf 3288670247) (lf 1008892084880834588) (lf 3288670247) (lf 3288670247)) (node (lf 48933703852101) (lf 1103478677137915946) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805726941383) (lf 8560036932408750424090) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14027071633) (lf 3408249) (lf 14027071633) (lf 14027071633)) (node (lf 7449468967) (lf 123152013983784) (lf 7449468967) (lf 7449468967)) (node (lf 5436465227) (lf 666609716570521612) (lf 5436465227) (lf 5436465227)) (node (lf 131407076245678) (lf 6494019616045590200356) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 120407194837147) (lf 918828891312324652) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622839) (lf 9150422830154240180278) (lf 16711622839) (lf 16711622839)) (node (lf 117112149942421) (lf 7453367388276404027404) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007277) (lf 101166478983210) (lf 2007277) (lf 2007277))) (node (node (lf 1297089471455658000) (lf 1116994970222805003) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 5033730115) (lf 1103466580496564236) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195679) (lf 6272586621870053474326) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440925) (lf 8560289163674697580624) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 1117004867103031372) (lf 2886000675) (lf 2886000675)) (node (lf 97926681079912863791333380) (lf 1103492969312894996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890896033) (lf 765694405930991638) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 6346382602072256233604) (lf 3178841) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 102816082649251) (lf 8486511165991677591580) (lf 102816082649251) (lf 102816082649251)) (node (lf 99739700883462732043010058) (lf 134706147819630) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500738601) (lf 7453376403172240179226) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 46732801187861) (lf 3506559) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 918828888695078956) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297862) (lf 7674539165976971395084) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007267) (lf 7453376408669798318116) (lf 2007267) (lf 2007267))) (node (node (lf 1279039888305586188) (lf 116557292929076) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1548475) (lf 8265060181606887161914) (lf 1548475) (lf 1548475)) (node (lf 53332287332425) (lf 7453178241490100633620) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260675) (lf 1044931877553242160) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3522869) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 1035947767908483083) (lf 55528894341157) (lf 55528894341157)) (node (lf 43435608825923) (lf 1103492970118201376) (lf 43435608825923) (lf 43435608825923)) (node (lf 59930162520101) (lf 7674755344256643710998) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 1302673) (lf 3408225) (lf 1302673) (lf 1302673)) (node (lf 90673421184014633310388236) (lf 116553870114856) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535388921869) (lf 1103509465343000646) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040878283) (lf 7453232291282698944544) (lf 16040878283) (lf 16040878283))) (node (node (lf 1252030385236402194) (lf 1116978477548142603) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 34638307581975) (lf 1008906378532012084) (lf 34638307581975) (lf 34638307581975)) (node (lf 114912724066449) (lf 7453223273088327909388) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007253) (lf 8560081975002093977638) (lf 2007253) (lf 2007253))) (node (node (lf 8117414157133615890572) (lf 837769595577647158) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819292319) (lf 9150566955237920948296) (lf 12819292319) (lf 12819292319)) (node (lf 122610379350171) (lf 7453232284685629177876) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244301) (lf 122058139484248) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1368199) (lf 3547567) (lf 1368199) (lf 1368199)) (node (lf 10847144912193109426215) (lf 1117019159478976523) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 15503777987) (lf 1103503965503078436) (lf 15503777987) (lf 15503777987)) (node (lf 131407277777123) (lf 6493992588950267789338) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 3288473613) (lf 3408241) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488486540) (lf 1035937872303685672) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510062301381) (lf 5682263784414951669772) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941709) (lf 909815091565248544) (lf 1941709) (lf 1941709))) (node (node (lf 12349341846) (lf 6711214091) (lf 12349341846) (lf 12349341846)) (node (lf 100617327796375) (lf 1117009263874179124) (lf 100617327796375) (lf 100617327796375)) (node (lf 14295916691) (lf 7674638245168773726220) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583272) (lf 7674755353052736733222) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10671579287) (lf 900822189384204346) (lf 10671579287) (lf 10671579287)) (node (lf 12416589985) (lf 8486511196778003169364) (lf 12416589985) (lf 12416589985)) (node (lf 15101304989) (lf 7453376399873705295892) (lf 15101304989) (lf 15101304989)) (node (lf 3227927) (lf 936856480538820676) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1663115) (lf 3375437) (lf 1663115) (lf 1663115)) (node (lf 7046766629) (lf 7379517370382741323804) (lf 7046766629) (lf 7046766629)) (node (lf 7047028805) (lf 1103509463463952426) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394278) (lf 7453250302382673575962) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1543675923) (lf 3506553) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 136347495727144) (lf 12819243183) (lf 12819243183)) (node (lf 5302214727) (lf 5682272791614206427148) (lf 5302214727) (lf 5302214727)) (node (lf 7449944113) (lf 7305676355290286866468) (lf 7449944113) (lf 7449944113))) (node (node (lf 120409073901723) (lf 1008900883859898412) (lf 120409073901723) (lf 120409073901723)) (node (lf 32439015923739) (lf 9150485880549023481910) (lf 32439015923739) (lf 32439015923739)) (node (lf 1098995421161226388) (lf 891789697939456012) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1941693) (lf 909820589123387434) (lf 1941693) (lf 1941693))) (node (node (lf 1319071) (lf 109960223293512) (lf 1319071) (lf 1319071)) (node (lf 13356277955) (lf 1103475376589717516) (lf 13356277955) (lf 13356277955)) (node (lf 14967070879) (lf 7453178242589612261398) (lf 14967070879) (lf 14967070879)) (lf 3211553)))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 1008922874092453972) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289283) (lf 1103509462121775126) (lf 117111747289283) (lf 117111747289283)) (node (lf 1153045214564941984) (lf 792716003695263766) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 7527046286980775231620) (lf 3359067) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 6862972516324592599178) (lf 9150620974244193681436) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 113813212455107) (lf 1103509464806129726) (lf 113813212455107) (lf 113813212455107)) (node (lf 7047028777) (lf 909811793030365210) (lf 7047028777) (lf 7047028777))) (node (node (lf 10537312403) (lf 774704907143184412) (lf 10537312403) (lf 10537312403)) (node (lf 12550856883) (lf 8486457131592242069548) (lf 12550856883) (lf 12550856883)) (node (lf 53331750412361) (lf 6272613637970259607564) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023635) (lf 7674755351953225105444) (lf 2023635) (lf 2023635))) (node (node (lf 86322065875085) (lf 119856096297012) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548445) (lf 9150539925943575281722) (lf 1548445) (lf 1548445)) (node (lf 1549291054346960968) (lf 6272613642368306118676) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3449251) (lf 936856486981271620) (lf 3449251) (lf 3449251)))) (node (node (node (lf 565253) (lf 3522871) (lf 565253) (lf 565253)) (node (lf 94569074278532) (lf 123152013983755) (lf 94569074278532) (lf 94569074278532)) (node (lf 1468216364308684866) (lf 1103509462792863776) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 107598678076773038304280612) (lf 6051252716781923729434) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1433739) (lf 3375461) (lf 1433739) (lf 1433739)) (node (lf 97318390292621) (lf 954863182198259752) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531386436) (lf 134703731114058) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 130857723248842) (lf 7453250305681208459296) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1302679) (lf 100059182333963) (lf 1302679) (lf 1302679)) (node (lf 11437512784544503578646) (lf 954865381221548084) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8265082710607389065360) (lf 828753600296828940) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121147447) (lf 909828290939273254) (lf 8121147447) (lf 8121147447))) (node (node (lf 4228128799) (lf 918834388870463542) (lf 4228128799) (lf 4228128799)) (node (lf 12819341497) (lf 1117002666804543560) (lf 12819341497) (lf 12819341497)) (node (lf 120410684874907) (lf 7453250299084138692628) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162383) (lf 7453376422963449479230) (lf 3162383) (lf 3162383)))) (node (node (node (lf 145140366835716) (lf 3342661) (lf 145140366835716) (lf 145140366835716)) (node (lf 127005875364007) (lf 1008892084880736284) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453701) (lf 134702523793446) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777095) (lf 738675007189975066) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 663569) (lf 3539313) (lf 663569) (lf 663569)) (node (lf 3288719403) (lf 112156897542184) (lf 3288719403) (lf 3288719403)) (node (lf 130306155323533) (lf 6272559594774731063308) (lf 130306155323533) (lf 130306155323533)) (node (lf 909415) (lf 6272640672762163413028) (lf 909415) (lf 909415))) (node (node (lf 50031738724379) (lf 136348502523944) (lf 50031738724379) (lf 50031738724379)) (node (lf 135801968320663) (lf 1035951066443415604) (lf 135801968320663) (lf 135801968320663)) (node (lf 14698569923) (lf 882806691430170636) (lf 14698569923) (lf 14698569923)) (node (lf 1153058410315284664) (lf 936839987864404006) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14966579351) (lf 981886982677020730) (lf 14966579351) (lf 14966579351)) (node (lf 855787295642878112) (lf 1008926170010091610) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1826911) (lf 7674755343157132083220) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 936857580050448454) (lf 3162395) (lf 3162395)))) (node (node (node (lf 42334217805837) (lf 3490125) (lf 42334217805837) (lf 42334217805837)) (node (lf 32438747504683) (lf 837755299309240348) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912455614661) (lf 909823889604427824) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274597) (lf 792718202718519322) (lf 7047274597) (lf 7047274597))) (node (node (lf 10403094675) (lf 3375485) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 1008900880973856812) (lf 16040452267) (lf 16040452267)) (node (lf 7449731143) (lf 6493929530858903093260) (lf 7449731143) (lf 7449731143)) (node (lf 1657385143260479568) (lf 828759099465662500) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 8043618172539944263818) (lf 1116987274648551468) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11584834533905444192282) (lf 954863183272247350) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14967005335) (lf 936825694213242892) (lf 14967005335) (lf 14967005335)) (node (lf 210014640652382) (lf 7305766433879904206896) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1319069) (lf 1117002667811340360) (lf 1319069) (lf 1319069)) (node (lf 13624729795) (lf 1103492968776024076) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018337) (lf 6272631657866327261206) (lf 53332690018337) (lf 53332690018337)) (lf 3309861))))))
set_option maxRecDepth 524288 in
private def p40453 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f40955183816e032418a5181866609828bfd105110d45f613c846d0f2945ee1539016a2f31efc0584245848a094a471c90311c61c4a8bbc26d007a01728bac375075945ce8828828a2e3017c8b7d0c50f4d45b626d853ea2d7036c13782e1101142ae01f847700bd202687188b31012094400780052155438e3d787db21c545a60c281e890a3234c42850b5816242d40f65167a1b21f8a85dc015016242ec3c851659166205a8b1c21b05ad21ae42a886a8f371e6c05851618096457e161915d843608ea8adc7c10161456601d80db030e017c3e6811aa2af06140f35155a20e079a8a9c21921994546069808100be453e88287b685070dd4141509380ae424a8a6c06d0505452e13d880d11e9447e097911f050d44963969124a29304440a851479222210e4818842a28b036c0de81e7025e450e86c87f8a283234c40a513f911621543de513d810244ee40b88b30f7544e639d91378bc6415a89ac07101d20b1c87c513383fe06c2898c20d0c4944be1638314a25b0bd4130512b8eae44a63b288ef12062402406c8dd1019424e17a9092a24f151c30351258e761d5a891d0af1025228648188a0a24304bc88fd0d9102523c647988f08f8f1f1c058488f9206223a88ec73306360cb288dc31b06f5414e4079053061d43d610b90f52139446618d832aa22f07641de51158d02404a889c31d074a0dea84cc0e721311f363e688fd0f512106396831b06f6210448788ed0ead444628480cea21f14542fc51038e660c6c88146e98f8a201c05886e904b1443614280b121762042885c8fb101d44264758804a20f1fe4882c8eb0f5543fe13790fe83d717ec0f55103865641ac1bd5101921e210287fc03b00b91ed647e87b4a02f1c4c3b2901711c143f68468782921b1cb4846907c8f4b1e944868782a1f703ac87cc04b012d43de036821721d243d614290f3900643c647e8810a1a706ec0c480b101061e6e3df88fb0f651e6643580b10f361f223c7c80110121e3c3cc87a710d2434a877c7c301611e5605887bf0f861e3c3ca87a710ca434e8698060a1db23ac43250eb901222cc43450e9842e094a873c64f21cb0fc422350e380ba000c09750e181020c3c3da90df91fa209a86ec07721b7140c06750d7a1ae02c286cc8eb0fad435e3eb88eb0f85435605887c3026f1e543eb813690571e6441550d3800e110284cc07103464262868c8fb0fa5433e01e80db21370174058909b0f4d4336180805706920982865c8d30fc9432643087f4a14f429c40050c7838604ba862c78f0fa604c2861c8fb100143061b583e8a17f23f43f0486191f6218285ec79510ca10fa85dc8fd0f8142e63fa81e8a16f03840f380b1216b426c3fa417f80e605fa859c0fb216302c43e190af8f2a1f5c09850ad800601723ecc7d911a6201a855c12f00ba42a63e990a791f61e9a852c7f7214723f43e650a18f32202284fc14907d1091640480b10f321f1a11ec23d003a09120c1c0730305427610b8250830704140c14825861e02c4412909b91f61efa84cc049012d425e05b80b90779425602b83012127086413048db8e021e863d088daa123007c019823aa11f1e04846c90d0f4a23fe47f8764a11701cc0c150058e764012844c75106d605041908362a0af1674295869b20ad20fe39b84210bb215ca3d1c7a3107d41ae8358840a10f1cdc3af508584460894394505f873e177482f46a38e6a1a8c3ae508382820d92840c08b09d541fe47687a5121a41f639d8782a0f714ac302507191de20be481882e8c131d94304907112011d2e3a587350f120db43af5079a07200d283bc04b047d1e76450879d122241d63a187829073243c41c50738c0a223c838c903116d41be39b85510bb604942ba506d921a41ae487882ca0770cb4418c765207620c23acc72d0eb1239618c824d0679227e4728712912323cc44847eb913e243c3f55069809e08fa833c8a7117a2122832c90f113d418e10386248f3f1e7c41e833e8fdf1fbc830c8f31061417e101808b036541761cf877aa0b70bf414f50598dae173c25484e491ab1dfc37f890d121e235282bc75520ab18142a3c8f111e622e229ec53d0176151a2c9c3ff0b25414e47d8824a0a30e641c9504f816e02ec2fc484d91f62132826c39d0ef5412e02c874d08b54126003800309e2119421f8131208f219c822c8d30fb1198e22d86590cc61ca2821c1d50bf1410606080c7006940fe3978645207b1d94461903b91e6241281cc21d043e1ca281bc7490eb940d628a80cea067175427350318e3a1c8c2c747638f121d8a3b0c7470ec140be2f18608915723ec455502d8db61dea815c6132053141c2a2461985f21bba2c9c0770a1612c22c6c5930e3e163230bc6190c2e1dea308c6110c1a1dea813c58f0b1a1d34812502180ee0fe481050258a0a016423f83f708b5408e0ea86130a0e17e2810c4c90a0612c280fc5dd07421dea80ec5dd0ef5406e2d590198eca227c80bc90f11fd4056110829ea0271cb43ab863f202323bc460c9031181403e15a900d8eca207c46e8906a01719cc7fb50098a6614ec06750078e5a1cec33c867b0cfa1b74802c75720071e04800c8ed1fff243c4864ffd821a05f27fdc72d0d4216743ad4ff98e5a1cfc3ac45578aaa155c01a4ff784420bec1344ff58d9a12fa3aac72d0ea93fce293852b1795) (ReplayFast.packedGroup 6 0x39341378069054a085c1428fc521bd02c60e287e50162352c75f80dd04de00e40c48827a2aa01723f2c06b05c63cbc75b8d4306ea03740c48039054a1f9240fc5e5028e0b8c036881f1b2e39ac68a8217054a0a143d5c81311d61eac89e481f80da051c17181c506ea205c10b828b102623ac0a591de902f01b46a18db7054a03e40c582872282059a0d7c1eb035e1f9e73e8f351ece01ac0e2837505da085c145881711661f9c7bc814b1d8220440a48dc2902301ac07c818702cd06be0f581af1cee3cbc0e285e51d7e1efc6df81491ed92016301847923511f0631980348f7f03740c3915521fd17960a58f6c87cf20cc19cc8dd103d06be0f581af21f602c472687bf1b2e052474340b1842e01b41718055038a0dd4900828b1026204447588fd0f5620143e087f7104e17940a48faf1d8e0f9c06d81ed21be45d403290e90162148c2ff82a7067211f437088d48bcb071403682e31b4e037413781ed21be02c48ba806521d2148c1538de1067211f437085e511a943ee1718e6b1d6e03740e2837523ea36dc0a48f3e8f7f06fc06e821700da0b8c03890ff0f4e1eac47d88eb0f7e203c3fc80b1050a07b40f382a10546148c0c28e5d21f63a72900c2e300da085c1ba828b102223f43e0881311d620143d58793038a03e483b818701ba09bc01d80b121d2005403084ed0c8e0fac21c845d08b63b3a8fac1870fc31f840f341af80da0b8c0f581af042e052c0a391df11d6204c14583751d0d477e3d5919b9b9244f606e90fea23f137c30b41af83d6052c79f41ad835e1de40d650f98db60b4a87ad0f50312061c67550f59a52062c6d350df85c60384187507780da07141ba920902cd1f8603687fb0fee234c47e88150fc2466a7e2d0df10211f9689e8286886f08f47894409838a477a0f5c40903d63d2c7c08e8f1ee638ac07d81c301ba085c035826f05c210dc3e98dcf0092070c06e821700d609bc170818503463b2c71c805d00ca1f9401f845d01d6022c7de8fc308ce3efc71dc3f7085938e607d81c322dd1f9606e806508ba1f94142881111fa1f043fb80b103d213b42fd851f0a8a3f0a3f2c0dd00ba00fc7de806500e20a8404d84db1f8611e47e247d381f6179e0e180dd22de43fa21bc43721ee0a143238813102223ac47e87ab0f82017403280b1007e10ec905443781ba09bc03882a105463c4c025809701d63f0c0988fc50fa611e447d91c683d710240f58f351e5e39ac707806d06ea071407d843702ce179c75b81871b6e448c024806d05c60a2c1438211042a0a8411d8ee88bcf061417180e7224601b4038828b050e085415090f91dd110de1ba806d05c61f94469881505160a1c1088215054241dc77441eb881201c4176843723f20cdc6fb8e1d1c2a01ac0e2826f01ba0dd410b828b1026204440b88eb11fa22cc3d588050f821fdc41387e704a602c432384ed21ea16942f38e39223e37f418786e505420a8c71d8e030dde012c05c80c9012e17e40c281eaa23f03740a6911ea24301ac0c281a302ce03e46c3511fa1fe361a2f3c0dd0bce02c287ac0dd00d642b40b5443785da10dc73e8df701ba09bc8fa4409881243d48fc911f1e6a3cbc7358d4305c601b41ba80dd00720a94143881711661eec040818903163adc0a68db6a23f0cdc9008df6a1eb102487a840900d6071421b8f351e5e383c6a182e306ea03ec152911e886f071403582ed086e3d9c70e8375042e03ec890828a886f0bb4035843706ea085c145881311d62014137909c886f0bb40e28e1504de481a204cf4b1f023a3c7b98e2b1ad60b84035821704de03740e180fb00720a9414290f71026204440b864711d623f445987930f561f043dd801500c202c40428409086e482e2908fbd1f7e40947e150f59cd639f468a8e7705da09bc03482a521e948268a0828aa40f037440452058bf2480e2ac85c6a28345043f2520180d60bb419b8e1d1c2a340c13780dd06ea085c01c828b23ff204c8fec8eb0f5601728fdc0ef0a81214e4598852a2eb0bb40e29175213a2014475884e87cf09bc7bc43df87ce1db41ef51f99e7e47de19b8e22a3eb0724404487590aa21d28f9c8fb0fbd47c603480d7055e010c04051ef81ee04ba8f6c031086147ae03981db23ad47a60e880cea3cf00cc21851e5843209028f1c13f0b2122c622985908f8b02c43e288d3116217a28f0c5110cf5477e07d91d0a3bb1a2446a51db8f8a02c28ecc0f10a0a033a8ebc0f123ab141c06751818f3602123ebc1ff07d11f0e05887c311d61f5c8c0812ea3a701b486a51d1866e04ba432c0b10f8623ac432918ea39f033c07480ed036d473643087a6a39701bc3cc9192a39312cc2a051c78f4e01928e2d14303d9470e1f8849ca3830b9c84e51bf81e246ea8dec86310df23f443751bb80ea0bcc06751b981621efc47d87a700c2001412251b781621efc3e188fb11d61e9c43291b580be46ce003843ea3630d641de51af81d246b602b82f5019d46ae238852ca35301948d3d10703d9467e0e2806b233d469605d91a3819a0c528d0c3371011467e07d919d866e43528cdc28b001e059a8ccc0b10f8623ac43290e6a32f00e40425195a20a204a8bec0dd09ee45f28c9c4ef07e246462338440a31b4634058518f88ce11128c6c7c3231744140305189800e017a3e4c7c90161461e1508314a30b)) (q (ReplayFast.packedGroup 6 0x12c62780e7042e0b7c12890e90e8a085c16f806d191e372407c913d00761e9c3d4878d2216428c315828505160a841bb8097030a488608d92230239374e912804b01ce037410b82df029a052c9108803214243c43d78285227a01946e982a11bc211e404d84db1bbd488662780e7042e0b7c036825121d21d143238dd70f4e1ea488590a3050a0a2c1508377012e061491380f90076046c3c6811d0e66402c3159220a44f434490d8d869baf037489e80651ba6378423c846b1bbe40946eb5225989e3c34627814d029636b43e98e029ba7037489e805d007e374a627c0dd23011eae10b82df00da1eac1518dad189e03e489e803b0f4e1ea4861910b0f1a428c12890e9051618ac08d811d0e8a0ddc911d00b244315343cb882c8f57037410b82df23be0a143d58daca43f0fb4220521d89be026a90dc1c301f604c216ac513019d0b4616a877705a1486604d85dd03621ddc90bc23b043e1b12903c6cb117945b61fb8481085d45ae82281309eb31b5c3bd4f4fa07a190a40bc0b122d63adc7a78f3f01c23d646a18817054a062401c81490102383c3db8f5d81f648627acc2791eba09cc77480e105be3d647adc2a104793d6679f8ee9242e486c6db81491c1e3d640dd92070f4e1fd40f485fb0c0617fc7ab8f5b01d6141c90e805f007e3d34242916ca43b03ac22e84750a7e136c7a6521b9dd2485c7ac80f9009606ec90d910b050a0844120521b80761e9c3e587f500be04742cb81e8a42f3cfc0c281871b6e052470780fb1eb2481c3d39217000a0a144099219a1b223ca90bd21700be11e47ab521780963194075809701320b3c16684dd242b0f243bd481785be03846a182a50312467c0dd806d1b6e205c07c804101021edc3d987b90f9e47cc3fd811d023605a40f4854b201620b443690650bc216aa7a7d16b1d6e03847a78d43054a062401c9213810248468fe87b69e9f3d3c79f520f8a4607b2906d10500c9482e16f806d061e1f7c414800523f93d3e07091cb1b6e01240a48e0f1eb2481c3d3805d00ca00fc22e847908d63d347ab8f4f2413136c71d520781f6480686888f2a3ff03ac26d809aa3eb11e47ac51ef87ee10ba8efc215007a47668ff8284a39706ec0c3803b104d470e28f81e8a3571b6416b519f808608548cbc08122760a128c8d1230509460603682a3042a1f7a8bec3fd07f61ca28bdc1c710d945e602e90a9205545ae05883c71e7d45668b7805ca2a30cf4896c83910594236846877e86cf062c1b350c781ae010c15790c6a23321fc48050ff8a9610342b350fb900e411409750f78a8a447c2a050eb8ea20da21b3c0f91fe90d861b0872106cd43868758440a1a7053479f47c380ae1f0a867c1c721651f7e16f87dea18f01a4870509d80d24602420c73f10811ba617786e8a10f0354869466380b2198a83bc06f22f9416e27b91caa06f06f48674ff585d241da141c06d0505243e06f91aa921701bc8e1490985da467a483c4f921c9241607c9158920701a48a848fd837a47ba47dc05923b123ce0de813091d706f48b548e989e2464246ec069232d234e17390f68c831cbc32046438e5e190a0b3c06b02cd02160348084851301b4144428580da0a120b4c06b02d105ae035816a810301a4040449980de126224bc06f092d126e037849a810701a404148cf8a523fd2197c733065d0cb6399832c86631ccc198456d8e6215b22b5c7310ad515a6398856886571ccc195428b80da0a2a24ec06f09391d5e39687568eb71cb43ad45678e62159a143c06d050d191639786448c7b1cbc31e463f8e5e18fa466c735206d227e479889e918b23cc466483d91e620f2461c8f3118522f648188e890f3240c43c481b9206206a3f6c9030fd91e4e4758792913323ac44c47cf91d61f3a436c8fb22f11e3647d878c90af23ec436484b90ae212a41bc857106d208e42b88228fe7215c3f948bb917a22ea453c8bd114d224e45e889290ff22f443f47f1917a1fc21fac8dd07e922d646e88ce90fb237443e48b391ba23123cbc90f0f2d215642a88b4913b215444e488b90aa222a42fc85510bd1ffe45987fe9137234c44d47fb91a61fea3c8c8fd0f21217647e885c8ecb242c3b2490192121d92474c9010ec9239e483876491c324143b2471391d21c4a42cc8e70e251e5e470871287eb21641fa40158f2e00523c9c79300291e463c880148f1b1e3400a482781b6209a829c375038a0ba41d647bf83761efa815c0fb218d20460dd8810a02b015c896500b8e6644627fec7470d453fde3a490869f0301d482d47618e6a1d823b1c7350ec5207e077902a896301dc258409f80e2027a04dc0710135203e02b900a84c3015c130426980ae09a2132c05704c9098e02b826284cf015c133429f80ea0a7a400c07520291d7639a875c8aeb1cdc2ba445b80b2116a04cc0710131025e0388096813b01c404e457b8e6e15ea2bbc7370aed15ce39b85728af31cdc2bc475f8e6a1d7a3f3c0731ff905f6039817c82f701cc0bd418180e606020f5c0571fed02c60f580b11e963e043f28ecb1d1e3dcc64d81af1b9e05247cc47dfa0a60a120d7c26f01c206ec10b806b05c203e40c3803b21fe1e9c47d878d0fbe20044078015035e20423f2c14b1f3106be0b490e9213a0a14315854f06ee1d148bd40b183d606bc3f382e3103e02c47358d151cee) (q (ReplayFast.packedGroup 6 0x62406a8bfd1e0e35f67ad8c2298ff47cc0b44bfd8552467a3d5cf671cfa35543d5814d1b851eae1738217031603e401c80d300d631fc5fe82711f26052c70e8f8f038642bc3db90ef010613b42598d7d1f1a03bc3d585409afb11e48b84c238072034c8cb4bfd831603e401c80d3042e01ac173805d0f4e1ea4861910b0f1a428c8e090e9050a0a2c3a2862b05520ddc91042cd816206a417082cd01c22ff473b8d15042e0a946114bfd97fa352c01c818904de06ec4134c4f86360de25fec2e1042e2ff401c8dd697fb09bc0708bfd035e33ac0a48d0301f6313c69b8f85007e35bc6be823d05423d7446984851bc3191c3544d7d9af603841378d0301f637846be4f85a40201727c1c4bd010538be2ec85749baf03840c482a5232d0b360d482e101620b3473b8d15042e0a9406b8c23850a204c882826f102f00e402e42cd835202c47668d4b1d7e09bc06b82cd02963852166c039244d06a673588171e5d02c6058807103523cd473e8f67042e0b9c03583c71d8206ec06d82cd1f1a03ac611826d04e23c1c7c98f831bae387402a81dd0292370c0c38e2f10da13b406783051f2a140427f8f910b0a3e127c1c04b007e3e0c26d84851e4310b474ac0330481375e07d80db037645c403581bb01f61eac7838dd71f1d38be3fa81e69baf11d42358f831f0a012c9044c2381d6036c0dd806b05ce085c03883a3184601743d387a923e6430c885886d21464704874828b09da0c743a28dd71c3a0cfc02a81dd029220ec0678dc311420c1407c8187023a3e543c681690a9a14042d54dd781f64562611c0eb05ce085c01b803f1f06136c04d82a1050a234c40990f10c8e44148ad902500ca10ec7c242cd81b606ec6118e1d0292370c01d8187059a017c3d687fb1f1e328e30181e898470b9c10b80fb184609b48918f06984703ec86287a7059a01923dfc1310fb209623d5c483090a3e147c183ed0262005682280148bcf141429f42cf81ce43da166c4791f1d06a605881a91e5e31d473b826f01ba0b3c6df8049029238540e180fb029a3afc2f38f75066a1eac77c83c9059a08f23d5d16f22ed179e0a48e151cee070c4028f76859f037473b806b05c20e8c07c803b059e3afc0dd8187227a1e9c3d487ad23e621b485187fb102205a408d811d03d20c6c1bc854b0bc2212445385aa859f39dc07c814b0bce38520d4d22904de06a2166c2cf059a1dea19ac0eb0356137404c41a98f7e03ac914821705be02c41d1922b01c206a4611922f1b2e01240a48df711d606f419a8dd705420a9c04d84db1d2a00fc02e87a722163c8414541a98f7e03ac915922901621eac0a48049037603ac6eb82a1012e026c0c281a90356136c26f8ca31c5e485601f8826994703849198ca32429375e07080eb042e0b7c0368285102643c488290d922b6017403284ed000600fc22e854109b623cc71747ab81d61eac0258dd70542026c26f9216a46b07940a847bfa45209bc3df5123a24645a67ad82848fa7197c37747bfa2d2039c0689229042e02c43e987bf18463a7491a8d97029237dc0de8c4f0a423d6c72e5235842e0b7c1d1913d0f4e430c8858251050a0a2c153920f863a3c861bd8f1fa20223fa3dfd16901ce1f4c068922905be01b40dd8c4f0f7e05247ae82a11e3e3c843d387ad10da1fec9074f2180ca11e411e8f209e3f3d741508c4f047a3c7a919c03f244f38e402e4de188fa32ee90080648f7f1efc0dd80d1197620146f05201a4021e9a90cc033085946ce43687c90f4e21ac8d947d38fa639328b4d22904de48a410b80b1074648ac07092191d3a48bc6cb8049029237dc74f81bd08f2180c290806505421eb404b87fb22d1486691592292432012402587aaa43348640a48f5d054208f462780e11c063c7c9138f20a46311e40324f5d8376038410b82df050a14844098f5d1c6d48660dd80e103ca085c3d58cbb0a420a8490c8096997732ec0d78ddea45748a410b82df01620e8c3e98e4d189e05340a58e5d1b2e37dc6eb804b007644f407b82a10f4e1ea404b910b21460614915522f842e0b7c01d913d189e1e9c3d48e5d2186442c851804b04a243a4142828b0e8a0a84881831d012e0dec0c28845023620f407b833e8a430b7c0368285102643c4882915b0a4201928d9d1b300c148b636b92168f57313c3d581871b5948ae14591030235450e8a18130a453205c73551d990da42e28cac565023946460c2812a9daf0c143774ecd902e09bc3e94c35804a08ea3e9c817042e01b406e8c350fa634a415287de9ba705346b047d3986a037440b821705be1f4c0a68d61054a00e48ec47d3986a205c6e9814b1bae0a9467587d31a05375e10b82df11a60a143238813220a375a6e9c21705be35846e482a5227a46541424c359ba6205c61a8ec7189e3abc02580dd05be05246fe81c301f63b5c8c882a11d9a03ac9138ed49d9b05246fe809b01f6070c9138ed509b63b3401f9158a44f03ec0e1847922de01928c8c217232145060b39141051548961b98166986b374c6278eaf009630d440b821705be01b40588da701f244f401d87a70f52430c885878d214609448748285051618ac199874505420ddc9108373030a425c04b4dd39ba6205a911d0390485482e289919b87ee116a6e9c0dd1ba64264150920a9ba7374c91190a10f5e466a911cdd3244a) (ReplayFast.packedGroup 6 0x13d42788ea50fa63a5a315ce9d08f23a7a2a6c4dd04da397468a803905ce085c2a6805f0f4e442c8b4454d89ba3a1c1368e5d0a9a0b9c10b81491bee0cdc7bc91688a9b393468a803905ce01b46cb818d03ce11743fb87f50f6a21b404184ed0966146c2a08e9c89bb345401c82e7234237dc743814b1c9a209c0c684dc886f3a3c21b81bf02c2393221bce8f02c2393421b851d84da3d5a21bce8705ce46846fb843722aa017401d84dd8292365a21bc0e9184a0b9c0368185226a39748ef917705421e9c04e886d07b210dc74e84df09ba138e1e8877a886f13c42798e970b0a3a820b0c3d71d0d057642880b102ba03a407680f102c235ac7658189042e0b9c61182a117fa10da21ec03908e212f41fac05f06ef453c04141619cd60b9c10b806d06ea0a2c409881521e2441486c90cb0ff6456c20481611e6a000c07c805f06ee0fd40a48ec723863eb21facdfd238638da1bbcda72386377a0b0d0f509c6340c0c48dfc82bb05740e28e6b0fca3ada0aec85102ba09b41738217016205841bb8f131f3235ac1eb8ecb031235f21bbc0b110a20574136816105ce085c03683750516204c40a90f122ca441486c90cb0ff6456c3dd840909da0ddc1fa843d09c63cd4001805f08ba05246b08ec7010607a425985250bf614fc7d644e382923e146b0443d89da340c6fe8039031207a402f80830bf6147c22e84b30a7e38da1fad0f51e6a000c07c805f19d6369c22e808303d212cc29285fb0a7e377a1bbc85105ce085c1ba828b1026436420480b102ba09b40b08367028e0534711436786ce052c4048d6086cf340c1b38d8682c305840d5cf4d1e250586173821700da0dd41458813102a43c488290d921961fec8ad840902c206ac1bb8f3501f20fd41ba87e10817052476343f583ce369a1bbc185226a3c347578187029236b20d5c05509da01c40e880cf05f206ac0c281a51e6a000c07c805f08ba068c2768c171bc613d41678dde835744d40a58f0c82c30dd47019135030a44847c6415d90a20b9c10b806d016206ac09683f5038a39ac1bb8d6b007201743d387a922161ed4851828b050a05740b082a9028e020c3c68f131b9e12cc1f5811d0ac6102c7de843b80a610c21bbc1c5193639ac173821700da138c84c8dcf01f200ec02e87a70f52430c885878d21464704874828b0c561d141bb815d023a153438987a3067d0fd6058885103560b9c10b806d087a10ec145837506ee326c6b5803900ba1e9c3d487ad218621b43da90a30ff6470487484ed0e8a0fd46e781471d96062404181e9096617ec28e85431f850fd68f983f488770b9c036881321e24414884915b00ba019487484ed007e00e422e843b0c8e35bc8cd8d72887b02c442881ab193a3e6464e82e709c610f47658c9b0a9e05246e745e18dae1b122a7c2e7042e01b407c803b030e01748a087a70f521eb41bb91f321861e3485187fb02d24704874862b03d2153c3a285e1244110f6038805505ce085c03681d12132373c07c803b00ba1e9c861886d0f1a43a4276843d019e3efc17c8fc90b0a14047e34c9d85ce085c03683751ece0a2c0c2881321e244d4882910922b645dc02e806521d213b401f845d0876191c78a919b1e2d0fd607c818b0f1a05a4041811d0c5610f42a7840b07e920261b38dc883573adc1738217035638ac1ba8f6722ea0a2c0c291f710260f5c8828dfd22ee1f7c70191351a0506ae1738809066e3e641eb83d907a23b2c8e58dcf0fbe35ac0d584e385420b1c8ef8f12835732740248097013606140d588270ef600fc2718fbc9f270f147434f9189fa433a7c7d0d121713e360f38dfc9f0b06247634f799026436409a4f579cba3d36163823c9e970be418a4f2f80aa47a275bc1c5038638aa735c1c503763b2a428c0b11f0a21426dbc0f10a81350e17590ee90a33de46a180d31e5e39ac7a582e906ea3e3c42887e11d6d21467978f4b05d23de46a180d31f1e2ff477480391cd63d743d3805f0f66020c04082a11e9a36dc8fa8f5708ba12cc0e2806b01623e4427691db10a23e327c8c0ed0a813d367ae87cb01f20d9c08e8211081a08ec0298f4c9f1f39ac7bc8d430312062c75b90d31b6d3e361eb9053028e47e27bcc0b11ef23e161e28f3e9ef339ac7978f791d6e3d2c1748f8501b60dd43f04f8581623cfc1e280b101d206147358f791d6e061c6db8049012e0a8489a8ee91e7e3cbc10a8f4b05d20a0c40990d91f1a03ec7c24f8d91e63e160a48e0e9ef302c41eb8f3e8bc321b48ef85e10556406a7b3cf5d0f4e017400180051fe93d761ba82e923e6442c79a800f05153cd61ba81c502cd3b361d980ce9d830bdc0f091d6859b07841664e7d8dde387631686c49baf154441f4dc38c0614b23f0c1bb0fc135561f6843e83531b6416c40b1816206a47bc485983d2020c402c7b50fed06a605881a91ed91f7e01c8189104d148628a8ed687eb0fd442c42cd860a40d20d7c62d0cf106a60588e870352085c17081af054a3b340c48c22835f02c474380b11ac23b340d480b1037606bc13780e1059a09bc02480e1042e14847d687df012e026c0c284db242a3e723efc21700da0a843ef45218092038429082a1012e06147d787ab88f2180c032910703d10b360758fad100a3eba0d7cc8f035e3722058c0b1059a3cd473e8f671aaa0b9c10b87ab1d82)))) (q (q (ReplayFast.packedGroup 6 0x228445b85970bc641ea751c06b00de01a47d18a371eea17642e98a11148614942d788a510fa3a8a7d9c5e30c0d3e8e2e685530ae939de7d188ef1ced3ec6387863c9f4729347ccc6cb1f2b1cb445e4df78aa615e26dfcdbf1bed3e4e36688e09f1b1b346c34f8580d601a46be81949ef31d441b14f778aa215da73bc73b1cee1d5a7bac5510ae93dce422906122393db63a8814106c53d9e14a90509eaf1a3c3ab4f359d9e15a26dfc06b00da36fa78bc20707c53c562e784a90b813c4e3f889009dab1d440a0858e8b5f178c2d74ecf912623dc3ac4ecb80d601bc6b78ec78a96228c75fc8910ad13ade39d8758917322dc45c888f1d5f23c42b487090eb13a962948ea38d9a130a750c1290af1374e2ac85c29b9f38ac035806d1ba6373c3bd4dc980d601b41cc8dc89d3f0e644be41f5840a07d40674e9d824a15d274bc849135e24cc3f88e8f822e065273bc69d12b53976035806f0b96174c72e4e6b80d601bc2ed85d11cbb28dc6b78a269c9b1b345084e37852a1b02715c6cb1499388e367897c9c2b26bc19c82b90462256a1bec8ff063644041be4e03a2521d526fec9010e6626ba6fbc39b13d1378e14a838c9ba71cac4804dcf872e37264f48dbf935e36b618d837c9b0f01bc0348d869b4f0ae4119895a9b2f44a43ac4d878a52130a6bec117135d0dfe18e83a506fd35be2a585b09ad70bf41c491169aaf21a487690a121de002c1294d4b80e2039c0674d298bba417c1cf80cf00e206ca68ac5cf0b8d340e0f388050101327602680989937013c1204c8f81be034c06e8d5698eb09e4612c3f108da308e2208c17a39a01825fec1d501de4752483c907208e04ba1d6c2e30759216601f80dd04f211dc03048518c5a1afa40ac2e30f8e214c1d6480981ae12e402280848fcb175c0db47e1807e118c22087dfa39a017a3e9c0db01a634a23e0c5f50ab217023ddc1d7020a05ea3dcc6db09d11ece2dd87e68c4702ec3168ed68c3b188c3b5861c8f3706fc413466f83924742334c5590b9617ac2e045e581fe073c0cc817a8a9b0b9c10b91968a3b036402284bd0109146e0bd817f021a170221ec0f1062910e601e8060886f18d43e043678cd219bc39440b18162200a0aec86b087d02c6878828a814302c4428815d01a2029405080db01be034c75f8f751a9639dc63a83671df244d402581610c550d9e1e58366881711b432680630813429c129436784da084c7b981ab0bca38520d5c33708121f6412840a182ba028c06888510162036c06f80d3014230947268e9d1a2a06ac6cb804902c20cd41ea41ab8a3a0f2c7478437066e03dc87d91c08143057406980db014a214405880a11a52374c0d583cb1ad506ae10b83750516204c86c840906cd02860ae80db10a202c4050840b087a06aa205c26d0872426416383d71e1906ae050815d01b6214410b80a503563b2c1ba828b10264364204840b1bf906ae10b909905420a1440991092382051c0a691f91f3102860ae80b10356028221ccf4d1d5d06ae06d843c8143057406f80db10a2085c05080a3014a02c40d58ecb1b4e3b541ba80f900760a2c8a08813030a44148848793226a0fac757826d00c643a422e84390c8e147c76741ab90a2085c0ae80a3014a02c428d826d03563e646e48f0d06ea03e489a8185228106ae2a680f90356085c1ba828b102643642048ff5030a44d40a58e028a9b3d346d6451b82ba037c05080a510a202c428d83d71b9203e401d854d1f3118ae0d383d587ba0f543bd454d842e0dd41458813220a44243c9806321d20fac22e84390c8e3e8c28fc50508b5146e10b8fc306ea0a2c40990d9081238dc0a58fac859715442b94161859648720aec0b102ba05840ae8f6d02ba39dc7b981c510a20bb403580b10a9a09b477c8f4d1a96147c315851b0812052470a451b80721f5482287b50f5a476c041805f09da12cc22e851b1b6e3dd2315c189029a3afa28fcef91e9a352c73b81c505da01ac6df818b0c56102470a87b301da03c475f8f750a3e1ee40f486031eed147e01c89030102147c3cd47b39cee3be47a68d4b1b7e062c035814b1d7e1ecc0f387b9831603e401c806b0ff21fdc3fa91050f9e1ed485f886d00be046c08e808302ce147c80586d5081a12fc43f88348f6700e4481808108ba1ecc3dc886d0ff613b428f81e91eea17ec2a2462b80721f543da8f5b010115367b982ed1cee07148d08e150c5615323c6c21322ee429c128462b85da07148d08e150296472c75f454d829236fa0b0c3c51ed9057642880b102ba3e4c0b081bb087b0f141e58ec682c30b9c10b806d02c215341368271078a35847868fb1007218ac05d80ed01e23b1c7d68189087a308c7ce82a100a608fc019878d21de421c88284b300be1174216478d89ea13c47d98fa30cbe1c4e240845a8c570bdc1e58ec70312461c611451f8a3e146c42c454d82c20f2c2a6454f89e621b22a6c3c51ac21f7c7634161879605843d687fb0a9a09b41e28f0d1d8e455c89a454d85ce05843d3821722160a1415087ad0ff60f14763854d1b92323c2a7454d81d201248ab809689bb01540ee80ce82c303a417b9177078a44bc786415d82ba3a3c0b081bf0392393421bcdf702963a1a0b0c15d0162214421b8d1500723a3c173806d09ba09c475181610a9a02e405d80f11d3a18ac02f87a710da) (q (ReplayFast.packedGroup 6 0x371c8fa4ead9316250c00c802b07c60e744b5823b04623ab271fc94300e20064015807303ca0f8c1ce898b12d608ec1188d33031239626cec7490f121d7a68dcd1b06e227c268dc9b70e7e262c18c8149029602fc00c802b00e6250c13092091a3636740c58e4104da090471f4d9d865a48046ce4d1b928601c400c802b1a3a09b41208d1aa413250c4c580712412061c0c4832d24023372904c943131601c400c802b00e648240c68d0704da0904682520980e60cb46c59201906e09c48fdc8f90ead47e66c9818d1a1d47de0c3818919c934b60c58d2c9b8f1cb42ce859913ae27747bb842113b2279434b86d1225535767418d5d0316371a762cd5d03123b128facdcb23d33a240c58d64a3bf0bec1108262a3ab42ac8e8d0a9025d472e17a9196a387013404d4ad195ca2b6c2078ad0a33f1ccc41788bd05620cc28cdc22704521ca28cbc21904c5465670a83a1013145d627b83f1088e46f424e43fb87f61544218517181e2150a389c3f70e25439e27d90e6a2df193c222516980de13e4436515984f23d1a8abc2ed039a43ba8aac1d9071205ea8a0c7410f0144be076912383a6033a890c0ed222f075406750fb85e60c5287bc5050a8143d617982bd21af086c14f50d38d96289a867c54b0b594046347864520221d5a865c55b0b061004394507b80aa41ea862c4b7096a339a85cc701215f1e8447a50998fbe10fa843c6c70dae12c283dc0590b19417e07780e719d9305e27884670687305c222433b86761c2c1a15035807212dc041500d8ce609a20b3c1c301f6059a7fac21705093fa606f84ef21613f5602391949f9301d417e80ce9f8f164c7e2c6d70d813f0e8108cea9f7f0c041304fbd8bf6167a7c2c5650b3d1f3623a85650f9a017a765c0f701f6335a3e6c7cd02393a8e26f85429d3f014c1204e9780a600d273bc21505524532046c313073a1b6c04682d69cd70b7c1878fc52299397616f821505460a12726c4ff0c921102260c50b098138ae0de90d7026937f61c48f809b9303a404d4dbf875e0c7c1c64da7874a3fe480087829afb177404a81b694af293455e869316c9293634e868f157528de51b83e89487145430c49e9841a174c4f44a379d821892513c6290c7d2846460863e935f175c30f495b8ba615ca499c0ff02f510ce73b8a57135e10cc3c38a27148510ce4d78a110fe201a44ad893300d6064c0f288a70866289c5218e5d0c4a14d47264a11935e229c43f87f112b624cc035806f00d2064c0f28433144e290c72e86250a3214d42618a10944f1fc4035806912b624cc0ca8111114e01bc52685af144e3e8c51b4a4d92b63e1449949af9c5637f24adc95b149a1b246fe495b949a1b244d78a430bae10cc4ad8a3700d601bc034887f114e35bc5138551107e15cc50884070989293673b8a57135e290c2eb87870e6a41724d7c06f00d6256c51b85af20ca26bc3998a4d1af71b2c47f495b9cee295c2e8839f0e6a256c6b8c7890ef527f62a9883e92b7293436c895a92fb154c2b9495b8e5e1b24806897d0d9235c243dc0eb0a8510ce73b8a570f1210ca260c3ff08b510ce43d811113fa01ac037806912b6290c21984c1144e176c2e68933146e16bc45488818fe60652219c4331cee295c4408a270ae61c7c354875c9103256c521888112fa0e7421989fd1cee295c39a85970ef61b6c508853d149a103c2938fd6910310cc6be888092b7256c6bd897c93d3189430f83e91d820f8a4adc9fd13d2256c73b8a570e6a35fe36c877a9af727f44f4843310f6044452682cb144e10446bf49e98ba61304513495b90f60444034806d12b626bc4f48833105a0ce48808dc912fa1b3c11882b893d3447419889e904623a7a440c2cb144d10ce2198881144e21ec2b88da712fa1b6c73b8a570e6a413473b878914ad22062198da712fa1b6c43d811113fa220452185971d9635ec2548a369103130473b8a570e6a1e1c440877a9b4f21ec2038111149a35fe4d786d300d201b411b82b9103a4184461832f0e1e190a6b8c06900da369a219c40700d201bc50886cd098a21f44d7873311cd10a6214801f086521ee6b889fd1d46289c43d8a430b2e01a47358dbf0a5635fc264853c9cd735c44fe8ea3144e21ec521859700de35ec50885250a7a3fa26b8c9fd1d46289c6b88411149935c64fe8ea3144e21ec521859700de01a47ea8d710a563f5c267853c9c47239c3d087049af701bc0348d7b09b614ac7f44e1581d6026a6dfc04d09a60fe42154d7d8e6201a403686cf1c2a239a43dc9fd1d46289c2608e7714ae1cd43c38d7d0ef621ec711888180d601a46e483a11d2d21ee73b8a570f0e27f47518a2709821cd4037806b10f635bc51b8d7d0ef622046df8a109b9f224c4804dbf8e9215642f586690b161294250845a9103130473b8a570f0e01ac0378069081a131443b888122021fcc6df89330bd6064c0f2861e9afb27f47518a27098201bc035887b1ade28dc73b8a570f0e1b5c2f586690c36187c28191fa90f73a8c51384c10e62229c73b8a570f0e21ec364890090f722a442588a71b9d13062608a431cba17542e585d71146284451b8933112210342a58d7d0ad51306035806f00d2165c7de8d6f1cd628dc49985cf1422149420684c110f622446be856c9f7b01bc03488a510fa3ef451b85cf1422149420684c09f7b) (ReplayFast.packedGroup 6 0x1cc15482a31a1534d669a82a51e0148de48e89210e7e08c48058ef3906e23e47574eab8e5a3bca422c84511e23aba6cfc3bd07c9363603a8d8d1d5606240c58d9e9d573634038807519be061c68f4d2f80e201d469781891d55489e0388ec51256253c03f830b046634c2762c72d1d8a47d648e8ef3a2523aba762c07100ea01cc0af807f1cae342c1518d089d5f1a743ab4ead8e5a166448088e111263aba720c6d31419266e1cf80c1017e02f4010807100e607fc7b781ad036634a408881250ba2265488e8835106e224c4cd9227140637b4502499b8e5a39024cac72d134a26544cd899f0daa3ab26ffcef31bfe0cdc76f4e838d2618fa720c6d50ec937b62a585689b9f15a42a589c29b4701dc03985cd1d8936160af89c29b0719a44e149df9b0633540c48d848f1318dc4f889d50f12277c49c815f1476368c2e68a2d136a0c7403b8073022e0cb44168fff0ab217241d28e409b4727c431b878913be24e40af91f493bf27544ef8e83073e0c74038807500e61dd42ed85dd145a1cc46f6898305ae0f5c0d68da3022240ec4da49df80e201cc72989831d06176c2ee85d1145a285c51d87311b9e277c08881ff0359277e2a589de9b9f1b546e751f78ad20cb444ac8371129395e038807500e6341472a82a51cad3b162a985c69d070e7c038807303fe06ca729c39f00e201d403982d105b20f5c3ba81b29bdb0a846f5c019005608ea3c4c9d5017e0064015878904c2258c4da824100e6294c11a8d8b9ca60cdc6f64d5d866e09b46f6479793b20cdc6c18deb031a33da3c4c963136a440c11a8a528c6f02fc05e87970c6e1e241de8d8b1b3a24e403880731aba3a0c0a38ec49b170dc46c589388caf195c39451f59d0e28ea720c5df20e9362e0a581491a45276603880731c82362c0c68d068f1318dc4ec91f50f1247da8fac9d90c6e47d2917c8e70f421bfa8fcc24105b1236e46d88e6a3eb47d48fbc3a513a947d61b8875e9c87239c459863c9b1b01c403a80731a12390c0c68d8c8c6f18dc3ba8f3580ea030405f80771b8d309627b8c249c8f006401582409ba348e43ab4dc191ce1e843814da38d9a1b2c5064d6d80ee25cc33489769abb01c40398d5c9a4701c403989879a4647d231bc0bd1d0e1e5c4ec80bf130e18dc49583bd1d0e270c7ba83a51ad9364e038807506ea35340c58dc09adb01c46c98d23041a48846e8818b1ad9348e8fb8da30316348a6c9c07100e63a446c98d0f244206341068e468c6f261c7ba879713b204b431b878b041a189430f85df1e6a1cfc18e83a520fa1e7e3cf8912a3eb47e47234f358e5a248c4e0815f0a9648bc2d6859b114e26ec48085350d9a26fa31bc9871eea1e5c4ec812d00e201cc31b814b1e6a48dc7cd91f4a46f04b47ba814b246e3cd6491892d1252166491d83a31e6948ee39f831d247518de4c38f750f2e276431b89231f36057c91746379eea18dc91bc12d074a48da8fdc83723f548be0388073245e366a31bc73f063a1cb449689291242152c2cc8ff911de20bc47188bd201618dc498523b867e1d6491cc7a311f148de39f831d02be0dec3cf8844a45f39440c68d18930f02f405f83bd130d359601480190255346e425837a930f044474389d9025a261c4e18d65133d261e91789d90f2e248c0af8d1b0222261a68dc797242e00a40a3814913b2006401583290256154468d52338da62732917c1490f2e2764096922f02be01cc1d28e829d1b15142734d1b818200b40398f351a36117423e846b1d1a198c742522f8222359449049878e5a261c915c31b207548762ef83a51219485e01480190e6e04aa7d7c5e30b593a1e03b8073240535961d2912c9a3701dc038807500e639147438d0d1ce612ec06a82ad111b00e402f914f11b91e5e03880731aca1e5c90e876b0eda3eba3cbd2171a361cb405e906f13b204b406080bf004201c403983a3073e07fc6948f6f035a06cc08885d10f2e27044e389bf1386152c2cc85691126240436889cc8f2f1cb403b8075063a1cfc896899b134a267c2a585990ad222343cb92298c4e1b12896c73f063a0cb4896833ea44f281c2cc8a02a44328642cc8a30a43b0e7c0ff83e2a42f01c403987750eee3ebe0d9814703693e6e4e08599138d3dbe03880730bae08040d94f3580ea01cc7448f6f06ea3e6a68dc39f1a3535960388073029605240d64d1b93b207fc837807100e606b40d9811102921dac2ee85d10ebe285c51d8a2d136a152c88e88351126277e2b5841314a5276603880731a3624944ec8149028e277c4f8875f0ed61db40d949df9a3624944ec8147022241bc4ee89b700e201cc39f8d65036617442eb89df13c2152c2cc8f349acb346c1cf892493b3346c492906f13ba1cc44db807100ea01cc0d6814b040227844ec876d074225ac3af89f10b323fe46b28f6f11de0ab445e49d980e201cc0da876b0bba27647d789f10ebf1d243af4faf8e6201dc03885991ff235947d788ef097622f268bc18d030e345a68dcd1b018202fc03b80750ed2371e73e86c2913f227c4894d1b936e346c6ce89f10e7e04b46e383a312861a743ab88ed10720cfc18c898aa42b0c1c38152098542480605f80b306293afe3d088e69d5b16642a58ebf11c138fe6e785669c071cb47014dc79a3636744f889b7128638fc39f807100e63ab4106814713c2))) (q (ReplayFast.packedGroup 6 0x1cb403b8075143e17242e78a310a961b1452086270da6405a2e4c4bb125a281c03f8a1f00e200b400c8a410862104c6af402193ae271c41f802085571e5c03880730b920aac490839f13d524863cb85c90e5a24943b288371262248449dc23720152496369893091f313a44f084e6855723e415585fb0041247e2ee84e6855712ec47c873f0e5a01c403a89290b3224843ac88ef105e22f480582b10556351a010c31d0e5a030405f80bd004201c4039839f03fe06cc0d68d290ba204444ca832d106e1d9436a8e4091f317ec396807100e648cc491839f107e3e6c4e08901112607fc0d981ad0ba204446e7483f873e342a2e4c7970e5a12ec31b88f90b9248cc4e087651b461fcc4e1815f0aa220fc39b807100ea01cc68c8e7900fe0a944df8e7f0bb21b5c1ea8156907f16744dd883f137e01fc0ca8193022207940a945c991f217ec3cb872d0976247c3698765117a212c47789251ff21724910815f2225172603b80730ab248742e449259b4617ec31b80c1017e02f403b80750aa217e42c790310e9a1bbc363491f8e7e1cb403880730d9e22f447787590b3a288c4fc8da30aa228d441f815f141a01fc68648f98f2e1cb425d859911f21cfc3ac88ef0d9e22f247cc59900e201cc91991e91d59211645e88ef0eb51e5e25d89690f2e25c4422891f063a1cfc0388029003201cc47c897712ce04ac08b820d123b36846c8818919c523e6396807700ea16643ac88ef117a1b244e6896f11f248a447148f980ee01cc2a4854b1a2a25ca422c73f073e275c4bb88450a96341c2e88972908b166403b807100e61d6447788f7111e22ec4cd85690ace0794088860b036a17744b784bd096a35823cbc969097618dc05f8071005601cc6d1897304c224ec47c879712d20c7439f863700e6057c6f88e67066e211247ccda312e60c7439680730bb6176448f896f02be27346f88e670eca0cdc68d4797923e0e7c4ee4789a28607b225dc63706e21e2448e8925128225a418e80bf003200ac0398261127612ec4ef891f13b223e41df83d30476259c3cb81111aca0cb46d1882d12e644040af837b1b1635741398e6491f324ec18e873f11f225dc3c58cf91d55341e03b80730a92152c2e3897299f301dc038802d00321b244e6877b12de1cdc4bdc4e909ce14d421748f98e7e0304059807700e217ec4bd86c9139a25bc27484e713c225c42cc88f893c310842a2497b8e7e1cb445e88ef0eae1a5c4bd49d992760c7439f89d912e217644b789cd1d55276648f893b003200ac03985631aca23e42cc8977041a35b411d896702be045c4ec8d8f04d6362247cc967022e0cb441b88f90eb1277e4b4873f073e275c685897712e216643ac88ef111e07fc4cdc07100e606cc0d685d1022237b44b944bb817e00ac130894112d2030405e802100e60f641e283d107ae266c25d891f1a5225bc4e6c6d112f512ee364807700e201d403981850f2e485c6b2877b1b4617644b9896f02be341c25d80a09337250405f83d707a20f14015826112d20c744cd891f0f2e044439688e120c20cb44b3499b80e201cc4eb8d0b035a25dc4b881111d5925064cd8941139a1b2c39d8eaa93371cfc396899b0d923aac45e895911de3d5a4cdc39d00e2006403a802b23f11e5e6c68d2306ea1e5a4c5c07100ea391c168494d8c7e20ce459883292933abc4a14925923a25ac4a4863706e21e244db894d124a0e7439f80bf00e201d4015807304c2250c34e8eaf11ea20344c5822d0db20b5c18383c507ae09ec6918797066e277c0c3818b19f1262e1ce807100ea06a24a4c63706e21e244db891d12d625341ce873f242e35944a1898b13c21e2c2e989490ef5262e4a18111133623bc417898b1a5f0c64196494d93ae394c4f0822d129a04444c58319065e20dc47c899b128525361ce807100ea01cc0d681b507ae1dd416b491d86e21e2448e894d136d342e038807313d7176c4eec1250369275e1cf8f6e93371cfc7fc8ffb0eae16644eb868d13ba27ac2a889538e9a22c24a7c6d313c925364a1873f131608c418c8ef3065525263648eaa924f174c7ba44938926125485d491d86e21e2431b807100ea01cc4cd89271a1634bc48e894d1b1a35946d185d9129e25240af807f1a11253648e80bf005609841eb83c71b7a057c4a785cd0b9635944a689531a9216646c94d2f80560a8400c823b1aa202fc015826100ea3b7c697826f1ddd34be03980751caa02fc0158261078a0f5c6974d51817e00ac13082a1016601d41368273062a3ca269ac72d074a4012687c69d0d1e2562685c0bf054202cc18a8d0a9a0f33dc68383371a1d220644087648f2f01c403987971a45342e49387790ed602fc05e8d0b1b3d2116422837a9a170a84038801900560f1c68583751aa208ec69a4d0b854200640158d0a9b7b02fc015826100ea01cc6f78e631ce239d419b826f1281352603880751b7a3d8c7968d49031609bc48e4d5185520a8c6a84d859062402a493c3710f12266c1508019005608ec4938dea9a5f37fc6978922924f0a8405f80b3062a3a1c493873f1b0a248a493c07700ea030405f8ec5124e1b5c6e34927924e057c5024ec58daa3b149138a349caf23bc417900a9bd70a8400c802b1bd64824685cd0b0476395a6f5c0bf054202cc038807500e634246f58e55055e0c547384d0b80e2) (q (ReplayFast.packedGroup 6 0x3f3c2388e749d77117435649c59b72117406380b500b227147e784711fbe14fc759c5d90595271623e89c49b73351c6a48a451b721a5651e86951389379e385832c938b351c6a48a451ada26843a89125138a3776477882f1a5d376e02c80571ea611e47a84dd99e3611e478c4dd59baa11e423d8fe69bab3f7c23e8fe29b7311746c64daf9b5e01646dc8dd908f2376a6dcc0591b5e37747598d269b5f351c22e8dd51492119c6dc8a591b5d36e602b8db904da25426eac45d08c611ac2338de7124e3acc6c68dd49d67015430981509d5b219c876904521de00240984d478bf6351a732c7230e3a164272ac5bd0bf1351e732867d0a56351c2358e531ca939ce17691a09cab351c2358e550a5611746a480c7016a015c01285451ebe326c791826d12bd351e6a48ead1ce616742cb8a55145235b44d887390ea227446978d47105939ce295845d1ce53ab6295845d1a9239cc2ce8597145239e63a68d6c9ce7031c05a80591ce93996295845d018e02d402c8e651ce611f473ac5451fbd39ce22e80c7016a01642a28fe29ccb11ac236852b08ba031c05a85451fd93956295845d018e02d472a8e6508da15146f24e71905e0cc2732c52b08ba031c05a80590a8a3762731c5d91ee9395622e8d490d59394e82a875a9c97392c23e846b1f55392e7d3846d1f71349e22e8a489a27344c725818b1a4d344e0c681871a253906868812e9c3b1cec3bf4dff89521afa6f7c6db012a13aa3ccc799088d37ae1f884969b9f070c859497f92fe26c411b8a4e9b8b23bc6dfc82f065536f600980051845346e1cd8d1a9b4300fc02f8d9f882e364e42e87a885571b4c1554d91937209344a24d8f8f4e218421f4d8d804e005c21747e187da1f826c5c05900ae362677382731e65360e02c80550b21359606380c300b201546b24d7d8e9235b602c80551ad315442c84d658b2235762ac85f89aa3217420a4d49a0f6031c061805900aa17e43a485590b21351e7ff8d298dbe1dfa691c3a11af9346e2e881750361342e13882791d6534261cb83e49a0f17443bd4cf99b8a09c46d84895912a447267bc26f04da3bfa52cc017004a0902524c0c7016a151251dc77323f128d63d6886708ce46d2518c6bb0d7a19d21d6c1bf075928b63c78252943317440db4a0787da118421f4a058426280e177825294031104057825293d714b48c5888693bf410422d49dd8a26116a4ecc62d0d8d27563339196939b3b0c1378eba938f1bac316867493870bec160831493830c048d849bf89a626ee1fc84b0936f16ec84549a5a10a09824cfc39b2039266e2d3816a932b072c3e3497b816a02cc1fc8051006925de2de859292e70b9c12c4971839204ba250c5cf09421f024b7c6b70e5125ae30d907b201125a607f908a92cf0e5c6df494f80aa252610681509283015c131802b019d24ee47788c10c7924b61cb877a92571544494c7510e5124963c5904c92471c2438591f691fb175c31048f983a63f2246cc1b30362012404d48cf895213a241fc87f118d1e5e36a807f0d07239c43e84c68b9341844618fb1065912562f185aa89274464467440987421b6c04a82d6855b006c8f64281809a027a13fc07700ea38720b2c7331b09028646188d880fb114c33c402192c61a4c5294015802a00844f889b70e7e2524396896b129e44a203dc40900c1005625d807b0f161d7c03d89d70142005425d8983127201f42ea81651476368c2e4416593ae24e40af898300ee01c400c8075005601cc36b8a5320661b1429a862d140229643528683136a090c11b8e6080fb01c40398a1700fe01f43cb8a3a80fb294c50b80bf017a01c401680191b4628b421883bd08260e946b4407b802a008425d82ad092a285c6d18a3b130601dc0388067003201d4015807314a626d412182371cb234cc7868ef102c6059403e807b04fe0a04249479782be343224ac0c1016601dc03885d90dae23e2156c0150042260c050831d145a1cc415684950d9e01dc03a86d70d8a189c31690170e8a296224ac07700e615242a58d1514750ab606080b30a8612ec00a80211492285c516802d003214a4529843108263e7a155c2330c89064e29386fe822b3d2c1f4411380560982050c01513aa008625d8d9c802b12ec31b80770f2e0aac01080a11246271c1568d83138248cc396807100ce01d4039815f0eca23fc3f990651ade20fc4df807f092a342467b819503260a0408a8113002a23f241fc5d50b910ab66d189c302be01dc038801900ea01cc7398d0d00fe0aa44df922d1cb1028631b84bb0f2e0aac01080a11b4620fc1568a310d9e368c4cf872d0eca20dc88e8111124308340a942ad8e5a02fc0388075005601cc0af831d1ce634346f882ad0eca212c1bd833704c2399a41fc9250e7e1cb48fa45a9841a0fa2050c79705561cb40508a410da61d9441b893b134902863cb82ab097600842d492370b9202843bb878b097602fc05e83bd041a0f8a050c07700ea01cc36287230b8e02822e4c07700e200b400c86d712f516a63cb82ab097600842e485d50b961dd418e873f0e5a028403b8075124a24a4495854b0d8a189c80b40a1863a1cfc39680bf00ee01c403a802b00e61b14313862d04d2028441f86d500fe238480b8d0d118616a450c8a350d1e104c31e483f9c82280c80b854b140917263ba831d0e7e) (ReplayFast.packedGroup 6 0x3f6e1f684429fa703ac04e4fd18546437a516cdbd1459394628a81e10bf125ce10b89729a5b013c0954c35986a34b47284fc181e203b430e4f878d223e1a344c6910d121a6c5f44fa988ce3f3256bcfa90d0e1a7456b4fa995b21a2c5e04dd596962ec408b8a848c1b18346ea4f899f0e2efc34e8ad49f0f1a7c34d8af6959f104c2088ace9c6700e47194f7f81421c024dbc10d136d3dbe3ec81349ecb084c17682509e671de43ba829305b13ca615e915c9e0b154c2e14ef783b624ca769c72922fa39d631880349c071664701449787de12d424b4e558cbe2772719c0d3242538c61a58d6a9b1336241378fa894cb143472a4a5d8dae18cc25386be94b7296c52e8a65046a29aa52ec231046629c252dca5b14c208dc52e4e0d8e9a19d26f0c21904d1376e14a82d29bb31b7c3c08913107a231419e870f0ca136be38e87170e46421417a826282d7459c0b54d8d80d603ec0e190ba9b171b4431e493b8e7a18a449d87569407193c5014d798bba06da6bbc7a700b935d62ec85789a83066c04c45678a96159a693c77f20021d6268cc111124d340e2de817c9a0321bc24c4a49837a29223c4c1bd0f11135e06a8d02859f135c088894f059d30d60c681871a310b3e22e80c7016a151426b82cf08ce118c235811108ba3f5c6c68a5980aa01642c680c701863e8c2fc4a4981c242c23c6c71f0e4e0da2337c3a31e45185e27b83f1093114fe07b81308857072c09842cf80b20b3c7b7845d1b5e3f4452442cf9ede135c088845d018e02d402c8027002e0f5c693853f1f1211e47c3842b00b20b3c6a980d300ae3ccc25986170f5245dc52c8f048c2f034c02c80551c36015c799803b00461ed4041808514b206140c58d8b1e0a39ec1548f291eca1e348aa83371efd14fe22e8d271cea3dbc26b80590cde14fc1678ddb04de0b8489e87a7218629646ec82131bc2094a29fc05908ba031c05a80171f82375461a853f232a185a337cd0101ba0f5c01d845d00b235046ed913d0f4e1ea486887b514b219bc6ba84791aed19be01380170cde35ce259842c9a83044406380b5004e005c6a0842b8a7e249c2154d419a8229646c54d41899212cc06e803b00ba1e9c3d490d10f6a29646a082e10cde207c6b9466f80b2009404180850316138c15082a50cde396c6fe8ef69ae701646bc8d73039645a2680c0dd0076016422e805700aa005c0128e0d1c6609bc23c8e3100ba1ea43da82cf1a023b4c259808505420abc11f8e00859f39d406380b5002e0b3c26d91949e23072c097466f80b201547008f1101ee19ba693cf6f00b23f3c6938fd18c2641ea7e6cfcd08e211dc7f14fcd9f9a11ec7e94c3588ba01646ea8db91af90b161628c349f9f3f3c23c84751f993f3e7e784711fbd3f066ea84db1af93ede23b8ca09f6301540a84fab8b9e139a794c05900460b8417682e71efe45547b24d8b9e5201646c58fa984da3c127b7cf6f09ad30d600b8c349f4b19a40be4f9b831a3e6a7d0c06d042e1e427cdc0d501053dbe02a91489ec7176c7ba4f5f8bb215ea7abc33302693d5619b88ea9ea71d342ca44e3855e02121ecc3d909c53cb642a85e89e37084c1284f19906e0cc226bc4d70bbe41ea786c7571e0341c41964ed181ba09bc1708e4b90da42c43d390ac9b5f36bc23584671f6936be7d384791f4935f66be8fcf08fa3f4a6bec47508ee3f9a34ac46308da11ac7ee460d88d6119c2368fec89af11746d786950f16135c233846308d618346be8e4b1f6a0f5c3124e4b88ba119c231846b0c1a3b443c580551c9636e43bd8f1907a2055a725ced1018e031405a8fa11e5a1502306cf011fb618347eb4d7d89ae11ac2338daf0d2a1e2c6be8f0d1f6938d610b82449afb36bc34a84d708d635f478c846d00b2015c02a8e351c963b6c7b08e3d1f2e036c0de826f05c246841df8fca9c6b36bc34a84d708d638d478cc613029a3eda779c3311ddf20cc3224e3588ba015477981569afb1174231846b1da21e2c71a8d7c9da339d46534e3588ba031c05a877b0dae15026bec46b08da118c233845d1fda35f47eb44d79b5e1a543c5845d00b2135c71a847508f23f3478c8fa49c6b016422e8fa71fbe11c478c8fce9a8f0b9c87444d780b238d434a8daf09ae184c76880db00ae3d4c6a380251dde45dc64d8f1a9ddf015402c8e330c263b440de80db234d3b9e3fd81ec9c6b1a546d784d70c26015471a81569da7031c05a85409c6b11f423a86951b5e135c309860d0f16117402c80551dce3b4c71a8fd3196e036c0de8db90ef6015402c8e3500ae3d541df8fc105da46841368eef1e3936e606380b51b713d46136878c9e5b0f4481683149dcf11747794d419e52037402c80571dce350401e82af24222372794c30704de362a26bc78b08ba01647f28fa908ea11e47e88fe109ae053430f4f23a0fe449278ccf011e1b05343124f01804e005c2b885d508553bfe2f590209de70dc43564ef18aa2256a777c02519353b7e2f5817c9d8b0e7416d4ec3837a07b273cd1fb1a5d35f66c68e791afa1a9273ac027002e1cdc21744d7804e005c26b8571085536e626c85409437031405a8314938b0c7c1c74695938a351c6a48695148927166a38d49148a286c2cd89c508ba3634231846708ba031c05a85451fad27166a38d49148a117406380b500b236e44e28a1b0b36))))) (q (q (q (ReplayFast.packedGroup 6 0x4b4647a88b50ca14b3e28c85df0c0901f63a6807ca59b114c24752cb863240ea964c36b1ed94b1e2298e0c9d9f166c2068ecf0acd415682a8758a58b06c40da80e7013543ae0a090ea9f5f152c7d752c38e861e02960c30b25450ad618582b49bb31d0c6ec52bf9716165c5bb4da786321cfc19e4b47968e2d345b0859716ad2d1e95f8da70b3a2d1a95fcb490b362d4a95ecb7d0b362dca746c07100ee02cc0608e8c9fe33fb476d86011fe14aee958838ca5731d0c46a52b78a521bfa422c72d10894ad61c7839100ea4ac2959c07300ea0e42958c325064e00d2957c07300e206d27f4c06f1fd140ee399903aa55b047485281e8a55741b419652a984060f92953d2a70b5915e62a487110af14a9e0ad838ea54b08c419552a3a1724492950c5db0595491636f86870dfd15e69228578a53f056c2d8529d822244ca94dc23124d5496639f9258a53300d41928ed2a52f08dc34792958e76404e892901311de1c3c6df52938092025a948c5e321f94a3e0888f74955708dc11a8aaa8c631d3c3188728a51b08dc11a8ab09b2f1cb46cb528b8e4a0e32893d1270eb14a2618f892aa5071cb44709061250634ba943c05108594a161188aee929b25341985283822215d2940c5cd0aa6014c0278578a4ff1ccc45e527d846e49ca93dc31f072949e636988bca103177484052778b322e1a93ac7150e2e19d2939c23115c94456314873d222949c611a8aa8906720cc198526f8e9e0d927fcc5bf0e5138fe3988e3e9b8b37147fc526d8e9a114c2c5525b8e7a496a935c319065525962e8839b12c93c6678c8764a4d30e5c18f83af071d499e2cc81172425499616789b8a4bf012c04c525d86324972463c8c7119220dc449925f065d29e62cc8a78a4c71664909c923242549864808831065a224c92fc7110ad539e639e868d1cf139c608b89231ce14976116832aa4b71a043ab493b8da224ea859d0b30ad549663998d96a4af0e340ec817ca07b40f431f4dc58632371292ac09305ad494e3a68728a4a34474196831916d9493e0af8a849ce339c43ac45c98b922382926c6cb12753a862ec84271d41492e1ce8d70a4931cb43978b6493ff0b3c4ff52478e5a1ccc4d84dad82b636b28d3c6cb234d4916088832c8a6f14dc06752438e6a1e1c3bd52418ab600d291fc1410b1948f60f880cea47703bc0d952378e9a162a919c74d0cf541ae8358c4ea4571ccc915522d9126231a838d11d20e2449280cd0191add42be3438d29122742bc48952298aba00d2913c7230e3a162a910cd2f20da1e0290ec1d7242f04140be52138eb242ee477882f111e42ea908c0ef0a89379e45e88e111de41846f387569e273c4c0cb5209822e0cc2694c7411a5147e613586509ce339c447751f7914212528fac54b092947b601a832723d3157439451b7803e09028dac31305b535c639a8d708a8f151c3ad51b1a0fe1d628d3c68f1089465621184ea9bbb37747fc518b8632045c7808ff8a2df1cb43988b56a2cf1b7c8a05149839e033a8a1c8bd11de44924c6c2cf131944f63478a86a25f165c2cc8a86a253165c2cc8bbea2331fbc19850f7890619ec35350e981fe04aa869c501213930f661f8cd10c02331a61dcc3b0bfa180c61e50bb8ad242ce388832c99971cec6cb4c3b987618046654da78b2e16645a649eb81be27aa685c7431b4d31d627b8c74881709c420547ab81be1eaa49dc681127528ee3b78a3a946b037c51a49cd9a16273282dc5591da9403606d81e8982f037c60b49078396241a0d5c2ed03553ea606f905a856f1b2c15b4ddb8a323ea26bec6d91bb5138e02184e28d2b1a546be499b838e266a467c5cf119d24ae39b892a9d4703ac75149af840226ba802c4ff22dd3e0e06c8f829f3703c487b4f2985ee44ba141c2e90505242e27b890a920700e44814e838e5a40124b6c5d112d937be0298f28892f13bc24b4a6583b629926d7c1db1a0529664938a589b0f01047cd4a2f8bba37ba4e0c1dd1381287633f90d2936f0c0c806416181d6058246ec0d311b9268e0ed89b6933b196c6d749998f0e1d7a4c9c3711b391ece0ed87b2866b012419a480185f620024c7c42d0ae525d63278a2c92db05d42e2496582ea170c393839291bf01ac0368dac898b145417f80ce898714a430242ab85561ccc36491190d921da43ba82ab11be01a40378d87098a130c28c913090ff083430f42b9846e0ae2262c8df0eea1b24037806900da1b644ba8a3f046e0ae440e881910424184832887f098a101c2098a1d12ca15e4088833092cb01ac03785490aa616c4517495b840e23f249ec21904c1237e46f86d71415237e49e86d911bd24f6364806d00d208dc15c88230e661d9246fc6d712d90ade11a8e8285570aac36c8965061624f2155c7690d9224f415589b30db21b5c15b89651352264c40e82330d26230c51386450866103c7fe898e85570aac49e42b78d9201a403690b285571a74364806b00de01a403686d90dae25944d4899304660adc40e88191046230c83288df055618fc382840708261c3429485b11332268c4ce855312b542ce36c8965135208cc15b50af91e24492856c68504661b4c513508785ea099a826c02f00360902816d1b70002003484c501d84320992800d0870d813fee38290af0eb53f9e06e8a2c9fcb1c9c1b24fe18f4e017a7efd0a900bd) (q (ReplayFast.packedGroup 6 0x5ea1e9c74907a61ce44d887490ea2274418c89ff1bae29645098111149e1b4481d473987a61d343a8871f018e030c39c82cf1172273c4fd8dd720f6283c2fc85cd14961b4494148b98e3e1d341e98739123222e44a5c5d90ae522e61e9874d0e720b3c45c89f30d9a0f4c3a8874d0e721c7c45c82cf13724a0c06380c30b9a17e483d49199172101c167924d13ed22e63a880c70186375c83d8a590bf204444be840711720c6448c8a091e02496a48cc5cd0e3e1b3494148b9937a24ec4e44739818e030c4d6907b0bf225f4203898d1bae264449d89a687a71d443a48951018e030c83d85df0bf20f4c4c289b1132e166439c872100aa008c00b8935236207941d183a502a222e44c443d3818e030c83d85f90bbe1d343a887390e42254402a8023002e24641e989cf144a166449a91b103ca0e8c1d2815113ce22e609583db872e4c0a1e9c2cf07a641ec2ef87510e721c8402c80550046005c0a88111025606141cf83db0b3222e43ac8a450c0a23bc28c888f0ada101c2448d9087b7252c3468f2320e20e8c98189da87a741ec3a4924700aa008c00b81ff025605541e981e50bbe1ce438e871507b624d44a5868d2286244c36486dd271a1dea49ac599224d246606380c320f617e43a48a2912321d243a889d106321d3452a907b0e2a1c8402a815102aa0f1c1e983db03fe24d408b903b13da1b241c785b70ef524663a4875113a20c643a68a5520f6177c39c8023002e04ac0c281ff12be093451e83410f4624646944a3d859e295406380c500ae28f437786df1d79291602b80551c223ae451ec0db037a079c3fc910521b2017c001813093db274406280c300b2015c4f683bd223a0e944168db51b9a3ffc327914093431c9438e836492a325444d08a3d046a1b2c6a48a450d3a4a529c7c3991bc54e362da86bea71738dc14a928aa5471a7418586cf254538de36c8e36a71319cc99f4a3589e228d23dcc0950f714c5e2e893169d3b176c74e495b8f16256a6bec3991af9138e06b84e2919f1b5c4674f9b89063e6a4bec5cd12f94926399924893d31e2c4f44815837e2052870c64f21c2280a9c3c471007e017a403c8070f5a4e1602e800504a5426651a8467208a23cc008800321314e0e0358dcea4f31cbc93c538186260c44067537f822e44729bec0ef22211fbe3f7911ca0ff0be4890475ba0fe1d6a9bdc5e320e94de615e83e4a36b02248da53778d82200433d4e6d9cbe3a447368df904da39ca9bac07100ee13a29b9d341268d04e609c8364a6e3050476a936f8e4e3de29b6c71f0e42043a9b5c08b09cd4b6e9588035023e05c42ae92daa66317449985369a17e1ea29b3c39f040e1f929b2c54b0ad54d462ef861ea6634cc42e387c103b6033a95fc74f0cf14af695e92bea56b00d40b892b4a5b704ec08751e9a116030c01a4f278ea24b6a6e9cf2704da3d820cec5eb1ba6067430f4dd38bd6374a7b4c74d23d13c26039807507253c1e3b681b69a6f34dc78382a51df1356603b93509a9b07841c74d399a723da46ac82a91e1134e669c82a3055e353269ccd39054a3bea9b1c5df1ba54d869a089298ab224a29afd2050b894d7617982f90d813e0e0228f82a6b7055c0a081dd07794d660ec908aa6a30fe401a4ae395c609345eb4403880612c295ed2bd0b3a4d429abcf7b04de3d0a8b7c73322dd4d560a090831ef20c041314f978a22116a76dcedb1f2e38f44758f60a6a705bc2e1535196e22dcc2cc8b76a69f00f460b534d8e9e4d04394534b8076017a15dc6d505754cd60de90b099ef4cd467b8ee2a69308c4805410986ca042439453478ea247a2587cb110b322c3a9a0c321268147fe02691fea68b2c54594859716414d0e59485e316494cd61399334a6830c8c01a4945859e251299fc30304c5400e39d90029a4f1cec69341f182de07c40d84f7d9efa09bc7a3533d8ea215741918728a67706dc0da81f121154ce609f81e2a1071d44841491f812a247a99bc14106c10df6399837ca57f4afc5c0533599ee3cc291ec32922f907f60fe923ca66709e41388f308f7317743dc53318ba21702997c55b08094cb672b9124a64f149c993532b906e1b343b25329811206ca993c6cd1c454c960a08590a647177c489c9131c393b361d88ecca64305b41c8531f8db2175c492531d8742022418982d6929b08dc4a6531b8e9a19da98cc44b091d3bbe777832aa02708dc809531782ea171a719c2af1c654c563488b4ca627114c24648fd8bbe23f2985c41326154c1e0889306a4e308dc9385311a5aa23fa987c86f11091a8e3a387870d454c364888780a61710445d653098a6a189229cc5390a62033a3d2c5df0f494c1e03c81b6a60b1d343948e758c5e39d2953c3a3254d4c0e0ba838ea6031c442d651b18e7646c297fc05324454bf61d19074a5f7156c31792528f3b178c3ce8fae9c1b1c9470652f9a0ca433a97bc6810d2e2bc297ac0911af14bce4618a1ca5e3056c0d852ef8e1216b2976c0a10e094bae0a4814b036114de297853685ab016416a52e9a4d608c456a52e78b1e164428885f8a5cb149c25f52e386062692801d0030eb14b860658542a5831b3c34386df25814b7e2ad844b0809332e3968ccaa5bb0c2c38052db8ab61ca27fdc69d06163fea96cc4911add4b5e8518862a5ab41942d65073a0e6159a969c04d0369) (ReplayFast.packedGroup 6 0x17ec1b881ef0ff244149db4e178bf60dc406a81ef0ff2441470b4db78ba61e2c0f2861f1dfe18926c4c1e5124e0dc406a85fb03de1fe43fb91050f6a05243c585d30c4a187c6c483df01e2141c70b8541096600e40414d898f16174c30f80fd0b0a01542b7805100f21cdc6db839d072e0f042c38e211c524d6c1da8301247a00d481c803900ba36249db808108d634e2714c141002936de3c585d30c4a187c28387370ef60fa426c8db71c2f11749db4e13873e06ca705d19b053d381e28685bd1375146e0ec83890a35372e28689ba8f1311ac2368de886e30dc4493440b8b4a05f21b8c371030a0624205845d276207943c585d30e6e187c28381e10f12372c1cb892d07d237d407f8ede847f0524028845d1c0e08fc01c80d51c1611ac761805d03da386c70987af01560a94415830e9c1700e406a805d03da1ebc05581bd1056387c70b82a5061d381e01c80d50ff2441402e805108ba08fe11f8dd38d8e0ff4216423f88ba148476986d90cba19c42168033047e3624235846d1ba537d60a4845d09b2014406a85fb1bea06f40f687f9220a38ec7034dcb8ba61e2c205818506e2079430f8ef71c160efc70c85851b9538868cd8f809b9706246e5846b1d0938660f281569c1f45cc1874e0b8ba61e2c0f2861f030a3bdc39b93b10816117406a818906e2141c3c480510bf61dec1f484d9029237d40de81ed0ff243647054e0780a2117401c8e0708d6383c21680331935381e01c805d1cf6381c13791531cd1382e26c81e10a0e117409a8333077a02e42a04df588ba38ec6fa4789878237ca1b8c40b08ba06240c281e50f16174c1b883e3072e249c30f8ef713321ab470581e502ae1614742437183ca1e2c2e983710c3d0f4617190b486e3249c3c581e50e6e174c9d8840b08ba061428383d107ca0e5c77b878b03ca1cdc2e993b1081611740c4850707a20f941ce85fb0f120dc2707ce7f1bf2397a6fdc397006a0dac25d437180a2117406a842d00660fdc9c88371029237d40de81ed0ff2441470386ad1c151e262b780510f16079439b85d32762102c22e80d50312141c1e883e5072e0e74167841f0f120dc40a4836b047a1ab400a80351c1637ec23e8e991d22412c0df90851cd937ee7408e931bf63a6c7aa904b210a39ba705c46b08da3aa23c4c45d0bf603d407e81010f12141c82590250c5a1ca23c4c0d50f1237d2703ce5b1cf600e46fcc27300b937d66fc846b1be90f461e88df38ef613646db440ba77a1ddc3c581e5124e062406a85fb0ac64ed46f983e90292102c6fc93b7121b4efc3d6440b83ca1e2c9de87771be60fa449383e50292174c30f81e1074601449da93b109b21b242ef818500f201cc07f893322aa05f46d783b106e216942059009121a3c84168490d921a4eb2205c0d50bf6009402b80591b72121464d93b70f4e1eb488587fb1c0e07b42058e1b1c263974700440b8072102a703ce211c323974703440b90ae218405680ab0816110424e864d1c1d102e00983f10816383a6f9c5fb01aa249c9da93b1277a13643bb85d30f16079430f8507031203c42a0848508fe4edc3d687fb03da06e405580ad037e38a46f98073235a4eec0a483c51c5a382c138864d145937ce3fd81ed037e4f041e28df2a7834f047444e298ff607b40df81e51c524f0474c4e2980e64eec1e281491c514eee1f1815705ee13729dac1e5124e06142fd8563276a03fc2e9878b0c3e36bc0ed8fa4a76b06f4096818901aa4eec9da53c18ac64efe44d859ea77b1e2c2e980d503120794493861f030a1cdc4968ef70ef617ec2b193b70f5a1fec44d81ed037e06f49de859f1b9706146e553bd877e37ce0a48df2a77707b43fc88990b3d4ee61f884f708814ede01c805ea76b03546fc8039037a22e645c81eca7671b3c3658b12a76307943c593af8ba618929d6cb1500fe2eb29d3c01b274d4eae18e837aa753076c0bd518199c2336c8c08cdea74f00c4216523d806600c491e53a5837a471409753a38426094a3dec85f0f79328e0718ca2a743088417d8260a73f2f945ed859917d14e766ab84412737003400982449b8711946e153998a0213d43025397895234529cac30304cd372e0c681891b963bdc74453938282055a8f3c05323ce090a9c8c0530485227e31784570cf11e0e44f8782a71b143425853698e4e1c842c753038bd205a485f88aca52f1b7c3438d34a49b1b3c94b5247974a0e945c351b1916a24528a1c55d0b214506339848ca24f0dac0ff83dea1b71cb48a1482581ca13cc412507b80a6356243dc4cf10f5419e3c3875c9fcf419c2d64f0585c23f9a3cfc7430f3e41d24cfc6d7133d3c065fe85050b153af60e7807301de436a75cc1cf02f538460cf817c9b9b199c3894db5807603e40c380db02d24da402f4d91839614fa52cc4fd140d29562788a06949701d417d80ce948b13dc1f8843e87eb11d425c83f484530a7c11486be947b17fc0e0900c945304146d747cd80761f32512c3cf07861dea507c3ed08c2159420a4a0981d6140c2678099003e12c24fdc5290c1127de2e68f04923306fc48c49f381ba01824f6c7ad00bd279e3168e3689271b3424949db81b640b24e7c39b071d269e27f821321c1265e24886be9323045c6974951863a0cf248cc0db03ce22e6883805e8e93118c7ec47398186008c496877b073e))) (q (ReplayFast.packedGroup 6 0x5042c58b7d06321cfc6e88341067e091c57183a324660f9428a93811cbe2c6a5ebd3e30222054402a812d02261dcc3b387350e6e10d49ad813f028218dc9f48bd917aa2d4c5be873f06322f5c22c8dd1067e0e8c1f29381249a2c6a5ebcbd715c618a4329834111a31e8c46853e98e6a30ec9f493e7187d4fa661d87350bfe33449f3c4830d594f961d1879ea6b704449ad53e3822205443b387710c3e17ec39a858527c61ab40898c3f196e00ec06d846b121a017a9f1c11102a2050431b87670ee2187c2c286250a0e077c2fd80550226117494a8d830b3e226c3d6896b187e00ec87bc0db00bd25ae38b87730ece1cd4353896b07ca46b417c923292d71c5c38a873512d60c0487b4baf8e6a1cdc5a38117225e2a642cd8baea7c31cd435653df90c2225a9eec23516394f6e1198afca7b3114c35353d78e761b2c8955373a39a2912956c4cf01d6140c2a042059b064dcc10287710ece4ab4067496b8ee21d9c166830512d54f56655805327594f4e17782e119114f461098cc585c2094a5d7cbaf022e2a0a61dcc3b198a30e29e7c5fb0a85216e430885a998b17fc3018cc4a79b134c2185325891a123c99293cb89b632729e4c47f090632aa527c735149e2a729e3c73516ca045c54e453f839214fa721c6291c854f1664a848119154f0e06f938683f31dc43b381f90be6187a9e0c117150d4efe3b8876703f2078430f4f01a6e6258c38a87191e02033a9dec7350e6e2d1c9a2823727772f748948be6a763166c9d853b5977244a45d853b18b3a2f529d6c73723dd4e463478bb0a6fb1cd439b8b81074a2e7a9b9c7150e3207540e8858ea55b17c44b54d8392c61dc43b3861f0c4a17cc8044a4f8e6e2a342cc8a948c6f1c6c3b9863692c71c5438c8d828c6f3c2431b4113a55a293c4b1859b0b32044c956873526e6045c52b53738d1e298297bcab9022e297a089c1110e2a1c6497b859100aa4dcc08887710ee64abc33e8735022636229b9c68f15a94bde3b8876725ee080430f935b8b0a054297bcad315de114c97b4963949e1cd46c48735255a2af408b8a6312be258c33e81131f0e2b62089c1110ee21c5c38a87730e32114c2c8858b0cea19e409f8112949f1a4c52752ef8a2a162a8e7c7710ee6473a527c7351f0e4ab433e81110ee21c5c38a87730e6a1c6434e8b65149e2efc5298117153a4bbc2c8858b03be4bb433a8679022714541818113264a07f40db532581d6123a977c45325db1cd46c4411380aa050408952ad8e6a1cdc95686930d3a2f72956c7350e6e2b943478ae8a52b1dc43b3853b0417082c3124a0f808e283a91ec4590b190da63a78368a4734c6c91984530d5948663a183a5211d45ce36c90c78c5a1b0285ac235265941fe07f8dae8cf71b049d0867aa0270c044d24ff99a2a3e2e77b85c09e3b1ca433d90851e393cde14890509e43007490c4f1d86020d4c1304eff8092027a70bce171ee93b4e11a92949d534dcc01a4e9b8a2a41fa74cd2ed0c8925b6254896c9d270e9439f868d12a248e48924e918a2a14344284d4d83b63532742c5590805254612689509d033a04137826d1e153a0677682731e6d39fe27884f51f1539ee06e82df23b539be17190c69cdb00cc0158025003a0e6c95d4c9b8432326a734c3bf04e6383a72fc73b0da6404a72dc5511c931d449924e458bc63872716c0f7037a4ab2714c5cb0bae05f2710c7750ef20b5a70fc5511da9386e49385d31c2f01442b94e05874a0c741bc4df39ff20e4a6e9c73f1d5d34366f98dd31a19380626780491c2937ee33f86df0e8223526fcc07505fe4df26fac7730ee206c26f9c18d1a1936ae176825692eb13fc4ba4d9f807e0fbc25c8d9f1b4b034c0304d9b8bc63ffc83292ef0efd34962078d8a9843186c077861e97e31cc445e4bef97e230840c68bee97e3062c0c38bf09a2334440c581871a493446688818d1c9106be0d786ee9b2b33bc6cd81891b5534866ca81891b49343669081871a19374e0c58e449b132bd46c48af70cfe2be26dccaf7157a08dc5584db7846208cc5b24af58d3a1a3c3438af495f72bec59c8231160d2bee11a823315f53626349868b17d135165298983046e26d2402c0d5031a361c40281ee8227044c06743fd84de35121dfc03d1bf10d3613c8064847f00f402f4167869a174c0b387370f161dec0f289271b1236dc710823f077e0f7c16783fc9ae709bc40343fd80a21b141fe8635024237ea1dfc3bf02ad0dc6133826306a242121a6c1670ba61cdc492878b01aa0dc449385fb03de1fdc3da8db71c2e38844968051059e04841a6803301aa35ca1a6c075006a0a7c1fe82ff0d7d08fe2e9873707b2055a0b3ce291c42385c6db85fb06e203540f787f70f6a42fc6c481e50f16174c49386250c3e141c2b787370eee13646dc8df307d20f941a68373075e15040598e2d1ba647c470081671bea03fc1c38389047d380670f846b1c35374e26c850700a20dcc85f856f01aa374c6b58df502ce38142358e009c5b01447904dd39ba63b5c72d8e2d0cba164272dc7b51c750d362e9878b0c3e1ddc39b86250a0e37cc1f283e90ade0d3271dc039010138b603c8d3908fa38b21a6c4d90a0e0d342a04e2d88d63c721a6c0b903c20ef41a685909c53385c1fb892700a203541b885fb03de1fdc3da8d73807235cc0414e2181aa) (q (ReplayFast.packedGroup 6 0x2d1c2b280550ee21dcc482833b068206dc6fa8d23011e2ae40eb8273089e112c9c0843118f5241650f8119120a166459b873f16ba2ae43658eaa920b1cd408c8737168e04440a8863702b2287c0f7891908ba08b402a8b61157a04ec09f826d04e624143018c2f185a0c44133864714dd24163b9876f1872320c6338905078a4e846138bd705b129be30180df0a4630cc11f893ba39a111248cc7350e561664468cb65157a08cc581472b95722d741198afe83df046450f85650222054408987350e6e05040f7823d18563164625803b01b61cac5a3845d0902121402f8c4d18a61e9c3d8860309e221844458b6116ba111449d8dc28e571dc43b38625090a4f820f7ca1f0aca04440a8805502261dc43b3863703de189430f850703be4e042c287670ee2187c0ef80550e6e19bc9f08cab18b2014c74a842e8cdf1d9c3b98b0507c907be08881510e6a056408c8a1f0aca1cdc5a381ef0cde1cac5b08b5d166e1cfc5c2472b830a04440a8863702b2159402a87150ee61d9c3b787190b3204ec09f858b0e562fbc90b85f527020f9471882d68e571cd455e8185264a1cac62591350096090463d8219153d1cae39a8abd030a0134242872b185644d41208c2f043209bc616472b830a1c5c3b781870c06309c6298daf22c21b12337c5650e6a19bc537859914e519be31b81110ee21dcc0db8df51a460224047803b123107be39a81190e6e2d1c0888a1f0aca05443b8877300760cec0c281ef036d0cee08c811102a2287c08985650e6a1cdc5a393c906822cdc5b0873f16ba10d431b8055025a1dcc3b392f7027e113c229938116be0f9412686290746194c468833a8683161461d41ef8e6e348c0478585089610c45714119943e1594088815102b2044c3b887730e6e045c08c8b6f0c6e1cac1a081b71bea19bc54b81ef1a46022404789190b0a2b8c1fb843095c7312c6548c31058e09040e08c7b0432209c54fc26f18c1246602a87150ee61d9c38c858b1232312c6188ca122c20b1c12080db18e20f9463d821908d60b7c1668c61157e32b248cc7730e6e1dbc2188429006611741208919078a38c416941ef8e6e08f46158c591896036c8ff804d18a645b43018c4d03de1fec51a4a9782a237d40eb81050ee61dc40db86370e6a056402a87170e2a1d9c38c8a9f07ca2f5c5558599277a2b8c2c58d1b239e46bc16e82f924662a5c35391ff091d346e38b876f24992b8e2c28ae297af1dc438a871b0ee61c649c082bf071a422c2fa85c10a16162a54fc22d06321c543b9876f0e320f1454f858b15c635ac1694ae39556166461d93c927792aae5559285164d2a7e1d1879f825a177c3cf4a97986231846568ca101b611ac527c26d12e919be082863700aa1dc43b386250c3e2b8c07585f10bd63b349ac434196de1cac088815102b2287c08b81130ee21d9c1a08a9f149e187c57185df0cdd293e08b8a97149e08d497b4a9f822e1cd452f93c6952f1cd42fd8599149e297e11a8a62868304440a8813f063218dc39a8119022e01540968a5f0b2e16648978dbf10761d0c39a8a630e2e1c543b987670e320cfc1a083a3048e09341f2891917ae2a7a52fc319022e04440a8812d02b2346c39f8a971ba2297c19f83a315c5346e18c8735025a1dc43b38a990c3e2b8c2ef93e4952f04440a8813f0632056431b8119022e015409687170e2a1dcc3b387190b361cfc6e8833f06820e8c123824d07ca2b8c48c8a97175e2f5e11e845324664bbc9c04b858d9640425b7c111167f05040a84a798ee21d9c39a86252612136c3568caa907f1b44263883f0c891cae50f81130e6a04440ac8119022e05443b887730ece1cdc39583e516de2b8c95e8a7915822e1c22e8b3e95c71d9c3b9873507ca04fc09d863700aa1dc438b871b0c4a187c07885f10bd6475c9c091bb235a0be491c838d15c6422c9758a5a96df1dc43b987350bf6165c2cc8a79158a2e3c59fc1b7046a3d3448ccc2b12323122395c1110e6a045c2b283a30e5617ec2cc8a79158a2e3c6fa823502b6440c5b78d1b170a3ebc45190611186190459ac70f06551cae0888159022e05441e2813f0c6e046402a87710ece1cac30f8585160a4f8461f8cb701b611ac02f910703dd2c163b387710c3e1894283845d252a360c16682dd12d60c0461f8cb718d6334c64380db157f09bc4ba472b8e6a1cac5c393d7171529e653c8a7c943f04440a881130e2a1cd439b871917ae287c59a81411702162c2ef866f0e6e2afc5bf873517021c6c3b990b51cbe2dac6f18b04966b1cdc0a08b34943f044c9f18bd70e2e1c5438d87730e6a1cdc3b78719143e2d5c2c5873f0bbe1d5c4768fff24fa41f41d28913167e1b749ee527d8e6e1cd43378b56943f04440a8811327c62f5c50f927d0e321c542c585df0e6a1cdc5748bdd046a04fc18c83330c6e015409693e50e321c542c585df06661c5c38d87730ece1dbc1f2935b0f3e4df49eec38f14ca1afa9adc51505f24e048eb823d18a6180c615527d863204440a883330c6e044c5eb8055025a1c5c38a87730ece1dbc38c873f0eae23bc476882f10720cfc1d183e524d604fc2c58b532702493628685150d7d2d4e5a9873727ba2aa25bec7350d4d2d4e39b927c95c71cd49c0823d0d4e316250fc055025a1c5c38a87730ece1cd439b8719143e2f645ea8b53027e) (ReplayFast.packedGroup 6 0x18b480085eb0a894e8e13693a2954b0b4415182731549501643687f50f8e214c199834f075a414c66a837319ae435477080f527c5500e0de81bf280333541ac8ce4a34319cc674866119e6034401e846d04ee01843d3910b2342397467051a181e233b48d084f109ea33a43398cf4a34303c4676803d0c8e468460b8ce8a34303b466c80d100da19cc67a82eb206e21b466a81c123414fee0788ced09e213cc8d08ce8a14f429c0304ec381da33640788ced01a202e49fd8cdd1d864ff413153ffa15204d2761c0d101da33649fd8cdd01724ffc6748ec304c54ffe0768cd901e233b406890989d8703440788ced01da336401980bb08b61174677823f0c061eb43fd8ec2a7fb2fb427884f319d23c3c67853fb837a09b473993f9a0a2338a9fbc2df054639a29fac861242e203c0f58ce90c8e1984222846d19e54fce9998ce0a7e3338c8a98cdaa7df180c0f653ed8022004c09887d904a54fae4338869208a4284098800f04a54fa61998359205633529f2c37327c706140bd53dd837e0b8c43653db80da0ba487753d98296338a12bd0a704ad46fe17082e719c246fc66f53d7a14e01929eac26d19c60d3c66e4e97a2fa3a5a9e6c05717da0efc02e8cdb006e086401f803522fa339a9e2c1c919c60d3c66a53bd8dfa33ca9d6d29519c20394139803d00c21e9c43093ad19ea143c5228ceaa75b1be4670537d8546337a9afd05f252a09cc01e92eaa6b7088410c839903514d4e13b803d18494cce1e28ce2a5ef1be467652ef8dfa3382975c0df00c14af61eb8ce2a52b11946775285869e338a93ec4ff0889494e031827104ee3374926c93d19b548ce9d092178692338a71ac06d1c6948460829154a3f701b40378cdf19d6140c7e451cf8dee33ca8dcc0e505de09bc6e1c46712e901ee325807b1b8546be66a91a18b0a33c203dc001001601ea897d1a119a9440e1cd8d78a1c31f7c671501f84e6336a809c46b19dd1f7e3ef90109c631be467a47df837206ec0e081bf19ae33c4672857f0b0e2fb43ef901319b91f7e2c28e3119be33a4677846b0afe161c039805517da1f7c67a8305059a0ef41c386230e511f7e80f9005000e1f7a80fc4ff0c9e085c03682ef21c2110413790ed19c2407c877814b19b206fc828c3c519c9407e06d9011829633627e6c64f07da13fc2234f739ee6446a32bc65d0cad3df62408e549e9b0e8404481b69a1b118c2338fd6923b343448e4f0f8afa160c8424ee181b6079a648c39919213aee2e893529d2b17742724ddf9d2a377c25c8cec9d2b12f425a8cea9d030dd41454e5f98aa044c6054df5837a04d2446c0d31119378e024812a9b97013439b8dca9a0334044424dd180a204aa6e5c3f92799370e1778271237136ee0898ccc9b63044c60a4d95a3be472c16c4d838a0240da68dc04d2759343e8588ead19f3004421f4ca999263c3c1368f46992709c413b8ee2992341440ec838c87fb0ff413882791a790ff61fe8d5a98774ccc7be4c3983b616dc0bf4c358bf22f5c0674baf99f22ebc1378dba968f042c0bd45b5968e3a02268c4d10b6a372a618c55124a500866878020985b14a43054c27822e40ea5f7cc351b2900864c9802097af030405e807700e64d7a5d7c27104f236c25c2c3971e112dbe36c827e96bf1b6c80f49d980ee01d44ec4b538cfa11b47e64b4784e209e413b8ee0966f0c7c7844b05831207a257fc647088d2b8e03a807315730e5c1c84ab78062157c68a93a90b812a7e34b8ed2952f07fc0928d2294f30a541cc8d7d14df0b64527c0e90131236e396868711b528ee39b8c7b22da31f250fc7710ece1892337c66f198d25ae18286c09233453c46e46418c822d5a355c46708e21aaa402c5df1e291aae9ea8cb68cdf119c65b464188262d4231bd3a12471046638d8773005601d400c80711e1228ec00a4113822218dc0aa811907ae044a19dcdbf0e1e1902089c113067618dc38a87350e324f642c8453f81be0374641411382321aac31b8113183e321c01d80dd0a7d0cee9f0803b0226046431b833b0cde1aac60f8805198e037c29fc05f0f4e434429f83c7193d201638a87190b1e164428892108d5718dc19d811902261c5438c845d0b22163c288880508f248446634255842609b412a466f8e6a1ab464a46378232044c0a58c95100a04640a5803b0226325431b8c9101be017c3d387ad10c2226c33784070aca167c2fe8c930d5624162c284888d571cd435585850c8e3f6c646466f8232052c01d86371922037c02f87a710c2044c3374637823207fc089814b192a0cec31b8565175e12146454637823208240a5803b0e6e050431b8f01120a08f46238b53156e4f6c5aa490585ba1dcc3b382a106220f8463c830101ba317c02f826f1c1d201639a8eba8cdf325439a86ad278a323427884450683191c353433b841a04620f7c73f23f649aa08cc11302221dc43b3873702a2015450f856503de04642fd861f03be050431b858506764f8461f8cab085212cc53c880518090cee3b887670c4a187c283845d252a402433782dd05ea25ac17c8c3f196e31ac66980db149d046608881510282287c08c81ef12321cd439b8b47045a1594088815100aa044c38a87730ece1dbc38c863706764f2409f858b0a0e4e041f282d305b603ac7e4433b8222054431b8735143e04640f789190e6e)))) (q (q (ReplayFast.packedGroup 6 0x9bc66d8ce119c610f41eb82bd19b2337c06d806d042e25cc37486470cef186467a466b8186337419b81b9019239cc7b291c101ba336c0d5ccdf19c206a615e843c827b030c66e82710cd6036c66c81d1039e074c66a8cd719ca0cdc09e81ab0fb6411400290a10f5a06a43238daa8cd719ac0618cdd04e206e433b8ce90c9a11b49ce82ed19ca088c87ad0a900c919de33b8ceb00de19ac677903781863374138903719e211f403287a7220a43448ab822319c919de0618cdd04e219ac0dc867708ba11fc673803f21ea33d474082e7281d3a060618cdd0372426c0358cd703ae076474050f584e20bbc03d467787fe030c66e82710cfa032c260904b0c8e43d4673803f08ee01843d390c31a8e337c31686bb0ced43d606580b71f8519ae0618cdd04e2032c05b80a7206e33c427c8ceb0cd6117423b8ce71f8713242a0466b9f8633d4053866b238d40de0618cdd0372077c0f08cd51ce633927e1c0a7015e030c66e81b90a0233c40ef81e11d0344bc6724aa3866e3392335d0d12216029c0618cdd0372088c672866b19e2077c7398cd48cd7029c05780c319ba06e427c8ceb225e075c66b86bb19be085c7404223837207740ec8fc319a906a602e806301be11dc2368ced19ce4094674413d83a2073c09e414383ba076409ed43319a9030e061813d03a2336406d81d719ae077467281a9016e032402e87a70f5e442c415814304c24e84108821919be336c7e88283230e33820a1d2850279030e09e80c9018602f45f6803d007e336c673821904c609843a7835702863a5a09ec1a919aa04f467a82230cd640da1cad21719c90b463338262844733540d481b9019240dc06d8cef026a41143d6806500ba11f4235803d19e633a44ea8cda827b06a409e92350432088466f8223035233640e781d319ae0e546728ce306ea0f5c66f8cdb19c20b441518aa2a06f07dc66c4fc39d9604c20f1c4ff19e906a606481e3232e099c66d93d5035233520f1c1e319e606e405b80c90c8e1984333866519ea33a427f8fc319aa07740eb81d119ca335c66c82f100d6036c3f0915b19ce43c481b82612742084466f828305420c2c18a8ce0a06f030c05e8bed04ba4f541ab81431d2e336a7e1c1e319e6198467a866719d213fc7e180c904c2086466d81a999c609cc67083d7078a06a466c4fc399d233d432381b9066604d43ee886b088a111c02d800d0022435417882eb246633920f1c0c904ee09e466d8ce319c224f41a7834919aa078c234c3d719b104f606482630cc233cc9c48ce904c20ccc32381b919de11a409e8cd5026a1f74822886b0f5a110c00380629b071f7443584448cd70ccc06482612742086466f8cdb00da0bac6c183332742337c175806d0192098410c8cdb04ce078c81b8cf309fe199c67441a983c633cc06d8ce5037203240d48333127a4e841338cdb19be199c3308ce919ea13fc9ed9105202608fa0d4c1e319e6036c67280c917da19ac66d827319c206a467a82f11f8633a4333826323be337c787806d19e2140471541a9816e19847a591df073a06a27e1c1b905e213fc7568e2b00da1f0e0068cdf088e191c8ef466b83c633cc06d80c9043227548cb8ce90c8e198467a84ff0fc23a7c67341e381b633940dc80c9018602f45f681e319ea46049ca827719b6338c10c893d239643d41a883470666191c3358ce90e5211b43e18cf103b6335c765902b23aa1f748228ce710d61eb474b805f0ac2001c474844119da13dc7e15395a302078c67a80db19ca06e406494370666424c66d803d272a09849d0805d0ce6084466f87a7220a33a417493db221613f467881db1d02335aa1bc0db037250dc66d803d27fe0172a1bc1e319ea036c67290f519d211b43e1806519e21e9c0ed9435a1a250ce8158cd6a303078c67a80db19ca06e406580c919c209e4a17833321c6214c41583ad21be0dcc15088010dde337c339837519d2460466b87c303b633c2a17c27919ca0b8c06d893d19b600f473482a319be203c0f58ce90c8e1aec6128cea83c7036c0f18cd703b650baa18d3a100da337aa17cce5285b1df467850f5819219cc8cb47c381b606e405b80c908da13f481682e305d2338466f866d857a0c520f1d0f5037201ac0f18ce90c9213fc23687950f8609dc10c8cda83c70794096815b03c62fb478780fb21ea03243e184f509f633b4675942d07fe06e406480c300422fb449e833323aa339c02990251ab24d0433693468f8703ec03581b901921f0a87ac0c9014a0bac17882e519be3394670822103ba076466a8cd721ea50b666d803d04ee45e4a15c33304c143d684983bb21e935de122886d000a35daa05c0590042033c17b940aa853037c8c64d8383a6078466c8d8319e13b0e1758cf505be33848d08ec2a6a74d4c3239394a6a70294a148ce121264d4c66d542985be507aa12c02128463394a129233a466337aa13d41b2741508e17182f12845509616f82eb2847338467a80f10a1246b2a10c647231d507e9d08cdea83b1434678541b86d6338aa0cc2f52396099c9ea8cdaa82f03b4797541589de504e1f78498a82313c444390ed140d503e35d8cdea81b1bd4676540b8dee3382a04c45d08ee116c1fb8ce6a80f072419b87bf21de4354884800f04b11efe004800b0f7d400667a80cd017213d427f850119da33a4678845708a6) (q (ReplayFast.packedGroup 6 0x2fb406788fb01a203b46768cd9037a04bc86a904500d600043d68cd700be042c086845d08f6198c6794875a29a33d433982628fd311f4677434b86961f7a35bc27100c90e5601180290152034406f80cf0a1233b21aec02f136e1adc99e410982120d741ca832317da0bc41748cf519be1ae49a3435d82120b740178260821f241c66a410999ba0b9c66f82ed19ca0d741c480310052008c00d92b105de33d40178bed0d720424678855d23da161c087410999ba0b9c66f82ef19ea1aec67582ed19ca0d741c48cd706e60b8467080290212008c7948cd91dae33b405780ab01ea18042d3899b1e5a1fa21aeccdd05c23384054802905ba04241768ce50046033c1738cdf005e0c4c7c041098046337476b8ced05ce337c1708ce105da33941778cf5014a0b7407a80a917da14546788875077a0f2c199832319b20f1435c860102120d749d28cd490eb0bbc67a850f19d6144c67483f10a2a33c41738cdf05da339405780f506e60e2466b85a713361fa443a849c9daf0bbc67a80a90a1246fa72ac1cd0fbe0d2c6724d0188ba17f427980df1116215429686fd096633cc2c984810b4a339c6ef85e88cef13042fe84f301be3404670867719e6120467393871bbe1e9c3d888ab111617a448785a50966164a33bc50b0dea19da680c50b1a02339c38993bc9a03130427980df270e34048828ce51bbe1be49ed940f19e9377e02c845d0bfa037c0e381c1039a335c66c8ce500e64e1c3d8888b1caa142c7948ce108a6340628586f91dae33d2484c5fd09e6037c4368883121e395425985930b4a1f12112cbed1e1e33c41128cef0bfa33d41108cdf05d601b427a80df0066460422d8dcd08ba339c6808fc70ab242142c48cd503962422680c4f50a3233ac6ef8e5507de34028c0c50b0d8d45de3538d8919e5453627a84ff09f633b46748ceb00ee23ea413c1bd01ea000c76593e3104d44460e4910501be4f6c66f87a7001221b4176942719b943d60e488e927fe050e06f814300bd23a60e480df0002001c001803d025e336c3ee90d9239621ac32388e919d219cc67a903789ea0bc4877501199be01b43d3886d19c63f7e67281c919aa06fc8084fa18bd6422a7b7c7a710c21ea422e83c5090612146728ce919ce0bb41f681a919be085c7d080f51ede0be467a84ff0c9e11027b7c1a919be0f1467287ad0ff61e9c88580a9087a0f5c1508cd9229a0a0c0df837319ae4f8c0f341a985e606a278ec26f13e53ab695e8cd89d0314b42598df50b25395606f851919d6377c277852c9beb16942f44dcf8efa3392432c2f9222111a601f83ed09fe1184323844110d61ec42348ce10f93037402f446988c200fc87b84688ccb19940e693f88ccb119c06f84ff05d601b48ed886d0f9241143d3886b0cca21943278cdd2396421c66d8333007a0184a0c8cd519f23c42432c06d05d613fc06f88648ccb037c3e4886b28410e9e17a831505421b744ce843517da14341b68ceb2326218c878886f1b9e19946fa8cdf05d6242c7d4828706e60e9c0b18ce519ae268c78e4df585ea0a842868ceb2326218c8788dcf05823a426e7d1df04c636ae66f821114870bac142436d8c8e290c66e90870d4e0db46714a438c8e193c5218cf497e3477c66e4aa399c233cc37b8cf483bb3ab421f41ab866e3dbc6d5413da14225ca054c0a9027a33b40a1c47919dd030e9c38ce6815333bc0618cdd027a33b405484f319e2078467281df19aa0cdc0ea8cd903b63b2c06f8603274902a609e8ced01be030c66e81b9028606ac66c80a9154633940ee81d903c233547658cf10c0233bc858813105de1f74445889d0a5a168c2cf86cd17e21cec9864aa3827a33b406f8143015206ac66c80c319ba06e417691db0ff62a8c66a81df19e218040f64aa38186337409e8ced01be0bb4a0340a9827a33b406f80c319ba01ac0548cd703ae076466a940719c924268779105270d06ae09e8ced01be030c66e81b903a2073c0e98cd519ae3b2c672806b05da46720a1c1ab01863374176824f0496339487a81428357191c0d58ce9018633740658cef1212339c3898cf304e240dc0008e80921304f467680c319ba06e401f93871d021e9c12690d110da01ac0048cd7025e075c66a48db80da01bc66f866b8d7633aa111c45f1aa906ae0d5813f19a906ae677813d19da13c40618cdd035633640e781d319ae339406f8908835704f4676846509e2030c66e81b901c6180c0d587dd21b221ac445889d087e1114802852d0b46003436690ef05c2236a0d5c0c319ba37d41118aa2827b19ac67281d303ba076466c8cd51d9604f482288f2827b04f4679866b19ca078467881dd19aa076476581d319b2036c7ef8dcf19d2395466b806b018633740dc87ad22ee336c0d591da9cab140427c8cf51caa33aa0d5c0c319ba032417382e10355373e3358ce503b2335c03581d319b2036c0f08cf103ba335476580c319ba06e406484fd08563b446e7904519c20b9c3d68cdf22ee06a466d4fdf88ba1214673803f1fbe10aa335c13d19e6030c66e81b905da19ac66a81d703be074466b8cf119b201ac06d91870fea46028c3c1b922d221b4675850109fa33d467484831cab0ffc72a518183da17fc6774f65a1be1ba6367922e8cd7030c66e8337037204d40618cdd066e06e406580c90fb64114850866b04da) (ReplayFast.packedGroup 6 0x191c6b9413d815a39442d2816b11e504ce0028bed070e043467584f719d204cc728857d0b0616dc39486af125904ce9b385210f660d9a086ca6526ce36ba084c303060a043466e4005815200a40118031027633540028ce913da335c08484ed09fe13f427b84f119ea33c46758ced0b7a12c48118a6519b214e418182f9060a3374670810d9eaa3392084c9ed19ae04ec66a810901ea008c01480a9021a33c4099813d19ea236c28a80cf06b633b482f91eb19b22924670435b86b60e5466c435b800a33a41b88cdd252a00a4011813d19ea04346788e9b19c21efc782864702763354084813306b6236c8d981c90a4233923dfc13d19ea0dc466e810d19e2008c014839519b23a6c1378ce0872b04cc09e8cf511b60434678835b0276335408480f5266904f6099810d19e204f4670813b19aa0dc466e835b02120014674864f1fd104f60028ce906e23374327810d19e204cc1ad813b19aa0424011802904de2a8c0de8cd917fa46e4676413386e233740028ce902763354084839502661efc67a864f280e339417b82fd19c2337c13786f91a8e33b4405886b21ce3f34675902119cd04ce066837119ba0434678800519d204ec66a80f50146037c06e8ced19c204cc17c82f3025e33d466f87db0c9e04f23dfc37119ba04ec66a810901ea0c1417f8ce519be072419b91d2872b0dc466e810d19e227b466b813b19aa042407a85bd19d601bc1ca87bf19ea0c1467281c923391efe4f68cd7021a33c42de8ceb0b4a0dc466e800519d2193c8ba4395819a0434678813b19aa03d405180df01ba33b46708133025e1f54437839486e30dc417d8cdf00da042417a8ce101ba04ec66a830119ca07246ab439593da335c0028ce90b4a16f44858cea86e300bca0d826086b7008c01480a901a2037c067850719d90436017839519ba0dc4180942b072a33741b88301027633540e5800519d227b466b810d0216042407a802f17da3c443ee886b0f7e4354036806f001a337c67584470c8e09a435e835b0e511efe01787c286e30e5466e802f0f7e0dc406e8ce105ea1f0e483864704c50dc66728371000a33a407a813b19aa1efc78887dd10d643641ca8cdd039627b466b810b021200bc86a93db001a337c22382fb0c8e3de41344371800a33a407a813b19aa1efc78887dd10d643641ca8cdd039604241b890d527b61f0a1b8c9ed19ae04345f680dd19c20bd41b88647120d1efe1ca8cdd066604ec00285df13da335c086802f1ea609921cac13b19aa0e5419b90ab19c90e567968ce1000a33a41ca8cf50c9e26dc09d8cd50396042407a89070f7e4352855cf2d27e526de09d8cd501ea0bcc17b8cdf19ca0cdc4db8f109fd3501c9fc43959e5a338409d8cd50396042407a82f9072a3fa2796c13b19aa072c08480f501ba3cb467a8fe991b642c2796c0dd027633540e5800519d20424760c64f04de2a8a6abc0f521612a8e6ab939b088d27b609d815b26da00148a1499ba32633aa483c00519d204ec66a80f5004600a405480d101be033c67685070a0633c44838cea86bb485c13040c38a0a33b2002c005027633541ae8cdd066e339467180c3037a0f1c66c40c382763354002835d19ba338c19b8ce501860f1467040c3827633540618647021203d406e826f22d6201a1aec0c3000a0ccc01786730cce40545514137a7e63392099c13b19aa008c01480a913d9030e09d8cd501ea00c4061845b026e33b409980ad014e04c4854899a826700c4061845b026e33b423f8ce7007e04ec2418cf308ba335407a8023005202a41ae8cf1039604c4099904501a203743d680cf19c2018c17a827119b90d7609b8ced0186001409d8cd5004600a4054835d19c227b676080f119ca46b419b8cdc86bb00c4061845b026e33b42418cf30276335401180290152037409981bd03923364672905f059a502c67a4137818604ec66a8023005204dc678835d037a072466c8ce51e52338443ac6f90a4233d21aec031018604ec06f845b08ba335408480f5026204cc7f4904509ea33ac3d68cf506ba4e1c0328cdd19ce09c47be8cf2826f037c09d8cd5039613cc099c0310186116c22e813b19aa042407a81312162411400089ec818704ec66a810901ea13b4288850b0a0a33c46758ced039601bc06f90b0800b04ec66a810901ea001427685110a1614146788ceb19da072c03780df21a900160028ce101ba00c4061845b0c8e04246778133208a1eb46b98cdd0cce33cc23e834c800b001467680310186116c0118029015204dc07888fb10ca46ec80040058062030c22d86470212037c6778f2d026611e467087db208a21d485087ad19ba017c00282589e5b33bc08481330fb6411485084790f5a3f1c7968cdc8187117409990450f5a030c66e887519c203744cd8ced1f8f03749c3834d19ce3e066e68cf29337120c23f8cf32156339a1aecbed09ea0d7467a4875805e02a409b82f510e9030e09990450f5a1f6c850845d02123cb40618ce1014e04da061c45d0212266c1388cf3090612040618cec9337266c0304f2d84de3c744cdc00504a104ce09d8cd501ea04ca09bc13b19aa042407a803113360be417a82f705e633d466e8ce519be0724036813721de037c6768f81090633cc3258f2c9f03116c3238f2d92e226de3ec8972933704ec66a810901ea00c401180290152))) (q (ReplayFast.packedGroup 6 0x33ac2898ce9232621ac3d8851519e211ec06f86b719ba19c402f800517da000c01f803d19ce336c84982191d2e0ccc1ab810e9b9b0f2c66c4d7399c2336c336c2f30cd9355e18a82a114853406a0e8cea875b0eb40bd4aff89e206f42328aff001a343a57fc46515fd2fc60bd8cd695ff06f40ee445f89e2117c90f4abf99d2037c37c8cf50a1e33ac94a8a4510d61ec40324aa3860e08649d68cda9287072c0e69400909b21342898cf5044a1bd46794225844a0b42426ca4b01522502413c0a90a22209c17a8a4b1281209e67784790a222fb467085851e1e33547e387a721a209941318333060204d40e48ce48b6f02a452591ac86bf338c1af8ce105d201b406d8333069e16dc66a8ced1c5603c417a80a909da45348d6810d19e90d7e174827d00da500c06d833300ae0014054830706be09e41398ce319e6336ca02821909da209c4a1805f109e339c029884c928713b402b8005006e00fc673884d9ab2373467584f719d1209e3d38827109a0eb61b983ac909f11d46774827800a02a43d387ad109a1fec8298ee127c6335a1afd4030666338406e80050152485c672884f06be338c1a78351068e33549e6882723a1213e6728cdf00e6335c93d837512850d7ea01833301ba00141b9831f075a213c429910521c64f341af8cd49497421c0788ced13db338c2dbc333069e0d2466a90f519c909a605c919719b61ebc41589ed19ca16dc66a834f029609a40df8cd88b6f1e9c4f68ce50172465c66d87af105643440e48f5704d3034405c85b704d207ac9fe8cdf20be3f4466c49ed8172465c66d80d1069207ac9fb8cde93bf00f406890f700c2336413980ed19c126de13780dd241925d61fb86fd19e61be47be8cf4928b1ec413782e101ba13046808cf10b0a242c43a8ce4921733540e4912e8cd713fc67782e501ba11ac3358cdf00da242c55f8cdc921733bc2359153203a33941a78cd50392343a335c2e501ba19ac8ef89de920f11ac23a8ce919ce141438947d581e218b40668503062a214416086c68dd300f417280dd12ea018466e87a700ae442c05482e51cba25d466f8a4b19b919ae235897517e10a9e6778cf3054e1f5467085090cd6337413782e101ba1b7428c8beb121601943d7882b0dd119ae05c86610ddd0a9e2848cf30152241c6778cf319c61f5467089b705c219ac66c80dd0a121b7428c80a917d6242c03287ad0f5e1fec4158945090a339c01f82a71eca33947d880cf13da01cc0dd8cd693db142405480cf23f6043484d46e98dd20c3a153c6dd17d60c1417f8ce519be437c153922e928b037428480a90a8a251c4a285fb019e0c1467281bf03d926de28480a9136d277e1378cdc8cd7142405480ef0cd626de137890799ba236e1818661128119ae67780ef01ba142433589b719be1e9c885890719ba0c0c46d49b78a120194485c47508d6339c674865f0e25241e86191c10296335419b88eb878e3392335c0a91bf201641678ce900ca4734522866a91b702a402b86611496465c66f8e5d19b521961fb8f7c8fab33cc2848bed01e20be43ea88650a821f0c67180f107b21b6c18a48658cc23374323845d090a339c01f8ce307ae0f1466c8ce501b643dc17687a71ede430c9d18cda8fab142430c47c38a8217542a2435986b2373a3dfc0db27b233623d9ccd50042037467080df19da02a40d588fb19d211b405380a3014a1ecc67891d700ae3374138864d27da4fac22047b399aa008406e8ce101be33b405481ab11f633a423680a701461efc3d9844500ae193466e47bf88da219c43590450f6204d421583330006494a0d5c0db19b24f6466a80dd19c20bd466e82f719ca09c417c8cf50c96028c0d547b38152034406f8ced00420374670886519ea23ec0678ce90a060b141f88cea8b6f07ac6f08cdf19b601b4174803d21350d7617a835c872b442c36e80a9060216dc66f839519d2199c4ea8cdb1cba3384131802b044a23ec67645b789f616dc8ef47898db20b6a2dbc8610c8e199c8728ce8872b0c041f88861221613ec1ca8e5d19b62bfc8cb439589f6215c1f8890b0b4a21846708aff0602434488580050152421c131821105160dcc84593e919ad0dc64308a4486b7422c66b42c588da39320b5c1c122d104f62ff81ec826704b40a8410981e22192062ccd90266042467093f900b233a427b8ceb014e02bc02b8cdd19c6031405a84ed17da0cdc7a88cdb062a0b1416483d90c22132c2a14133821a02a409982f923ad0436002802b003200b403b802119d633cc27b8ce90cbe120c4ef41098212029c05680050152015c02c8cdd19d223ac7aa826f09ee0b3c1998ce519d601943d6810d077a1fec7658cd706e607b42fd813c826733646708109014e02b4276813319ba05ac672837106660d6c2fd93a503da1bbc00187f90ce619848828ce90f1243da1adc33319b2042405684ed01522fb42fc835b19ae04d43ed885320a6337c35c8929068e338a1b8c109014e02bca17893d19e6336c3308e6903d64df21adcbed06e105ae66c813319ba04245f6816b06b60dc65328ceb09ee33a43398f0f04c50d6e05481091d96335c09e8373242e0ef20b5c12d09da02a429c85210ce619c467484f719d63a142c841338212029c05680af015223ac7aa8ce3066633941de83c906e604cc7658cd7027a17ec0f685210ff6) (q (ReplayFast.packedGroup 6 0x13d42778cf519d60be403b80ce82130bbc174824519be0b9c0368ce3021e33b406f8ce1018e016408480a921de44244b98333050633d417c80cf09760f14571431599aa1614a16428399c204241228cdf05ce043c67680df05de01b4877910912e61f1c8b2821705060bdc14583a519c90bbe6718ce1078a3f7a174c24519be085c1738ce3021e33b406f8ce1018e033427685110a2633c467a8283058339540e58cd4850701b43e391651aad0916122826d1ae509160878ced01be33840638059021202a467182c123760a0c27685110a16144c66d8cf119d633d4109806f140a0bbc850831504890b06671810f19da037c67080c700b204240618cf30152337c03682e71a8e442485082e90582033c27685110f8e33c418ace55132a3352160c07705822572174ccdf00da037c17c82f719ea33947ef90368583196432f86c6850719b4670410f99c202a40618cf3018e1414141810f19b90a0e17a86671281043e0618cf3018e14142418bed05060a9c67a80a900b246ec66f82eb0f863e6c2598109042e0c5417b835919ca133426c8ceb19ce13ec1f7849910e221cc884916512e60e9414540c78212030c6798ce9018e043c1538cf5058215043e182e9096613fc1ac84cd09b233ac6738463093246f422042e987e20fb467581a919cd0b062428ce707da1214673803f08ba13fc220886b0f620d0a141c5410f86151436d8924835312147e1410f818e33a408480a919da06a4675828319be01d48dd91ad19ba015466a810f1f520bb49fc410f837a0724087428399d2042467681a919d6464c43490a101be0b0466e82e712e60a0c7d4833321c23352160c27d0352031c0618cf30152267446d86c6835333b406380a900ee46b466e8ce9021206a467a82f9019e015466a940f050713c406f8ce3078a33947ef833727b644244b941a989e2119c06f810905de0ba41368cdb19c60f5c1e28cd919ca06fc3368cdf20224f6c87691890881031e67481a9234613b408480c30506337495e8cd901b6031c676835f19ea145428782c119e233ac876806f22ae4fe21afc2ef05d209b466d8ce3057a0f1466f8fdf0cca3ea468040c7a57a336406d84ed019a031c06080a9054e475c2818ed719ea33c467581c100de4662174c0df1b850b06153850f133633b2141d1a30ef21dd40618cf31b2a198467a82830faa33b2141c0c319e60e9c678866519be27b49d041a9819a06a418a84ed000a02a415083590eee0b041648cdf19b601b410a826d19ba338c1eb83c519b206dc67280db037e0d7c17487c7202a45949ad828317e10d665f68370835304246748bed035233b41ac8f4b0a1e33ac8c9886b0f620db401e8cdb05920dc21acc4ed19d204240d48ced01be119c3c78dbd17da33d45018cdd06b233ac2868cf10cca337c4e1837187b2338a1acc4ed19d204240d48ced08ce037c6de878f19ea280c66e80c319e612441d385168353030c08484ed019a031c0608cf301520a9c8eb850319ea0c546788ceb05420d6466e837119b606a44698cde86b30fc4223886310ce43c482286a90666250c1ac813519a91aa680a93a11b550dc61f882a1140a084c4d3880308ba43c43568a4324960b0466f436d88ce4baa087cdcd19c904260848cdd0c8e030c679810f1e960c5467a80cd05ba0bdc179864f19d21c4c673803f0d52030c679845d090633b406f84f520220d0e87b8eac821f042466e80c319e602a4188810f19da037c1a1836d19d201642408ce7007e0dc466f806d05ce085c3d98cf10a22033c039807719ae33ac2c284ef07de363466a47b38902339c677845d1bbe24221b8c0590152113c8dd436d86861174061810919ba0c440878ced01be0a84679864f09e20db467a837119be1aec15e8ceb19b609b435bc03d0b6f4dcc030437199e2037c03682e7042e4ccc67281cd22190d0e06186470d5233ca11cc26d042600f497582390ffe1eba087c64719e602a41538cf50c9e33a428288fb090600b422d41098c8e421c3a591768187008408486471b9e0d0c66e85b72396043c66d803d018633a4324846d19ea018428787a706e233aa061c2f5109a030a1a1c109004202a4325864d19ea33a416ac2f905a9095612a81ab807a429a084cce302120f1402b8cdd04e201543d98ce505da242a084c021000a02a45f68109035609c413b8cdd19b6338c8d6909304320d441a7915309da0d1c3d98e9719ce0d0c3f08ce88687339467a8511285906ae0848cf5004202a41a18cdd0f7e46ec0678cdf0356351c86187a70fd201921a1c6b7021233d4010867d015246b4276845919d23834236834319da140c283942519d633c41f882c510d61ec46fc909319b600f40314df980de11b44a1879506b21eca1a1c46d004200145f680df0686336c84982190e9e3a5c673845f007e21ac3d892ea8d6f008405486b719ba16dc17a91cb19b6043c1a18ce911f621346764de1a10a098a1a1c46d007a13b41a146b7821233d401080a905de1efc8dd80cf19be06ac6a390c30f4e378467484ff0d6d3786a0480648f7f0bbc01080a9019a13b408786b719d223eca0646b788da28b2087c7bf0f65042601080a902120be467680cf01be11ec289850f19d233ac8c9886b0f62043c6e78c25007a336c8e586b719b9373e138827719ba472c66d410f815200840848ced0a1e) (ReplayFast.packedGroup 6 0x338403d8cdd05c209bc06187a710c2430c80980c70506094c0098442818f00b49ec80f28187338403d8cdd04de00b4068901300c901ee01680b917da050403d8ce90b0216244d2407b8282338401680d1017201ec3d383bf249901ee0a08ce1005a034405c886119c6404c49e8a4519b633ac13983bf04d2191c22284ff19ea4684a07402d818603740638ce902c600b4288810f19e100b603d8ced018e33a402c80c3005a337413780dd015206a46728fc919be04343238d4721861e9c160d23119dd04360d48ce502c601ec67680c3021a33540e5887519e1043603d8ced021a031c674802d19ba030c06e858519de33c423c85fd0cee26dc67588870a5a25d486241a982c6031c0d48ce882c7058c66f807500f633b40638ce900b2030c05482c1019e0bfc71842c18186031c674807b19da144c718416380f633b408680c719d2030c0168cdd05c209bc06e806d1c6a43bc323910502ba339c1fb816313ba38c20b1c0c3005a337422e89b682bb00fc23892ea80f704340638ce900b2030c0168cdd05c209bc06e80a90a0a01ec1538021019e0bfc66f806d02ba43bc71a91050c8e21648128ce682bb01ec0638ce900b2141405482a70042033c18282c080f7031c67480c3005a337413780dd02c6191c8128ce7007e01ec8fe887080f705740638ce90a0a058c323845b07d601ec675810d23921262174c1bd19b1058e03d8ceb018e33a428280a900b2057417482c11f92337c0168cdd042e043406182e104de00146a3880321e221bc14583730a8212cc24d85a502c60d6a174c07b19d601bc17480c3005a337417080dd00f633ac037810d018e33a41378647204a339c01f909a85d30434061802d19ba0b8413780dd1aed0b0667281a9839207348d7415d99ea031c67480c30906473a03dccf5021a031c67480c3005a3374170826f01ba057467281a9098211742418cf3121601ec2c281cd19e106a63238cf502ba33940638ce9021a030c06e802d19ba0b84a03831482bb031c674850500b2030c0168cdd04de02a47e4940b19be33cc24184c10c8e06a46a38ce7218600fc3d3884f1e3904360638ce900b2030c0168cdd05c209bc06e80a909da05744858ce51f92337c1608ced021a0ba467a902509f6339c675803f0982017424187a719e6430c3258d4685830b0467880c3005a337417080dd04de05744858ce5018e33a402c84f509de33d4675807705990ba605480c719d201640868cf509f633ac86e84ed018600b466e82e101ba09bc0ae890b19ca3f24800410d858233c4061802d19ba0b8406e826f02ba242c67280c719d2016408682cc8583030c0168cdd05c20374137815d121633940638ce900b202a4279850109f233b467a8ceb060a43720aec0ad018e33a4061802d19ba03742c28cef19e213cc2808ced19ea0a9c23e89b70ff2338c0a5813d19b1031e06380ad02b9031e0168cdd018e33b414180c305c209bc06e901314590a0e327864d054e33d20aec0c3005a337417080dd02ba33d427f8ec082bb031c67680c3005a3374170826f01ba0a9c326846d20ee33ac35d8cdf27ae351a063c435018600b466e82e104de037405491b9157e119c2788cf5145a191c0638cdf00ea0bfc067805519aa057448d91b282bb07241418ce4818f00b466e80c304de0b8427880dd08ce28b432391b919ea10d455f8217018e3394182815d0506335426e807300ee335c67583f1136e204c438828b02c61272141c1cb0a4233c20aec02d19ba01b4278846701860b8413780dd2365031e0168cdd042e01b4278846701860b8413780dd236613c423380c3005a3374170826f018e094440590c30f4e3c74003815c818f072466a80c301ba0ccc870402d818600b41818cf525ee00b417d8cdf060633d406180dd018e117412d8cdb050609e46798ce3090612146748cef19ce11a4335428388ba0c0c67a80dd0dee33cc241848519d2339c27f83ed007e363c030425b807a09cc122c0610f4e442c72e40c7805a0c0c67a80c3239e00b417d8303018e33a4333851f0982100436340c7805a0c0c67a80c7019a030c122822519b6404c374424584e6336c112c2191d3d031e6738463018e00b417d8cdf01860c1c112901d154a336a112cce708c600fc063802d060633d427f82fb19be01b41808ce505ba030c112827319b619ac671422581ba4f148c640c7805a0c0c67a84ff05f6033406180dd0c8e196c12d822519d606a4673803f07da118c0638c22844b124436340c784e6336c6718e9f19ce11a4677402d80ae030c06e80a9018e33b486e8ceb00de00b4674822509ee0fc413c8273054e336c6718cf5232e454c49e834f05ca191c6728cd503921e62016c0c719da015c0548505019e00b40108cf30cce120c28f4225818e33b402b80c3015208946788507019e00841538cf5048a11743748cdb13b2465a122d013128d089680984f700de031c6768057018603741128cf3054e33d417282450f2a4634323803d232e336a122c1cd19ca0e548e34225818603740548021019e142467a864905ca41dc087c2c119c5031e0618307018e4bbc67940c78186031c084c6611c61031e0638ce9018602a41318aa31281031e33382250cce02a42898940818733840618cf3018e043c676810919ba0bd4333884c8213043c6768ce1018e016405482e90212)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c67080f305ca0b7c171800b19ea337c6728ce9054e0884236834d018e50d43d3400f818a3374004807b19aa00b402e8ce5001e337c7618cdb04320d72007c05d19ca031466e800f00f63354061802d01a200140548221018e335c8bc8037007a336c15e823a80bb00b40788ced018a3374007807b19aa002405780ab01a223a402e87a722223902063c38922aa37f484585d11e990316671800905c233841769050801f00240078cdd05c20bb409b400f801202bc01680b30152031467282e32846338467689ed001d031600480af018d030e004802d01da33841718ce505be337c1728cf505c2337405780c327ea1e9a061c02d01da33840058ce900120b8c67282e119ba4d7c9f8400b80120b8c67282df19be0b9467a82e119ba485c407400980f600b406880090016042482f80c519ba242c4758ce28017030c670826f00163372084c07b02663352005c0c319c20024005901e818700240618ce9015a01ec66a802d01a202ec05c80a901e245346768cf5018a337467183c519ca39cc1388cf30cbe1862062c0c319d213cc27a8cf119ea19cc41340c380f6335401684f109fe13f4676905f19ea0314678400b843200b405c82630016338413c8cf313aa19840f18ce8801700b405c80a901e245346768cf509e219cc67440098012002c66e80c3018f485c03d8cd5005a034405c8267212a336c139827719c233cc07880ed0cce33b466c909919d1030e03d8cd502120ba4016810900f633540e18cd70012002c66e80c3018e33840688005021a337c9fb93f0821b080c8aa41098012002c66e80c300f6335401680d12136000c01e90d519b60ccc08640c3805a00140548bed00da01bc0358cdf19d6335c110838922aa37f484586d90b7228947a6400b8016002403d8cd5005a03445f5810919c2030c3d387ad0f5e04bc3fd882b19b20c3c0de8ee10d9e21b403588808187002c01680d100ba030c000810e825f0f1c67140c3805a01ec66a81bd19b2030c82f410f8212338403d8ed119a904269998008818f01ec66a802d01da33640de80d11c95002e004826f27e5002603d8cd5005a034405d8ce50392002c67080f119da002466e83371ce609c47a88cf3018e336a004c00b19c20024672800fa126336c01e802d00f633540788ced039203449d08cdf27b644140a1400b8012002c139826f021e336c10c8cdc801700b4068807b19aa33940e4800b21de442486c810919ba0cdc097800f12e104260048109007a336c086c219005a02e4130410980f6335467281c9005a034484d800b8012339403d8cd5005a02e403680010016337c0848cdb0436043c08687a7218604bc49e8cdc825f0cdc128410f805a02e4137826119b9043601680d100b90426004807b19aa3394139810919ba0cdc49f4109a862002603d8cd519ca072401680d1016a0014199810d19ba043c036806f0012337c67582210212339c83d8cdb027a33b4078812f19c104f6002806d19be08840378ceb005a02d483d8cdb00120004199807b19aa14644f68ce101e604f43d390d112e104f6139802d01a202ec030935f027904be09790a9077d0426087800900020ccc03d8cd5039200b4068810919c203c4676847123a2017a084c10f00d6335c0368cdf00120ccc03d8cd5039200b400280a90212417c66c812f228a1f6c0c28853075904260848861277a088401680b923be0b440b541098f4e2164679810923bd043e199807b19aa072401680d1017221b487787a70fea43b486c816313da043c6708ce702ba21641398cf319b627548cb816b99d2191c22f416380f633540e4802d01a200140548ced20be03c466c8ce12056205466b93e51dc1043e03d8cd5039200b4068886d0f4e02ec05a80b3000a2fb428c89ed19c203cc671834706a2043c66d803d04e64d7c8c6813d99d211ec7c0410f84323a5a086c33300f6335467281c9005a034405d8e731ea209c41378cdb19e633840788ced018f031c43690ef21aa1e9c8848003001e4e1c02f825919ce119c323871319d1031e01680f119da01ec66a80d100da002466f812f1bde411467387ad270d01ee0a0807b005a031c66e8a4b0e9a0432063c02d00f603b466c810f19d2161467881c101e233b42798cef0c0611e47e080c701a204f40b5845315a62dcc4fa816282d72bc45c4843302c70924436413d805a01ec0768cd901e233b40878ce919de180c2c28fc119e2031c06886470cee33ac0b5824b049e2b02087c0c710c200b403d80ed01e233b4068846709e240145228cf519d61aec66f82e7205a1f7c0ac410d818e2184016807b01e233b405c8bed1496191c4d2858119d24fec8c740c799de00b403d80c719ba292c3a687a701e233b406880b5016600145f6847913be4e1c66d8ce7212608641ab8e96818f225c3d3802d00f603b466c80f119da0344063827104da33cc66d8ce319de11e430190f7270e167c01b8ce70ac637bc66f916d05ce33a4278902d06963f7a063c02d00f603c467680c381a20b0203dccef19c201ec66e82e104de00b406880c308f211f46768cf3018e241c3fd8647100d030e0618ce90b0a33c46778ce100f63374137802d01a226dc3fc8887018e33b427985fd0a5a25d437e90c50df2339c6798ceb19ea057432f8944818f030c674858519e233bc01680d101de33640e0813c8187) (q (ReplayFast.packedGroup 6 0x21d63678ffa90e7037463a48718baa4c220f8c5d103e118c6190863090d308f4120821b1c4121660738c9c90a71cb43998b5a8bcf11fc2f3484f81ce3502426c04f20f120ce06a8b04904f0a9471d48158a063f0a407c03d04ee4baa405c1d91f910f061e083cd0ef51c7e38f8fe4900f3f3c2358d0c90030c04133470b8e5a239c45e88b311de1d5c383870b0c7a40ec20381110aed16ae30285ab0a32124474a47ff8dbe48ba3a2c74512a11fa636d838b24aa4ac23efc127084a15da3edd1df07191f5636692b68fa71c3c19e42498f16175c1cf8a3704911f360af93108f8f42e43ab47c38bae418a2d6c54b1bda16b43dfc11125e11ef6229874d0aa2162a3d9c59b21fd1e6e36788e0821b142408647998ba621fa3cac4070f2d1e3e9409222856b1b3c15a47879842150430d4777822e06423afc31f02163ae23adc74d0b211ce60e081bf0eb51c4e99884ad019e1ba62fb8eba86970c2c1a546b38e5e1cc45d846a9820e0ca2351c6c50d131afc33dc2ff0ddd19de36f916723621942115c29d045519c64198a268ccb20cc50e436386c60d941808de08cbb3cac1ba8f388cb7177c4fb463f8b321b2c58e4623875e0c7c7b645bb8e7e0d46396912a835f0e945864135826a264c2cc8b030bf64d141a88b0906de0dac0a087510e6219f455881af11622cb49b78235075e361458641af8b3206bc597436f8d962cb21a8c135132617ec2cc93450b3217ec1a885df268615641a0926d165d0d462cc8b03156219f41b78b190d9a0d44596436f8e860c642cc8ab106661b5c1a08b2f0e9a114c3168b2d046a36fc488877f0dba19ea1a8cb03068b08d405a41af8dbe1cc445e922f122206ba144c5591e2906be2fe8d28826b264c58e86cb16422aa433e8ed315f9045602284150f7a020a05ac73311ce1d944598837166a18fa058c1330e464e5a052ce571d6d015e1b7875e804f2a7c5634025804e1d9c3b780250cb60c140f086651c260e7c039851500ae02945328e7d09ce35ac07890c0814b14e450f4057804e1c6c3b3876f004a196c18281e10cca384c1cf81b700e6145402b8a65221e39f40ba8d6b21820f149c088012105015e38a87670ede1c6407f81e1060a14542f5908b071239f44bb8a1f0b2203c484f4027804a196c18281e10cca384c0ad83a30dba177c01383bd02ea0e1c728878b0a42153c3a686c90c461ca42a486250a3214ec02b8785122a1e8437f867d119a3e2202bc78b06a21e14488891511421e8437f867d0d2223342d68bb6804f1994709839f036e03fc1d79359004a196c0398751004e1484311892906a6227c0919360804f1d443328e13075e268c290865f0cae0d542c84025860a07843328e13004a443c0ba83bd0ea23592012c52112c61e2c3328e13073e02d439c86d9022a1994709878b0e720e7c0db80570d6602c4364865d0c8e17ec33e805900aa009c00b802501fe01cc1d186dd0bbe06141e286250a3204d48f48d6906e64ae4052413583c20c142dd81750cae0d141de40b1816a0e7c33285151ae235243c385210d461b5c2a0862480af1484182851500b2015c3a681ae814b0b3c02c805700aa009c00b80250dba1b5c35886d90862090c05880a50072034c3388e8312fd0296052867681630a24052813512e60b9c10b80b0826b347409a8cfa814b029405180dd0fa634f46988d5319fe291413693ea851300e406982888cef347c09a8cfc8ce33be477d83f51de90a2614486710a9a0a9469b8d3907ea3c0a338cee51dd20fd4775428985520854040913b051104d60de8f8f026919ae27890988ccb17442eb8e508cb7078416680731c26275c2e8910e8c9b0c6c777437b9222210c450930106f519260bd818103b61702317c4fb282516262c48adf15a216242068ad48b132b3c568458181ce02722a7c78b1259145e27e85ff087e4f7c2cf40a790c61ea421f80a700bd13e62c9846909111276139879a893709dc31c80631b261062234c5030961111e23a8421947a441c87b4401994642947ea43e781f21f321f1c1b3009206c21e3c10324810efe7c59202875b03fc0be43a781fe073c0be439581ce0dc6024809886bf1a2456b435d8bde3aea1adc6d71bfd0d66019829f05fe29721abc63502650d463478e8286971a4c36786df1efe42b21a3c6d9052a0e6416c43438d9a436a19bc4271ae90c561d081b085df156c22b859085d318bc22b86748583013c0aa42a78d962a7a141cb290a522c62134c0770a1a445a061c0c31ab634ec1518d4e84b31b343658bc684a30e5c1f1424f8ef20f8a125d33f0d8109263c5839f1e2d08ee08b88950ad907ae15983e70655078e2108f5e83530444896416b90624a6a0b1cf61066e38f20a1c6d9052a1b1209ec8cf083e04de01a8635053a04ce25485e0825f1b6c48f410f89e60734436410d860a448a084c0ff1c21031e0c68e6e818b0e7c1f240c381863dac1548f0a81870abc1528efc815f1dac78340a981c6153a03dc6ef0a1e1b12016c071073600b202ec0e9057e43ea016c0912569003e251800b8dae2142004c4d3238500160028333018a337403d8cd5001200b4005909319b63b0ca0f400b800a0ccc0628cdd018600240168ce101e60b9416f800b19ea337c67482a703d64d4c33e8671146233aa002c0c519ba01ec66a80c3001200b406880050152) (ReplayFast.packedGroup 6 0x340600b8d0099eb005c67a4ce5802e3392678c01719e133b600b8cec99d3005c6744c31802e30c2560c01715812ade00b8ab6909b005c4264951802e2542166c01705991c4e00b8712821b005c086480b802e202a124c01704911fa600b87e884d3005c13443c7802e0f1a6e1c0171ce936fe00b9304805b005c0164dbd802e43726dac0171d2d36ae00b907a9b53005c9a64c35802e30d2102c0170409369600b92ba9b2b005c9c04d93802e3af26c6c0171d351db600b876c9b0b005c96d41fd802e07f26acc0171ab1360e00b93609aef005c7664539802e14e26bac017268114de00b85369ae7005c9584d71802e4a6247cc01711f135b600b91ba9ad7005c8904d69802e3ca24f4c01713d1352e00b8d4a83eb005c0fa4bfd802e2ff26a7c01723d5033e00b80ce9a83005c8044035802e00d22abc0170aad2a7e3498344946f44a45dc47b9874202543dc81b509224a7a50dc62d26ed284e13e86c0932b1b2c4ca49ff8d1e2e424e8c6db012a0b624e4c15f00fe34124dec15f00fe06524dcc6cb06a126c620f8427026d26b614a928b028504f600b813d084e233a4c4c98907124e5a4c6c5152409262636b84a902661b0c31685208a373c544b687230b9e12a4099851b0b8925d65d9930b177d04de00b842d272e05e409b49638e5210de00b843692bf4f045d949558b9e3d62496c5cf0dae24b24a7c41f1295005e4c9801680b30fb420a401780b2005c4aa87d98e76353a167c6d111c1016600b895e80471c9c3ec4017802e27fc02c878b12ea005c1068023129e258c6a0836b02220e7c2eb82cf131a1dec4dc86c9259525d64ba8017004626241b5873f24c92626011892706d60444167898d13720c6434e8f0c802f005c02c4985849a1a2c6ec45ad8bc616b202ac6d90d81005e00b805513a21e2c4c2820d10e226f43668a9f139101561b58022802f01542ef88e911d6005a02ac78b041a253c438811100aa374c47788ed105e3ffc39f90af20fa1dfc1d183a50dba34bc4d68989072e279c50d83e480ab26c45098319146d008e02a820d02ad005e01180170256253a4e6c5cd1bed0ff64e6818d07f9359686187a71e393576278843e9ab716942584d578b4a05a26a9c6870685353e365868f06a12b5618c8ad487a70e8404a86db05b501661e9805900aa35942c64d4180aa008c00b8d409a9338e446d4d418256054269ec1c103d134e631492d09a6f0d6c3918f148407080c9944d31853a0e4a695c05125a5347e2a987e69a3b1ca41c58e0a8e93376c3a48fe29a1f1c9439087270cf24b8c70641938d9a064a555c4b711b91cae555872a9a1b34340c581891b51343600281871a553406039914895531b647624a4b94963e1c7c4869315b10a9e5908afd15520a9c58e4cff97c6178c5f341dd9dba180c7f7400d9a1e00340ee4cfd9b0604c267dc399071933d63a885911cca1c9c6784cf389de12dc296913f010933c67938ea899df01ac7c84ced92a215da20cc565008e1062675c1851b5d33962b08ce499d3254c2ad922899cf08042eb831499cb157c01a4ce39aba163230dc62503aa186a670ca030d4513862708c9c99bf050c2878e3699bb012c1204cdb8db218d414986c099b30e6414a91aa99af40c498d44c580ea13125a3c06b22f507660ec8387168d33562338f0498eb02dc0658544986318cc31a8950984741649678f1498430e5c1c64a27944e40c2588c59b0b322c425f6cbed1db217f47f84bf19b6e2b325f6c5ff1fe12cbe597867f16590b3606084ad0b8a171c16687230d8d06b60d681b70ba24d625f5d04724352e2603682df21dd2dce0788544921324248de8a4496d72dac5e786d516592dae36986d116312cc628789ba960b12a4005477782be1ddc9bf85ff25f220b257fc72f240d2b5e0ed817e958f15445634ad58e7e3c32563c5731cb62b1c70f4ad18a521c12567c72d1bcd1c2e365870a958f0fdc7cb4ac18aa23dd472d895107ee15ca55fc5991bd925c64b8817f03b23db255bd341006a18d44954aa58e7a1a343ab42e785ce3fd2551c50f096117c62f8861e94eb09f48b949f1a0da34a24f2c9f114ea1b2c4f24a758042436a525c68f1f11290e36586cd173128de366903a945b1cec7864a279f2e399250fc3f71cb50d1636583448eef057c08b877694071bb442849f584be4cda4f6c15f0a9627b24e1c9c30ff127b67f393aa93bf2cc453a811716d52766029916c93ab04ec6f149c3a1b2486a40bc0d3102d26de34d8844912b22546f649af8b32332a4d3c14112a5268e78f9112933b1a3c98a499b8dbe1f521b1c72506c5265608b922a8fdf1b2c56f47778fde1dda4bfcb9d132229fa4bac3d31ad91f66390859086f34eac1bc921b0fb2351a4b9c3a52441192632485c692e3042c0c0495d874a41d24a8c121024e00d2419c1bb10650436077810c928f06ec6da4447807e111a4a2c0e315fd250e39b8c30894b129455b4941873e4aa249fc6cb1bf524f634b90b4923f01b473d434d81ba0d3248dc39f236906762eb819c921709bc8ac490989ee37aa483c4b52829203e23d880e91d71e2c3cc48e98f1626ba111c4f104450ba63a682e891b7034c9db48b18072369243dc50310f50e560d18394874f06641d3489f8aa2386a0c1c1d70305220607593ca8edb0e6c95a419d8eda067215cc6d30571))) (q (ReplayFast.packedGroup 6 0x20a48829109270907b606d81ec8e932d4c3a4470d9ffe4bf231ec73111ce22cc208863d0e1a38fa6f5c6d121b5379e36783509bc349dc5bf4c2d8e1a15aa261c5290d9a1f5461684c30e0a4e6417281c1216d1ee66f6856702221ee26edc07500e20b626e7c0711b09372606f805e9b4f04941cc8f0912a20c94148839319220eb26d2c04f22b928be5178d59025d26b60718e2c87eb034c1fa41fb8b9607ea101c39d0405209e06988268d571174355466b81b619aa3e1c78b0f851e3e6d1878e92bf1e2c4af47e9873226b2252c5cf09490e0e1c187e8893700f424d43f5808a0fd2687c1c726051c4e2ac8712893b00f424e4cf581c24f72054c1c1015109561368254827b368c09e46ab88f61aaa53cc6d914f1339e2e78ff8963703bc7804b0f961e4d12588d2b31b492c3e5878b110b3a2c6a66bd17d178301442184a759d0e29d23dcc4070f712ee603c84c6976f04944934bb5858e37225d9c78b22612ec62ac85eb24d92e4e3c5820d10e12dde2ac926c96e308340ac4b69a39a4ee259ec15901fa055a599c177166617143938d4c966705dc2e34b138e36343a57ac4530bde1c9c09f8d4d0b1917be3a6845323c507ee0fd85ee95e31c343214195872e06524cec99d05a52b9e07382d6804f1d4c0134a878dba3912542c3bf1f451e662f9879894ef25447ba4a758ab236fa17ad1df05e9083e6ca820f073a0f9251bc04b009e06da50cc1fd036d27fe2eb878b20b925ce39688e08d0f1a74343897315e10bd613182f505a5268e17a843c8c4302e406685428bdf17bc310424ba3be092a4ced25f05ad1e3e7d1878f12f91f6e18f87da932b172c3bd47db8fb643aa4b9c59915cd25965808b1d24ce2c9a374c5590dd108a611486c292bf08349d743bf8aa617341df457b873e28622bac7370aa61ca21ddce1700690ee61dc83bb019d155e2ec85570aea15cc20f89508aaf17642aa855712a2109c2bd495b85a6337416b489f8e76178c82a4841913e10b4778470b8aa61c2a0f0c1e1019d097e347825e8417350410580ce898b145417c80ce84bf1d4c6c4875304be13121d7c14519e9097e5258141004219f44a984530e4648fc95f85f304be35049664251875e094241dc5cb0c4a187c2f78d408f1f10744a84139864604e22f6c5ed095a1702262c4c50de11c2e39b878e898b13143a98a4b15ea295c34e874f004219f4229906f028248fc5728e6524c64afc33a811104be14540fe8150876f0edc06744c58ea6292c26287531b1219a62298e5a898b19a426286f18d3a2bba359c31b184e2982334c69d15c913163a9869d14ae499c530437b87324e2a013ca4b004d0cae2ad8dbe804f44944778f991496009a0cacd771b49009e5ba8027224a23bc4178b4b032a4ba4589419596964494477882f16ea0c64195822d0e763c3408881951baa2dd42dd8e631b99065614a819513a237320cac9f90db20a5498e8195177a279c37586ed1aee033c0b68ab8832b23b47ff88f50f4234a492285df0a3225944ad84c5176906461d2937b0bc6057c1bd41678fe2249c77881110322059c0ca4201895e1afa0cec3a1012a17740d94027833a009c5df8b7717261cbc3658669150e08045db88ff0cb70e947ff910120ea177c32d93aa8cd341bc0ce465b82b627da013ca4b004e0674334865b1bce19a4385865b96ea2d2c1d288411e46056c32d8cd68cd3373c5c84027949606740138ddf073e176c5ba8b4b074a2104838815b2539009e5c88b3d0d96009a262c5e3177108060af89a283534e8498d40c58f16081c062419d8d6606745df8b7717262d34365831d0352257c3b29219106e212c36e86df065e38145e08a75098906a65bb83a5177e1b2c5d986b303522edc3b2884b2226056c2e88743177e1b2c3598de083530e9418e87430d96152c80b88bd21fa23fc31389110bbe178c88087811776381436e85d7040209f430f87690d8106760ce8bb116e24e446f3419d833a27fc33486f1063a0e9441d899d0d0e44f434b81171a5e44b44168839220206a241dc9ff033a377c33446f19666265453b45a98f1616a2334c73b16ea2d2c6ea8a85063a25cc61386f120e106760ce8bb12722377a0d4c3791b4d06760ce868f1bbe06764ff8b7516960e9494b8bbd107617445b48ce7146e08042ac819d0bd619a43a6861d0b1e4ab409681a90fc92da65ba8b4b074a41c4420811102b60e7c899483b96ea27fc5a59297177a0e9418e873b0d662da433e8ce7146e080441d8dcd27661bc4691878102224aaa673d2590de2400a5b4c9ff16962dd41d290711082436c6ed811102b64ecc6738a3693ff2e445b489ff1bcf1b2c2dd4de1a6c643f26efc6cb21b5376e3598ddf0e7e1d548d388ef1142223c5d88bb50a9637b42b388451bb6044420387b92765377e35991a716e9092610389d7049223a23dcc5dd0f71335e9278bb490771d0c45e90fd107624442ef833d067e1e04123812d0dba335a6edc8ef0d66373445e4dd98dd61bb406749c78dd6271c28588509ba70b5c81c8cdc8e171a3c3858b329b9f2cf4385c5510e15373636686cb175535860b68d949abf37346b084b7096a357a6b0cf9d097a35826e6cd631f5a12e47cf4b159c2a18922a6cd670072034c2a644c5898a2d324e8c3a113a10d9e1b389dc93ff27fc5c944c5846e2c5200bc0170989) (q (ReplayFast.packedGroup 6 0x9bc2d441fb8f1607ea334c6331c3515562aa894e841f02cc10745eda55e286228dc9890a3516a62788cd4859b02ec16644f98bbe2fb21c1c0730705126e23b849a84b7037412d44698db22dbc7488d9486bb38f442243518b361d521a1c6d502c90afe1a1868f06860afc12f867d0ea636245258ef90e7617b434e82fd95ca1fbc4d742bf8686097c18e8753057e1a3c1a842bf8db219f498f891b05fa1c6438a87171b120c4415f89c706ba1b142c984b10cf200cc80a4351863a0d0c6f08a4d06a211a434e87ee88d31a7456586b315c90d4618e83430cfa1d4c14b8d892626292a1a1c73b13720d4423485a9224a23bc4178a4d06862e6488e81111ec511a62d484f90e76293433486cb1bd62b6c70184688cd30c7436c84f906a244944768fff0e7617b41a18a0d1786166486d86e9178e3914379889e8bdb2bbc74d8eaa8b530c741a883478db235f41a3891b00e2023c6b08d7719be1c9421b81711ecd0d764eb85d70bda0d7227cc31d06a24c7c38b86d9040e175c3c585a9057e1b0436e9351122511a65cb893d15b90d46526846906a213e46ef912511da3ffc477882f21b63a6c39d86cd15122e6488e81111f462f1c0c88e450bc62de436f9057179a19a45d5435188d2293418e8ddf06a129e60a18cdf09610d461a882971cde3dda1a8c73b06a23a6c3668a8924ce2f0a234ca4d063a11a46f084f989f20d161a28b9489f34494477882f21b61b345448b9926fe2f0a234c31d172a1e2c10682510ea635f453c82971cde0c4400e8019003e098427c86ad08d12e563f790da88d335f436c839d1dc232a432583c508d21fa256dcb95127a2b6a2d4c39d0b520bf2128c36b04a1378639b8de09cd3254c3534a4d8ea6295c6ef8a4c9ac30a543f48ab906f6143c6b042bf8622175c103839d057e06cc5d98d4f11d10bf698f86d9073a03146be82d305fa4efc1de44f986221e2c1068b71107613e41e287e8949b29341a18b4e9bc31b647064b179cd20d421bcc25f21b50c7618e825f06f10cf62258d74863b3bac1bc8ef50d1e1d4c525867d1df20cf439d87530c5a292c33e872d0e9a114c58b8e4d162619e452b86dd2742423c66587650746378441b8c2125360c74565433d8ea6292c33e8b17067a393437688e90be63b4a19ec7530cfa292c19e8ef988a62c4c708433d8ea6295c39688ff1ffe1d9441b873b0ea618b4525867d0e9a114c7268b130cf21b749d087810746308419e925125364d244ef4ef58d1e1a745564ee59dca4492775c7531b120de2774cb071d262c2a772d27911dd3b8662c826d18d53b7618283e490ff1e2c43f4edb9b46154c6d44cf381b233ca76bc19325ca265e36e899699db154467647d7873e0dac3eb4ed393ae35043e143638e460d8a768c36b041a4e4a766c36b0c453b2e1e5933686570cac01a872708ae16522d4c36b0b513b160a081529d8707fc6fbc36b2725248e6fb908a8e2714ac44f46e98dd2246c2e883a10f821c4c6ca828f05a51d5608b892321761d52760c20d0c392b463668ad092333e5447747a39232205a14bca79009a0d1a100c1db019d0226044808f1bb208020cac2970329192e3c5899486f31cec58b8350863b1cb43b2884b0f461cec18e433d8e5a1d9442587a30e762b2c561831d874a486418e833d067e192c1bc4ebd816e4b8275cc08924753ab629b84ea8c7f1b3c1b7863f164d196632c8e648fcf19848a042e7a38243cc173458f8fce48742c74ae194c62b8403f8ab09cfb128c06747498d9e39f2234c59308d21d2424580269d531a4c5704bb580962ed274dc6cd17911fbe36687ee9d2f2b343498ba89d171b3c3658aac9d0f1c8c35f4e7d86161f1a73dcbd908262f2a31ec6910c792c9e3658b269ceb4bcc4704e739a8212224bac41112e934863978f4e9a232c845e2807f151d00166888d210009273621289cc9cdf29e4024834686db00f41b64359886e0d6401a42019bf201d421b8201006915d66d185749cd31c1c22d4e578c52194272ac5150d45394636586cf16152c9e3678b269c9b18b49634e4b8bba12a49b58712816309f40ad80b09c8715644024e418e5e390a2bac4370ae9128625084a90d450d761ae80ce86df1b3c1b74625890a1892357c635086e1abc03a8df89c7f05d42e8855f095e171a71ec5bb1bc138ee319835986b2386a710c0b901761bba357c4370d721abc05f8e2094df4ed49d893ba88930ffc22486a293bb29bc169441193ba10445ee4dfb8dae17846fd86be882310342088bce93bb103c2088bc487d33fcc1f444c18d9a1b2c5e7445b8e5e40f2114c45b13ba130406682289c6b00c42e684af0c9138c625285cf17ae00d2715c1cb1d1538863198df920821bba70dc4a70bc11f0625687c0975f1dac1ee8e12962f1b3c36686cb162d1836905860c84ff09fc5d74df783b6163215dc07f05752eb66fb847d17592ebe316832a87fb0ff45d7432b9ed20cac01a4e118c5a250a6fbcbad08ea11e47ec41ad806210ba057c0af035a0f925d6cdf708e211dc7f643e9975a14a45dd410d87d204341f04ad9a1b62b620b1cfcb02c63b6a706c5d31249358ea14918d01a6358a705cf3d08ce3d026ffc07b0d8137ee17f829e9bf31b043618077086d37de7ee847b1fad37be80a8fbf07c92d4e028842e85533b8c69f82a91e5520a606e82e1061e) (ReplayFast.packedGroup 6 0x21b227dc0d101e203ac69f80ef1d6a163c79d803908ea43dc46787a90f6a3cc427d8e670312209c04083e71e560a846d28db289f71ea43da87a70b1e3cec0788f3105ca03ac69f803900d203bc75a80d109f633d44368f39037a3824082897709723cfc2de8a290306061441383891e5525de0428083054a06148aa8f2a89f702dc05c80b309fe13ec79e8f3f12ee16f429c904e919f1ebc4158f3105ca233a48dc2af061d163e0788f3105ca03ac69f803900d203bc75a80d118be163c79e84ff1e8611ac87b87a70f5e2184436882b038206ec0de8f451cce382442688cf9dc60abc67b830e909b03bc0ac81050166161c2bf843f07d621322c7c47f01760fdc82580f11e620b940758d3f007201a40778eb518be163c2c28e09119e13ec79f84c9204217ac29e48cf837a0fdc06880b32136292467b80f51d8e38f22c7c0ef1d6a3d0c0788f3105ca03ac69f806901a202dc7a285ff0a0207048ec87c5030a06242d2858f1ccd1fd63978d7a8e471fd406e93ee8d7330643bd40b189521b5c1d280b10dba34dc36185df04fa41d48a38e0486b712a4097839f131a2f5c1ad8509012a233c2b086db1a0e1ae409986a305261d3439183291b691c8e36d84a919c204bc04a83d312362ebc6a78abe8d731c9438e86350d7236d44e8435b812a233c2b084a90db60d6c66d86c30e461c9438b871d051e4e5c5b38db50f1106d60da827d1b5915860b98561272d02c63a183a50f0224444218e050162444a5b3c5dd025e353c2e04af997d22be45b34f098e6249821c1c39d271e0a541bd87e90cd20e44287861907053c1e1ce86d9052a0dec3f4850f185b388430c899c918f1b649c782950e4a37fa449c743074a4a42197c32f118e20d4321889318592be654f8af8856b08c415a497b8992408440a8f2108524e9c4bd8fa28c1b18345d64f058cc20c0c8cb4a7d94fa045c5c04d398b7a4e320f0c50703c11cf639e8d3924b5350e0368d429e0718c45814db9847a31646dbcdb91e0236dc9468b029e032bdc6db8b2c91a31f6494688d09dfb1b3c96e4efba0d6447277cc22d057d1d161d287448e931a743a4481d8d3a07ba15bc235056a207483088c3254a1c3c15b4ef38e5e1ccc5a541af835e2c22775c1f726711aa610e86a89dc31ca481c810b1b553b4e06d806484d70b841358f1a86831edc876834108bd39d607e917d10992eee2c8858d0ab2413a599cb1d24e62d5234ac07100ee139a28fcbad0a3e1a5256ec6cb1ce9005e00b898c8d2f38d434b900e92db3d9c3928142802f0e6c2e886d709522b744b68b330e321c8c308801681431a44207819301421912119c2331589252e3998f188d3315444a584071cc6375c5f38bbb15e61a6408886cb16c208d47794ec78b0615f481c4ebf99f24c3c24b42bd857a08f2755c8ef11da22847ff89969d37035c5c44cf989de12d4487442ba1a2218427e8cf90855393e14782d89b5300c470d41ad803606b2377c5090ddd366628a91e09a2f3cf427e8f449a1b34347278d0d1a2e3662573c39d07962b9c4ce49fd93fa1e3c2a9801d207236a2748c751027119de3a086769583142435145818b022b0273ec5cf0952192272ac1171d8e26c22d5c4070b55392e2f18e529c7b014c01a4e2b8d9e1a2c36f8e2a9c6b1b3c715cebf25b92c8636f91dc95833bfc0ac49cd822e2ba2318cb21022e29b2253c5510c622b02224c6d71c95101636b8449094e1012094c1291399389e3168457094e107c2024e1b9c5e10b42bb445b8da6116a31ec6cb0c7937c61cf81ff0d7937ae18f938e88b708dc22d4ddf8c66289a127c76b049d36a68cd89dc9afb1b5c78a84a9175533a60a0895319d2097438f485b9bb23f1202cc85b00b10b2636d82c9057d28463838a109af3156c01a4ac79bae1764563411f803605cc08f92c49ac31b5c253841b1d291efe41788430f7d33563168dd9258d2fb62ee80912329005e36b90330d7e17840458016978f38fc71d4bc38e4610dc0b993969757395435f4b97894e00d25cad14f116126361cd8add0e462632250c4a7083618cc96f417182e2047c0d8444d8dae1282224c44d08912c5e58b8e2b1be12c5e0e181c71c4d114635686a708a21222588cab510992b6e6b08cd88edb376456d46bd82464bd2251c4a31aed00b61cf87251e1218d4319802d0eda1af40288d788d7b18d431987250dae1774610802d0d7a13a256ec4a9262d2b6e36b8fc50d7e0a6c73e498d8bba12a41ad896d02ea2ccc4c64abf8dae12a41ad8abf1bb21a8a55fc5dd095205bc2e24ab5806646da526d31d1aed1efe88e87bf2235130e47b88bb11ea1e8447788791f1a130a506ca0d0ed915ce24285729363057c7d7413d8aa6368c39b83970dae375c78a93970c9626c40bc902901d604f2379c6f3247110be049842e94334a3c56a4a0d853a2c424d8c553136241624dcc0930846233a4cbce45132e125228dc4a902861fa4391851a935f2afc7d781871f6526262a9835b1e2a1b7499146978dba09f47e243458d1e0d144c48697057e08b43748b168d2f1a5c55a49898d1e1b4415f822d162d253e34e8aea84570c94115493d892209f4362456b882615aa31dc117066218ec859489f84be377a422c62d1b511d562d285928de74e848b94197a33e065a374c6cb0d9a2d3a115c63504551ace2a98e348b53)))) (q (q (ReplayFast.packedGroup 6 0x340c0788f41017602e40598c5f1e72000469f83fb1d6a35ac79882e309f607140e48e671c12161479e88db0f4e21846ae8a4507d63cfc69c8ee109660db227dc03900d20c2468180d1231a33dc10e8e9e87f73ce40df80011a7e340c0788f4101a200e41b38f428003340c0788f4101a203a40738f311d6a06fc7a1836700021ac21b3c60311710c2668180f11e8203441848f43050e34fc0738eb50c0613ec1b383fb21ee3ce43d681bf1dcd13ee62f84f509e213bc7a48f3d1e7e15f42c1896e87f70a1c69f84fb1e7601347a180e71d6a03c47a0860301d23cc41848d0301a2317c1b390f70f621be437e888b1e923d1c296852109660fec32b436789f63cec1438d3f01ce3ad418480f11e8202cc62f8003007600f46d98ee306ce3d243918f3d0cd638242c3857f1ce91c8e27d8f3b050e34fc0738eb501d20c2468180d10b0a21947048c3b19750d9e1438d3f01e23d0407483668d6306fc67a872289f70a1c69f80e91e62205c46e428789f63cec14380b301760c2405c890b1d6a35ac7988d0301e23d0446d888d0f4e0a9442b8f2b0df23d2435d89071e7d13ee14380b301760c2405c890b1d6a35ac7988d03111a0a8415782a51dc63cac029915c86eb13bc79f4287816602ec18480b912163ad46b58f3101e23d045eb84b3061203c47a084b71e7e12f479d83f91a72399c26880b3017602e44858eb51ad63cc468186bb0d623cac16f82a506ea13ec143437598be0dd45128f38921700e47a183091a0603c47a0860321ee1ea43d687b10f6a1fec44588331cce292479d8b3d096612dc4854b3d9a0603c47a080d1016e361c041852d1b6613bc59e4a499e8600e468190f70f62222c3d487b501e23d043018309016e12f47c18cf91b0e2d9a1b6cf311dc60db48a784e293d7399c485ce071e7d237679e8d0301a200fc02f87a701e23d044308222861303c47a08f45061220262fe8f42861303c47a08f4509e6340c4858f3d101234fc5a38eb501da3cc401c80a91e7e12dc1c48cf3061227aa054c0ed1e6202a40788f4109e6340c0688b890a5a22143da8a4911b92e260768f3101e23d042798d03097a1aec79d8f2b171213ee27d881297130a9416f82851cba08440098ee31b5642f474d81c70396399c0828e08968f07040788f4109e6340c06880bb0dce221c457852d096612dc25e8f3f1e7637d44dd46e79a0613ee88288da81533d2427d8f3101da1b9c0544977a1da49f2054ceb500d203c47a08d0301521e9c46d480992163cf47a288091e7e03c47a08f45168e25dc79d4b4799f22214437890692ef3cfc1f880e71d6a07040748f3101e23d042798d0301a225dc79590bd171125de0268f3f01d203c47a0897722be0db667b836d1dc525de1f880f11e8213cc6818d8e9013039c75a81c101d23cc40788f4109e603444bb910517121be4404497781ce3ad40e080e91e6203c47a084f301a21be47a486bb1e562e245a390ed12ed2d1e0738eb51a06001c87b49779a0603c47a084f3087d242e4858f4512ee2d1a404c8091e9125de4bb8f3f015603c47a084f31a06034468387a70f6222ac4458e809a0f340c46d497781e23d042798d0312ee221c442910510de341c79880e911b634fa683c2e51a06341c1a68f469a0f3d240788f4110ca241c79d49779a0603c47a080d10a5a12dc25a8d3f1e7603a479882e512ed2d1e087890b9a7e03a4798881781e23d0437c86fd1e923d1c32f8e20821f03c47a08f4509e6340c0688069021e38240e58816821f01a40788f411e8a13cc68180d1017602e40598d071d6a505c79880391a9e2d1c0878e671e72242c4f584bd1e761be44bbc6fd1e9221947a3490b820a00e47988d0301e23d04068890b11b61ea43da89770df234da6a7c0391a0603c47a080d10f4e220c030852d0df2242c69bc4bd1e92219479d438980723cc403480f11e8213cc68180d1017212dc679852d13d60a84152888319ee3cac5a3810f21ae399c1c48f389a0f3d140e0806901e23d042798d0301a2205e43687c51106169429684b3096e205a681c0f118333d045f4c4791e852f5e37c8f4896cf36cc59ec58f1e7d213637e8f30902f164c79f44fb81e21be47a043678df23cc2078c0d101e203ac69f803909f63d241b3805f102e21349ab436789f63d241b3884d1e852b4e15082a522ba3caa426c47508fa11ac79d8f4710ca3cf21b3c7a710c2442c27d8f4901d634fc0778eb518be0d9c05580ad038206fc0dd81bd1e8a3ce47338e09004a1eec90883731e5639dc771884d0b0a3cf21b3c7ad0ff603bc75a80eb1a7e03441b38db3031a079a2c7c1850312399c07f8d0286cf163c1b34abf911a292615288098d763caa2c7c7a90f6a1e9c88584fb1e9203bc75a80eb1a7e03c479880b70d763cac16f8827054a06140c482871cce0dcc59e817a86cf1ea43da80eb1a7e03c47988f3f26e63cf41b3847f1e7612e440484e305420a947718da51e550d9e79f93731e7a13ec7a48c5f0b1e00c4080810306cd163e79f87ad0ff61ea43da84fb1e9203bc75a80eb1a7e03c479880b70b1e29242fd8833201a399c0c28fa48b1f242c432858f1e7529260778f431d6a055c56985850bfe3d12467c6bb1e7d163e185880889f73d0c2c78f3b01e23cc417280eb1a7e00e403480ef1d6a034423a90f70f4e13ec7a285010382) (q (ReplayFast.packedGroup 6 0x1082087cf4109e63d0c2fe80ad1e760b0c0878eb5028e3824290836788ba0d9c25a8f3d0adf12047a3452183964344455921b0bd2399c2d283a6896b037c2fe87a7112e019434e85a286cf037c0e5904908563f82087c1c11e82038c2798f430bfa02b479d82c308ba0004087852d0966327469f803906cd043e0e0810f111102b67a18f41015a3d142fe84f3096a3ad49e184470f6206144458355121d12d67a080ad1e8a13cc7a185fd028e382425a81cb1cce0e9c2d285e9115e44149e144b59e82051c7048465a43641143d693c2815b0b0c20384651d6a24147048f4127861e9c8688857015a0b7a232c407058611944828e0888cb04b470c422397d6088a1aac001096612f41b88d3e8587367411fc6ad14963d1a0f6d0e91ccd063e0a38e08824b432452240598222158c1618f411e8601640f68e0908f2037c1aa812502ae2d2454181e50b3e225c44d90d10f5a486c46d823f2232063a1aac3551e7a11941fb85710ade0b0c7a080df1e8601640f68e0908f2317c30185fd1d6a3d142888f97209612d4733921b208a1eb446d823f1a7e3b8c0388ec714ed12d60288073033203fc6b88ef688cb0b0c7a08f4303da382423c85631e7625f49e187a721a2119430184b488cb24349e141ed9e860b0c7a0847906aa3cf42b185851e8a17f42cf814711323ad43fc81c103d90d567a182c31e820d5423282c31e82382427dca350cd6411425aceb524360e9c73344659e860b0c7a0846509e210d40008da3096a38242c685f70bea033c16e89451d6a037c81693830392399c79c819907623bda25acf4305863d041aac3550c06125e0a38eb486ab3d0c1618f4108ca158c2cf82ff913628d202cc5511d3a0b0c1aa82ff1e7a375c22e8f431e82158c00083711a7e016479d841d146a0a1c822889b1e7e167c30185fd1d6a3d1469c8e67028e0fee90d8e0880b3088c02284bd00b10bfe6eb845d1e82158c00084811e7625f4950803f2786164c1b887a91e7e357c42e82fe86ab11747a182c31e82158c0008f47004204946eb83711a7e123c225895106aa226c3d688da86ab317c2cf85a10bfa0afc7638f44868b2f2c1a28bc8866b4f0c25a83ef1aa21ea2161c2c30a7a0d541fd8f3f08ba3cec1f7856305960cd469f80450972105442f87b111b50fee16183d180020e221aac2c300020d541c4c5030a850d561aa845d058600042f38f3d1e86158c79f83891e8a141c2a1438987e2145c1438eb5070f0e5469f436da7be16821aac53d058700041618f3d0a0a27847594309855e1e8a17fc3ef08290b7e90d8e6685873d0c759829f89b6132469f8f3f050f11ac0ecc3f109ee363c46d411585fe3caa083c2f90a1e3cba078ce47162103b627a84f31e9236347a240e7897a0452054c4b70a5900061438d3f01d23cc40008f4501523ad40e080f11e82180468180d101da3cac07382c319ee46a2076c1c10c0213cc773891e81cf0a1c69f80e91e6200047a280a91d6a07040788f410c0213cc18487250e421c9c06880b918be089c14f8d1d070a399c79c806b07a102a60008f45061202ec05b80b91a9603b469f8f3101ce36cc0ec87e301520a8415281071e56399c0e38227053e062c07c9224815307643db80b7017202ec6a58d3f007202a40788f4101a2147455580851e763cfc25989ba83b302dc05c80bb1a961b9c69f40e7815200047a28309074e399c0e380e703b2087412041d9816e02e405d8d4b1a7e01a401c80ed1e6203c47a080011e8a13cc6818cf71dc622c46b182af0f520b9416f87b51e923cac55588ce81cf03b479880b7017202ec6a58d3f1a0603c47a0804f00a233dc7718f3b11620abc055d14f0a3902a600083090e4e03c47a085a5015202ac73385c30eea1de42e780e71a7e06240c58eb51b6603b479881d9009e014467b8ee305b63cec15784bd154d076618485a5015202ac73380e71a7e062c6d98101000227dc8c840e780020c242d280ab13ee399c054818501ce3ad40c38db30202378a055c0a9030a03c47a080011e8a13cc18480b7021607640bd8f390716073479580ab1a7e03a40738f311d6a247c300810f8ff607b2055c309015206140ec8f39021602dc0bd838b1e5600047a281cd01e23d0427980d10dce4f6a054c0f11e8200047a2880906aa3ad4076836d1a7e00047a283870156043c1c48f3d01523cfa1c3c0d101e23d0468180011e8a13cc1b68d3f06aa3ad40768f310bd200e445788ad220a1ed4458830b01010d560788f4100023d1427980d106a90db60788f4100023d1427980d101ce3ad41aac601038217a442a87fd03d106f64a38e66820f0c2439287210e4e02e462f82a1054a06f2000c0f11e82000479d93c30f4e218486882231e7a16147a1836d1c1102b61d385a50b7a125c79f400181e23d0400080ad09ea13c42778f491e7a3cfc43285851e8638247a380f11e8202ec05c80b3020e3ad46b5884c837b3474795410781e23d0430181070f4e1eb486887fb11e6486c80680f519d6399a083cd0311b63b4c69f80e9187500067a180010612340c0788f4104123ad430181bd1c120d54083858502b23cf40288a350ff6226c2cf856307f606ec7338387212d0fee8c88ca2837b03c47a082091d6a180c06881bd238a0db61048eb5037a340c0788f4101a223cc001836680030c2439287210e4e) (ReplayFast.packedGroup 6 0xb7400185fb0092013c69f8ee300d2236c06987a70f8a442c2808e77022a3d2207dc12d02ad02b6096805903b636bc1d68f3f0b4a055c0038f3b000617ec3098ebf1e8101160018045000e3bc2022c059015a34fc02289d51c1101160968045000201640568d3f25261b6c21a80071e76000c62f858d0bd617cc1ce81090c22399c1118f40815b10d402c80030bf603ec7a080ad1c1216342f585f30c260eb475a81951ccd02b60228003000e01e42ea80ad0dae13a2022c1311e7e13dc000805906e234fc0038f3b097201141f68f4308c2000c2fd8d5510c6219c42e889b082e1f642d14131800201641b88d3f01f63d0421a80030bf602b470481311a2e184c75a819520fe399a0cac9c3106502b67a180071e76118402c88db0f4e218452c8f45145202b2098c0591e86001c79d8461000617ec6aa8867208a226c90d85a31cce0afc07f8d2c81f73d0c0038f3b08c2016400185fb09e20d5406c94110a59001e02c8003000204c427085d50b9634fc0038f3d0386065479f902109a22cc47a08f450c3a345c7a480d9074e051c7338b171c1233bc07d86e319f9070e00381991e79065602c80010262138469f82871e8504c60038f3d1e8611ac0988f4100b2220469f805111b61e9c3d690d1113606542b1812b01fa03fc16f8e08832b3d0c7de8002826314645d98002800f000c0038f4108fe266411f4007800e34fc0988051000603b425984b71e7e01dc2858d590b2606547a486f51e8e120479041958a3200044328f470dfa3cc417c81fb019d03b67a1847911b61ec444587ad0ff6034c02c80030bf614b427984f509de3d147a48f3f1b5e01dc55f8e671e6220cc0768eb4800f3d0c02c800106e2220426984b31e823cfc27780df08f206544438885220a21bc003805e826303d407e80ff1c12399c0e181ed1a7e04c43ee888b032b01644408f4100020dc47a180030bf6037c23c819483db03f470480ff1cce0fdc0f6845d1a9107b607e8e0901fe399c0e18103020203d47a18c5f026241143d688db08f211f40e0cf411e8e1414331419f80b2000c2fd8355278645fc487419988d63d0a0cac4b309a60dd4296408381a6236c04187ad1e8a1fec69e41259e56209c79840ad9cce000c2fd847511b61eb43fd8833092d02a62c9858a80b30924001c2c308ba000c0548f3b015a01640c281250966133c69f8045031f236c0698376824b000c1e880ac80b302b4001800100b2133c1b840e389fe281a02ccd3f00b203fc73382c308ba236c3d390d101fa0fea02cc003015a140c16180591a5a117469f88db0f521ed40008ee30a8612cc44684e305420aa479891831ad902b67a181251a7e016407189d5015a038c05482c3091a049469f8f3b030a068c75a84470b0a3d12092c0ad1e8e008407180a90586123479d8f3f07de000c22e83f511b6034c25c87a7111a368442b82a10c723b8c027814722ba3ad47958189054a18bc7338f311e92075c17c88fa815b3cfc00182c308ba120c79e80ad1e7e0b0c00184831e7a13dc0548f3b0002038c01f806f08ba01c409281850346067c75a8e6701b643dc22381bb0f4e3d14436850703be0b740674125809201648c280e39e7e02a479d8003058611740008e09024a120c7a18f3d007e038c0ec8a451a7e219c4358371208a1ec4259921b21ee24247338eb50b4a073c08441259e7e02a479d82c308ba3d1c7a181250092013c69f8ee3195218e46cf41259c123cfc0548f3b0586117402c803f01c6043c3d390d1243607b2087c06311b630ec65491351a7d038e0548f3b007e0b0c22e818507ea34fc0d1819f1d6a399c71c90f68153000c161845d08fe3cf40548e0901c63cfc0ec8a451a7e219c4409045033e0b7a071cf3d1e860a7c1e840a98006000405484c9071102a6161800308fe3cf422e8f3f0152038c0cf80ac81533cfc161800308fe3cf422e80a901c72204056c1d91a7d02a600082c3000612147a38021028e3ad473381bb08fe3cf479f84f701b63d0c22e818501523d1428381df019e0b7481640a9824a28f2001cf411e8602a43018eb5028e38247a08f430152180c75a80031e8a0b0c22e80ad1e7a13ec51a85a5208a486c73385bd1e7e24240ec84b3070d02b67a080a91e86180c75a8523021d02a60568f3b1e820b0c05481471c12038c27884ef1e7a3cfc24080771e8e03b442640e3815202b479d805100b2043c79e80e30386399c0cc90e8821f000c7a281d5015a3cec0288f41058600041fb84810a223d1c01080df019e0b749c18e6701fe17940ca803481c73d0c7a082c308ba412407187a71b91038e43090d1087e004409840a99e823ad407180031e8a02b479d82c308ba043c0c78d3f11b6020c0ab87b103be222c2c78f3f09de02a20c7c0e300020dc425984d31e7e13bc2968887110a441443790f7000f001c24c410f9e823ad40018f45015a3cec7a182c308ba06140418d3f033e399c0dd8ca30ff2436408783fa8107038c01c88db0f521eb43da87fb010640d441984b313d5043e0c280031e8a3d0c7a0819f1cce06ec65187fb0b0a28d479e4003815a3cec7a18f410586043c0c2800303823ad2001c003031d07062fe845d038228f43d587f90ff6226451a85a31e7a1a742b74003821e06147a084f31e8617f40568f3b058611740e5836721a214840988eb50006))) (q (ReplayFast.packedGroup 6 0x2640c28fd50f96013c75a81a70159013e0018db31e86004473380f91faa1f3c0dd84011e8201640ef804e815b0e840c28e670006000462f83151afe09a41478f2b1eba0f3c79c4013801a03fc69f4011801a34fc03b8001015a3d1428685bd03b6033c00881851b5e05fc017801b0216026404b938f09aa0a341cc82f712b500460088f411e86003469f80ad1e8a14342de89bf1e7611bc0018db30aca011c0ed800100ee033c0708e0901ee3f543e587d12216218442f8a551e7a164c25984150026038c56b819b1d6a180c4d640e385ba0dcc14d828b1e5503860568f45001a34fc0018a2903360562056c0111e821244020c0df01b100460068d3f0922000462f84cf00223d1402085b9015a06147e980d901ba036c7988eb50db20f52056c0410b7e317c000800d1a7e00447a28f43015a3aec0e788811d6a111c79d40ad808216e40018fa318be00040068d3f00223d1426785031e8612446d980ad01323f4c440925f01b2006c79d82bf01ba05ec2b28a8f1e620e6436c924322e102b662f8001001a34fc0088f450922066c75a80db01b1010662f8001001a34fc0088f45099e140c7a180031b6628244df85930962066c79d8f3d07d63ad42b284610a2d004626785bd03b634e45048031003e18cc0d0908b01361b6471b8611221d00367a180031b66000403c8041001a3ad406a818d020200447a280ad1cce16f40ed90211b7a3cec2b280e11c1238b42fd8a6481c316f451480e303060e6c3f28620815b003475a81011e8a000c6d9818d00223d0c07c81bb009e077c02c87cf1faa02b479d87f7204242fc6ab40598ff20382006cf4300ee000c6d980d301f63cf423588db001a399c0c583e701da004402c8f3a801b3d0c07d8f3d08d6236c3d6889b0f5221743d38861092203d47a280031b6616f400690211e7615941f68a071fb6168420c84ff0d021cf2006c49101ea3d142de8f4301f63cf4235850d01a63d0400881851452410c0068e0881f7124407a8f451e86000c07d8e67020600440c28a2902a9040e3098a6481f70ffc06980031b66062c1f3810301f63cea006c4f1000636cc0008c5f0bf6041c7a285bd04d218546d7860f15ae0b74018800d271a07247ac83811e71041e07b84f1039610ac67e8883112e14b46a985a28203124407ac0d301b1039e7a180031b66133c2c98fa3255a11fc2418f3b1e8e159406e8f31176a3b8c649863915c903667a18f3f000636cc01d80d91e8211e42fe805f0f4e1eb444d80f501ce3e1479d40f590c23cfc285850f1e7a3d2436f927c81cf3d0c06c8f410bfa11e427980031b6600ec02f87b1111614b425989bb0b4a3e8c21480079e863d0423c80031b6600ec02f87a721a2364470480e7115621842fe84f3000e3cf4247867d1aba11142f483f3039a19da003c0070add039e0018db303a2075c0de8eb481b33d0c000850301b2150c0018db30076317c25984cf099613242668d3f1e7611d40c7818d1d6a0f545128f311e722afc3be8f4881b3000c5b84083a6e6017a008c0831e620044080805318322b4c4814083983200440808053000636cc07380f91cce01cc07b8e0901ea3d0406c80410002063c46d84b3096e441479f83f91ab234e410d8f451e5613cc0418eb5020e0f2c7a48f39039a350a080c1011832240a073c0031b66010400880e701f6236c3d490a3023a158c48182a1031e12cc8f38101854201e4000810121f60aa2073cf431e82000c6d980411e7e12dc23c818e80233d0479d801108de3d0a008cf411e76000c6d98f431f061edc3e780d90aca3f5400880e6820701dc0018db30082236c0c784b30b2634e42d280ed1ccd04067718f3119ee38ca07fc4d3000232740018f6309a60fe402684308107000c6d9818d0c02020a07dc45d00022fa440a8f4081db000c6d9818b01f21e9c3d491f30f6a05a40018db3031600040e381c51e8a3ce428688f91ad20492071d21d2206060a056c0031b66061c0568f4281c300046de8503000636cc3f1881101c23cc46b682f70cb903860018db301f206ec3f181690b4a00046de80ed1e9203840f48f4320423cec0018db301f2013c7ea85ff0f963d14430858501c63cf2076c2f900923cc2056c0031b6606ec6518f41009e036c51e83e71e8a3cec2c290211e7a1694235894680b31694810404f83ca000c0a9404981c2079a022c0031b6603e427e8d0f0b4a408479d8a5925ae3f52003c02100021bf437a8f3105aa3d22001c00300b2001c79d80491c1203f40228f4106aa3bc4076804e808b001c00180451de2012470480fd000e3cec7a18475015901160038f3b1e86000c2fd87ad1136011423a85a3000e3cec7a180491c1211d40a08026808b011479e800100b2000c29a83711a7e1eb43fd80491c1217ec0a38eb51066399c2c280491c12000c07e81d71c52051c3c5861e8093011479e80071e76016462f80490062040408180ff1cce03ec01f81091e82045471c810e822b141424186628213012407f8e67000e119479d40fb8206040401880451e7a001c79d8f4318be11742378473038101260038f3b1e8611d40248e671e86000c2fd921b0fba411444e87ad0b3e158c056c05911b6013e6f18d3e8093001c79d80ad1e8a072c07d80491e8213cc0cf404980b2179400383a712fa0dcc2d280451e7a00042828d010256) (q (ReplayFast.packedGroup 6 0x4844c591ab05b6086c01a433b841207dc8378dd710b21b6420e85510fbe0e742e68571066e376c0e443378db2090410f83358526098a0e4c39d03920a5c79980cf02fe00d4227813b26da1642197caf91b123904195cb8f17ce2f8c4498ba885ef00d46b98f3685bf1dac02b41c58eea09046ed40f181e20c8419181c505be01dc01a83ff1cb50b7e078872506420c8c0e286d90aa21b1403a803505be0fdc72442df838a03c419083230db21c943628075006a4cbc22a84570d110b7603b8b96838b049c7d18e5b01e207143928551066e249c36c839d0b261afc36e8f7700a610940268865057e0b6c0c784c107d20c1c9248dc084c71b0455186c4838b03c419183210db20e740e28ddb006a287c7bb41c581e20c8412040f181e224ac31a86d90ea20e742a8873702823ddc0e28145084a09046ed896281e31d4449581210c6618d436c839d0aa21cdc0788ddb12a105162ae814512a60b741da802f04c60dac74842dd86464b2216ac05309110b0e22791431af2164215dc3410a390aa610c8cdc854b35dc1c7429fa742421c169429980a6386a146c2350d0a19c204bc09701320e7487c428b846a1b44209832e804b00943634007800e19ea143c3a313090a1695984ba84d7106c202402980524e9a11fc6cb259508ce18582ba845f2ce408b8a7a8447447408442158d1e2be2107c0c11b863662105c7651a4220dc59a41ada0160422014c02f0052155c0d6417d9f46347c6d4817c83f70c648a88d2e83db18a422d41e98eee39520f3c23102c90776367804083b30e9496141d1918208d419d41cb824e04843598d750ae901260df804881eb2e1407a40038036000a027c3a1009d072636c8e4e838f154471341c58c5a377a0b8c39b02e1069e38e81a683870e8475c41c18e6e38320cdc78b0335003e375800e837b1d3419540898db202220ddc78b041506d69ba8eac815f0e7c05741a78e2e0d8a0d2c7371db5068631686ae833f09bc414419b816e083a0ccc36b1f71065636789b6831f3dd43b588cc82f7045452586cb15b105a601e8d6504d5056612f9124822b05640b48b7506d604543118b90822b045439d816916ea097c3ab88ef10862d2c779932d20e222f4116811102f6375208ac18f0bbe05a45ba874b177e15440b48b7516963bcc4fc873b04be1d5c85788ef177a3b345c89071117a04446e683370229063e0b48e1f16e905ee9d9805f1b9905a6199802702b3264c5df415786a2011a08dc9930235054e1d1814787063c1a098c6cd0f4221f44598d25081e189c76b4125877237aa04ec88f1142027208dc11b16c1047636e8e3482371f645ae41158e6e15447138844814f029c57c410f8e661b3c480410ba63a1dd41014109974a2d0454f8ac8820f32dc2318caa82072a7c57640e781ce2c22080c39d1afd03fe9d0909505a503ee08b8f0881f329f459d40f795f62acc5508237158503d66bb8c2081db1dec38d838c81cf08cc5c740e38aaa0eea070c7730e360e4a06cc62d1425030e6ec89e6815b152c75540a98aa615844c48ea1086d029e1268000814b158425486d71f5604bc2248091086e0d6414c8132814712440a1409d8a961ee2041c0a51d6e08b4477884300bf17741d08095036a274202cce850151013e04782d6808f264c5ea87d917b101165ec83790d962f52020c73302d5004e2ea82be8023008403880752402030c4c1400d89f207747f840078a2614242434003805200bc1d740018002011c7a2400180023cec02282c308fe3d040068f3f000612dc69f804d0966010475a884f1cce037c2d3800680070b0c22e80031b6600ec02280011e7611fc7a080df00be1ec4445800d1e7e13bc2408f471e86010475a852d0bfa3d140ea801080033d0c161845d000636cc01d804500823ad40068f3f18be0fbc2b283351e8214142418f4709363b8c00087a911b6018c0878d3f187606943158bb5223e3a8a000c0031b663d0c2b2800d1e7e0fbc02282c30076117419a8f4109063d1c24d8ee300823ad4000885d2146105425984b91a7e497c0c2819b00263f52023c0450006011a022cf3d0332000c6d9803b009e01140c2800d1e7e3cf41f880411d6a01bc62f81d9148a029c69f886b2146066c3d88e6700c64d2c07c80dd0f22046c798822f0c563b8c0258160809f382c7a080df001a3cfc79e8a4510d61ec4001934b1b65011679e800d1e7e000c6d980451e82382c01d80df010501160068f3f1e7a0fc40018db3000200ec7a1828708d634fc52280a71102219c42e8f3b1136283c2b284b30b42497c15f404183ca000c0ac401381f2399a008c02100021bf437a8f31098a3d22006c0131e8a0044733800d1a7e3d0c248800101b2010406e8f411e62140c26780e7176a3cf4235804f030a4f3c022404f800636cc44082bf1e7615941b68a588027000c6d9800d1a7e3d0c00984b3099e134c7a08f3b27861ea442e8a0f1e7a011e2c28154802714340018db30022399c07c800d1a7e3d0c00080131e76011c04e809b030a007c7ea83e709621f2c05185a518fd011e0018db300263cec023850d0022399c07c806b001a34fc7a180010542013c00f804b09623b8c2d28475128e3ad413482dd051e3cac10a8285102644143c993c300be0fb47a080e71e79013e0098f3b000636cc0088e6701f2003469f8f430002) (ReplayFast.packedGroup 6 0x52472f4081804e010c22c87371ad62eb45a9815080871cd435387351b1232541eb8c3f078a327c0df8735040a2be438b876f088e0a841888081019618646ff86a319a6477c02e82bd18d6301462c864f0086035465b83ff0dc20bc4065909d096612c42fb877d19a10206102844706220a8464a83d7187e0f1464f81bf088a1dc438b871b0ee61dbc6ca84ed1bfe4e3c3e091df00ba0af46358c0507b63164176804301aa05fc1ba8c290f6a062404044478e6a36e2102c7d9088e4bb439b83070e2e1dbc38c8bdb224a23d43d0820517ca02b45688be11afa2f32102d2ed192a0dac222844725da1cdc89288ef105e2f6c5b187170ede4d745c689911536081401384498b363332223c7351b121c5c3b7935d1bfe111c35d86df19a5111e38b876f0e2a1c645d586a30d7e144c2c544458e2e1dbc21fc07500ee1b12219ccc70866009a21ecb6316722aec3a28b42886719bc9058471195510ae147935d235510861d1815b0f3905ee39885e30a961e0a08ac6df0e8223848478aff245e423446288d7039a395c38082ed06f9009e4c9817b022a227c01343bf89520efa20dc54b0bc616ac2b3417b969a045454f817a8833035c48d4417a4ce045c5c38aef1cf22f92202c11b02ae2a52200c15911de20bc197900b1ca10fee4bf89de87eb01d403b85e087e70c94698435d8fb20d720d6c22d03590fc657f86cf16390e862cd83a087cf1b344fd43db836625a40db409d97be027402343d58a8e181a1e8c2bf045a20bc39688bd0dd2402c52141bb8c3606ea1e7c72b03590b264c58e470592376a17cc2f91db90eee5358a71253629821dbc6e91b8a1b345bc41ad835a046a1d7cb3b049a2af21d6c5970c790dde1cd8a0c816b08dc05a41e78d9e079a024c1bf05c601243fd8376865f1b2c19743a78d9a365a1d0c59d008d0e263a9939f066e2c7a1c3c73720724bfc834857680cf019c8ec438380ce426a1c0c06728510dfe033918c86fb019c412437780ce476a1bac06722b50dc629e842907d225d47cf436d9c421bbc284881519c10a2e20982350da20a2c38787110c8648b42b541838d9a1ccc2948182853f407414f4367a18e2be21b1c5cb0bd621fa1aac559089e17d42c54341953a2f9c0c88ba8846708c411940b58da602d219dcbd11522045c51642b98d163bf2100c9cd157907ae28382008307059493f922f11ae09d438140c5852a18b40618351264101be088805e80db18b4099406b86161a5a034cb5114e601fc58140038306000c4914067818a019c03487d91d5e255a034c73b0189019e15c88ef067603143ec88ed1ffe21e4421806700de01a44e5873f00d6278c14a835500da0e8c56d81eb012a28fc7528a0a80db1e048b3834080d701ac036837e86ab24bc47788a1105e1fb4062806b00de01a44d48e8f24d628841168de1057e28fc28d85af14650d0636e917308650cee06287d912f21b3c48c80c4857323bc57f88ef108626a446f8ecd13c50ace36c84ad0d76186416b42ab8342050a070c395162903164c989b301c22604034806d055603141cb89ef11be211c19c833a818b03844c082b3018a24dc1a0878b00d601bc034877b0c96174c51c8a2b1ade1fac74742b380d201b439b89b3145629441b1882105710386062893706821e2c034806d073a378436c8a2b06c621241aa89ef052a0acc4ca80e117ee26cc0bc8de3022e303a159c93700d601bc0348a391ade22a43f982b286c7031449b806b00d21fc4159ce8f136503161a0806700d601b406282b313664c7c52887170d960d441be89ee86a3337c15bc6d9052a2932159c9611302294403682b7136503164d9834106a227bc06281eba63e1c6c9c740c586a227bc1a080c5060e081c3c5806b00de01a4036898112c208c415981eb10321c4418b906518420f6c1798a39087a23f42d9435180da01ac1a8435591be26ca1a0c34106aa264c4d98a3900d601bc2d785e3114622a445390611096245c46f89ef1d9a274c3a1937b0efe0e8c36e837b13024a6c4b043559326291a1a0c99313661ccc1aa898106c61d94411834086c71b3c4c043558e660d5443b887d2202239c46f89ef0a3628543688a5086ab291c03780691d4a2854035806d0a3627bc1a8c37d0d9629421a0c06900da0cee15c8a50866f1a3c77240918bba1b5c74a84eb01220b7219ac3b5076d0cbe3678b008447088c08d413780a24a1c09b84a919cd0ca61278240852f0fdc94342859ba60b4a131d16305b507266c48e40838b07244be8dd7038a093e019824e838b07241ce85510fbe0b2c0e28ced0392112c7bb8551091a264c13181491cd1098e55a81c905961dac7fb8f7702421dd42a887df20de375c078839d0e6e39bc6ed89dd052633b419492fb08961a9c246424f8db218d419a41c984c6072420e85510fbe41bc6eb80f1073a17342b8824f038b00ac0e2424f8db2093c42c81d307962b9c66c828f0779093e36c839d066e27741498035027605420e4c9932492378420e84070aa21f7c8378dd701e20e7419d82630ed617342b8824f07ca0a1419b8313149e0afc14b81c9098217bc19742638db210742a887df1bae3dd409081a106821e3c01a807504c50d0636c841d20de375c1ce87370526336c3628263095a27f43a68c2c86771b6420e85510fbe41bc6eb839d0e6e216419d8f7507aa))))) (q (q (q (ReplayFast.packedGroup 6 0x117400080430ee21dcc3b3876f021a321c62c848d196e09cc06e803d022616dc35c8cc100a20c4a086c64716f9041e283858a81a3000439a86ad18b233340688228818f010c63e93d118c5001e0038647000204340df845d018e31646268485036a312c1b280d780861f2462240c7837e117408680070c8e010c3b98767007a031c63e8cb7193209cc06e82e300c21e9c86193d118c6198465c825b033e31cc65a807505f62ff41f240c7807a001c08681bf04c6117432380430e2e1c5406b8485190e327c33c927504e6037417180c70606018408380ef0f4e334443082692772330206bc03d000e04340df826308ba191c021848d01ae31ec13980dd00c21e9c43090c327a23184330927d1959041e0e6810681af00f422e864700860fb415e830904da31e462e8661191213fc220886b0f6243dc617814d01ad0c2601e845d0c8e010c03187a710c2430c220825709fe31743308c8880c7117403142bd87da00f422e864704e6037403087a710c2110a131c45d0c8e010c6668c851966121401e827301ba329c03083ed0f4e2184861844109fe333c3308c6904af084c50041bf821a000439a8027037e08a43568ccc8453009c021873708ea11ac6508c7d0852136c13984b306122fea0dfcc4d08d63152086c007021a1cd49f3410d999a114c068c7710ee61d9c3b78027057a098c02881130d71001e0008043021a03445be8c8718b2327c66880dd05c609cc01e81cd000e14d40138ccd020e0af48128cb6800f0434000876701a22df46688c9f039a316401e8043190e09cc17180dd0ee233340838cb70a0a40943c382bd037e001c0fcc25b18ed041e23584fd06fd03b602180dd01a60e5406bc11318210346086800101a214f4310845d0dde2df40df40d18002010c3b9876f01a20b6c43d814a81a312cc3b3810d00021dc43b987350ede035c08380ed0cf6034422e86a7037f010c6438c59193e334466980dd04e600f4171819f839a14041bf40d1821a000402187350a8a1a9406880eb190e316464f8cd1180a334c01e82e3039a0abc869410781ae1c5c39a876f0d4638ec264819f004e1a941148106833f1c5c06b876f0d4621ec2598001008611745be8c8718b230140bfc273172a138a069c04301ba034c5fc40d78966043400080430e6a13b4282852f004e1a940bf8c8718b2327c668803901ae0abc17181cd2139043638b876f087e141c0008043021a06d45be8cab190e316406e8273033e03bc40f86130a86117425980610f521ed442e84e3180a21ec66083ef082a010c3b887730ece1dbc66685650d7205341f0419f80861dcc3b383e4821b1cd4812810d090a1a92086c0010086321c62c8c9f196e0374139803d018e207c5fe861308ba188403084b309b61ea460287b509c5031e01e8043190e09cc17187710ee61d9c39b876f187e06fc08684f71982372c1fc84c9180a2f0406386b8821b010c64380dd07050006086800082971c5c3b78ac10d7d000600087351b1200040fc84530cfa1232096c6471b1100060fc845d00861dc43b987670ede000424193c9190e00fc09686b9193631ac78e87af1056010c6438c9b18d60b8413780dd1eb60c3a096c1f90002120c6dd400183f2000424640ff92b608f2000c1f90e6a1c643538001025a254a000c73500021a9c323823d0542010c07f8c9b0292306c0cf8c1c81ff1cd400086a70c8e08f415081f908ba010c3b987670ede0dd46098c09182200fc12b814b07ca067c07f8c0c84af010c6088333069e095c60643758e6a0004353864703f21c644a9823d02960dac15080430ee61d9c3b783e501fe044c634819f190907e69f08027057a07e21b4c73514950c4e39b83f9099210c2000c001021a322a131c73708fe47ba086c05300861dcc39b876f047a2ad4120843109b6098a000c0430e6a391c63c803f021a325435686a7090611743238c8d0626000478e83658f4e21847ed4313808631e406e8f05192e0bc627f87e084af09bc17082571e3904360218c790dee325c02187730ece043215ec47d08ea32aa0fccca708ee33320dac03f007a312a0bfc17f23fe041c2368fb682ff30142368bfa823319e46c44081846e4f1a021c0810282010a065c1b5057d010e065808100861c5438d8365078a0da2065c0810086032c33387191c9103561eb83cb1ef1032e040836b0086020439a8719192a269c5254081810208f402187350e6e1c6408c80d51b6e03dc18e87d90e76449459988ed01963ffc22e845324da2e4c2ef872b20ea38742cc89351ca60ea41d584f513b632ca06ac0d5188d046602187350cfa292c10289a32599032e39a80270d5a292c22440818102010c38c8119019611a493641198102046402187190bde3652040c17f06260c4408c80430e6a009c3568a4b192a0f5c15e8d95027e07e42a28cc705e2115c04086ab187a3164579811b046a2f9a178c66f004d0af602187150ede271a0bfc3130232010c38a87350ede0af40bf86ad05e2271c6ca42f18e6a1ab4013873703f20e84666417f80861c642f7831302fe0afc08c8d95001e010a15ec7350e3219f452585ef19a905fe3ec80430e2e1c6c39a822d0cda424c91c86dd040a3a0c0bf83a3167230841d28b42840b1c5c39a867d00fa292a0bfc7d90e363a0c99683a3184207bc5b640d58e6a1c6462c86ad12a6) (q (ReplayFast.packedGroup 6 0x36243538cc70086321c13786f919a61bec29f8c77007e085c024822d047a018c57c8af7143a232441b8735157a010c643900b1cd5018e39a86a71b1231dc01f87170e361dbc03d9125060a4e3c47688d305ce20e488a833303de10f2024c03f00861dcc39a876f18b20b4c4688238800f000402187730e6a1dbc12380070d4e36248ef8c87198e00fc0248c5905a609cc6db8aaf155a1be439e404980861dcc3b7821901fd00fe150823d0086321c62c82a318ed001e0038063010a00fc0248001010201d2042c0010e6a1174356866e810308f432380810cc2331c65b8c5904e64d3a040c23d0c8e020437c8c5b04e600f460b8cb8810333246588c5305ca09cc01e81890f4e1ebc430882b2772106465e8dcb180101d6031803f047a01240038647000202143308075010232c2042c66f0916009a03ac1b50c8e1c5c38a87350cea1ab422e86f9197232b462d845f239a0622031c049000e00043338673198e1be4669403f8092001c000803f196232dc33086f9197100fe02480070c8e000402187730ede00fc3308cc70cde009c245822505b631646e5803d0312018c660403f8542012432380010e2e1c5439a86750d5a117403a8081010a32b401f845f10c621ac3da87b10a3a062460382a918b5021637c80488103010c29f8cc905e2329203ac0430ee61dbc11282db1b9601d46298cbd007a2da40c440758df2316c661803d0312018e8e691928093010c0008647000e321c3338c7d0cc23224641804917f239fc38b876f00c631ec6e586be80c7037c3f040498086321c64180df0092311401e84670ee61cd43b7807905b636dc15f84b300c60ac486d4063810a25dc3db404980861cd411282a9047a31ec5fc82a10575001e02180070002320c23d80270cfa191c37a8c890ce631f4245847b00860894622880f09e224ea003c67d0c8e000437b86fd199219cc658846d004e122c1128279008614fc3b987350ede314c01e8c25197a372c60082db055e3bd46db400181960004003867d091a114c03a403b8cfe0852000c0cb08ba001c000847f00c6031c01d8081009232fa040c043190a31543b987370ede0fe46e584c901a22f0416d8c03057e03ba024c0cb0076010c642800118aa00f423f8cb3000e21cc32380748077032c23f80430102035c01d810701b603b4617403b8002034c003867d019611fc992808100c6031c22e8021007600f40c4810d0f5a1fec6d8818501d6068c619849d147a32640f08cb4807703740c280eb08fe031c22e8021189a13dc086803b1816068c615834d00921eb462487fb03c228f462b40d381ae02040008007019611fc0698107022631345f980390219044e3b780430ee60b6c39b82ad08ba1cd401e81890f521ed40868bfb055e47c40c28dd1057e3c0c60a410d8e6a04b443941078002001c021873518fa311413b803d025a309206bc0810002001c065847f08ba010c25984db01a6035c63e8c4504ee1ada06bc0d304f2035c6268bf3007216da06bc03d03121e9c3d488570f6a138c30b8bfa8103032c22e80010086020425984c909b63144640817f17fd02060008007019611fc03180c708ba008433e80430e6e020407593251b9601340c28caf18a23204218803d03120fac3d387ad10c21fec1628cc30a12150c06785fb03ea06e48068c3681031cdc1568001000e032c23f8063018e117402187730e6a1dbc16d80d71ba20afc0838c4517f23044688806901023c0a083c001057e1dbc021877305b61cd40838db717e5041e003827900020afc39a8ae081df19f438a87350e6e096c1578f03165e28c460740d781a6010c0c280d118a232045ff82750872453c8f840d18ee21dcc39b83f906262f046958d93036d031e33e87170e2a0c0c06340cb86d2001a063c7350cea362203ad2ed000d018e003867d0e2e1c5439a8118800f1c5438c80070a0a041a003c0d100021cd40038ccd18aa120c13186a6800f034422e80070002010c086811300ea12140da80cb01de035c06387a700c6311478e8c4080c71174021818918ba09b403140c780862184861814b018e06fa0a5c043188a3104621826f1a8d03be22e80ef0f4e2184861814d08ba010c0a581bf98fa317463d83ed04da095a0a5c45d018f09cc9e880c71fb63182065c00101a2001c086811300ea12140da845d0196088486680d701de1e9c4308c8d1fb6322a077c04321ee30bc0c48c2a81af03bc47c40cb8602121422e80430ee61dbc169814b0f4e035c22e90f700861dc439a876f031230bc0e98d4b019636da0c4c27313e5052e242845d10c205340a58c711fb631ca0a6c45d189a3f6c625414b90c21174021814b18fa3f6c63d414b88ba09cc06e824480c3383c030407588ba010c6438c5904e6037401e807482270434068845d000e0004021848308fe321c62c81b504e6037403ac0610f4e1ea486890c30f6a4f4463581f9060231640218c870ee61dbc110807501de03ac61f82db180a37f48f88189185101d603a84dd1016307c90d8c28821b034422e8001021a11fc0da848318b2010c643827301ba01843d7882b0c8e001c3b887730ece1dbc22281130d7205340a5419f98b2010c64387730e6a1dbc16d8c051b6e0c7425984e2829b010c64380dd04e6053463582e1061e10641508e0118090536180826716360d249c9410d81a2) (ReplayFast.packedGroup 6 0x35e15f822d0fb21cb475b88ef076e22f2069c7d9170e2a548c580468073009c06b80130072034c39d913900be154c402905681af009c01b80130072034c2ec87d915de2e1c3508a1881a71f640698aef0d421012069c3a10e761c4c02f8e4320ad0346389805e807341bc009803908521d4c013853d0d5a2eb201cc001004e004c0c282a10ea61b6c2ee809503fe2a5c69183a114961ab45af803907b20f240a484092742058a01ccd671d9200e439c84d68027000498f801280f7000498f401380021e2c1ce87d9004e1b646f08d7f0c96175402f873b00262a347678a88802700043c5839d1afe004c1168de1006e1f643a9802700f62dfc52581ee80f7166c738403780021f640138abb0d42449401b8b550b3601ec0c280cb023614ac38984c310ea017c5a78b010ba20d6a065c001073e1e2c2eb8d7f1eb20c7201bc7d915761d4c35680270d42032c08d88eb0bbe244c85786dd16c60ba401b884081971f6455d80270d4244944d5859d0e2601ec02f81850152130c5a7407b804e1f6459c873f00f604440658b55124e046c3898fa300bd032e0008abb0d424494477888f11e21cb43cd8b01073a032c08d878b0db235fc4ca85d500be1ecc5a740cb8e26415c02f85df0ab23c541d38b4e80f71f6455d80270d42449447b88bb11de223c03d8b551bda017c2b68569080e10342a48363169e308c08d407b80021f6455d87530d5a009c3508de900f6046c3c5895f0ba6146443a8101160101ee01385fb0a561c4c7f6805f0a7a04f41df40658d36009a02fc99300f61f6402f8ba100ca3b345c18b2315d601ec39d8eaf11de20bc94d8b5880cb017c5d08ecd17062d6403d873b15d63abc477882f00ca49741a3405f96b22bac03d805f164608c434e932c80bf2bac03d869d00f601948929071265a23bc088822d1086017c12c927e80eb449447788431a6a01d470240c787360c7c1dc838d139e0a6c0b680ce81571b7436f8366813b1a4409840858a4e009a040c557005e00742aa8da705220bdc64881e302f901960328ecd010a264c040806502b223bc12f837915fe1b3c5d08b2301e20c6c19d408593260204032815911de2bfc5ac408197c62d6c0428ba301022a4c032831b0d96309c0788bd2810b3b34032408195da2c94367885311c241845ad806526923b345d1406580ca264c03dcbe302062d6a03ac6dd01b101963ec8b83129e2d6418c833b03de2b54031c22d0222398c15f406188262bc42b540538f1606ea024c6550ca61df43e940438c6a00bc14e832507e604cc92b403fa18e18b431b403d9226177c74183a30e761d5c47a88b511de20bc2d28a410236011c01e8b87248e264454a809515b500f64178753028200f404e8a6f1daa16343c6843508a6091c32a8be4807b011c08d8a95080a045c0138223247e114c3ed40378c5a06a47e24007845e2dfa000c0070002010c39a803f0c8e00dc01e804918de317429f8d4721861e9c032845d1f0e1ab464340498e6a00f401b803f0c8e001c00080430ee61dbc024823d12b6084429f805318ce331486187a700ca11747c386ad198d014e021853f00c2009c37e876f00861dcc11e895b0422007416b8ab5209a191c03287a72186331402940618e6a117435686aa807b00dc01f80070002018c01e876f00861dcc11e895b003a0b5c55a904d0e6a14fc13c826f18ce31ac356805388ba31ac323805318c24f0c3d3886108be114c63140538e6e27646e5843b18c6319404a9193025621ac0298c0c807b00dc3b780430ee6001c031823d12b6007416b8ab5209a00fc32380010e6a1cdc6418c5d0a7e09c464386ad08ba00f463d8a3b1b9610ec6408095232604ac4358c1100a71ec49a5403d8c8e010c2298c7d09e21f8201bc001008600f411e821b22c20a841208053006e320c5fc806118f500de01b803d04360904029823d05424584003800104de319c5fa8c6100c312f4238888c806f00f48b08001043609040298037047a0a8401f8007008601d4647876f0ee213ac39b807b18ce3294170858908ba018203dc6470dfa1be403d8cab18c232b42d4865f194101ee323815d0f4e1ea443087b508be14746028c070cbe2fea03ac04319062fe463d80ab02b900f601f80070086012401e8205190d00f60218049188a001c62e8213007a000429f8c830e6a018c01f86470d5a117421c87a72186094c9e9865f182e31f2024c03f0e6a001c03180750c8e000402187730ede14fc03d8c670dfa1be46358c6d0d5a012432f845d05b6318c21c87a710c2464c22f8c651b96318203dc03f0e6a001c0318075007a191c00093d11006430c3da87a71e3a11747c380850d5a331c0cf815d1a3632aa03ac647000e00046208c530b521bf437c8c4d18b2197c62d406380c609cc1378c4080c7010c622826d18b9012601f86470e6a1ab422e80490cfa001c00080431d16018c6228c5d0a7e095421c8db70e7e1e9c3e390c31409018e33e86470df2018c6208c5b0b52197c62640638e6a36dc741891305c613cc0e6803d0701012600380010086319c6418c530a7e09bc0d593d0807f001c00080430e6a1cdc3538d89190e331c635853f05c209bc37c86fb19a610cc22e803f0d7633040248c5902d210e419987af10560c3c1508447063a2e4c1ae4049847a45841508c051162453c555403f8e6a))) (q (ReplayFast.packedGroup 6 0x29bc44a8111029d023e5f3808f0282029422989531cca156476180b11539029657c808f06d605045f3806517522d940d380a519fe02c454e81ff1d8a04444f8911c8163017c5b280651752294c0f48bdd0aa2396c3ef833d125502960a0836b034e1d440328ba916ca0c6c529808906aa03bc54e83210f1e2f749c98c2704121b2419a824b06c1023e0328ba916ca2e3c3a183a501462a741a0805f011e2be457b824d035207ea047c06517522e3c1d28b650636023a051c06517522e3c1d2874317ce2d9418d8733011241bc02f832b17ba05ec9bd86c90a96189c48888431142313c49e8494811f1564936879f12a501965b28ecd171e0314052839700ca023c3c585d7027a078a047c05f00ca41bc5ee854b03fe3b345c78743072e2f9c67f808f02e203b414a86d9068e02ac51b877f0556244424891f6811f01942ee808e80cb3b345c7805f153a02c40328cff17ba152c5f38b65063249243a180ed052a1b64055877f1222228447184950c4e028a076c0c516c902c65b28ecd171e0e5c3c580b102d203160df8b2c81632d947668b8f0ba617545ee811709824b2a053c37b052a1b64361808d0945029628d8089153a2d940628bdd022e02c405280a716d503160448a9d179e02945f38fa312fa101c9248a53186214a424987970922050c59640b1a5963b345c740a5872e294c0fa80b116ca02944f4836b25962e3a058ca5303ea1e2c0448a9d041a09440588b2d01ba031441d83b106223422062cbdd12ea03ec5b240b1971e45bc0dd879a814b06ac044c08901622e3c0528df114a62f0c5e380ec81630314052898d01622ea2062c39f0f1604b4052c089073e174452981bd175205d471f83f303fe047c1f180348113022403d85d102e607fc6918111033a05bc6f88b6517521b6c0818095073e294c06283a3014a2f0c21587c102fe14dc5b9912682e705d40ff819c81132d945298bcf098202240408ba881132bdc0ff807b17ce0e7c2e88a53030648ac36e86df02222be418a857b03e2336c0b9808883eb0dbc28d84c0818b02547b98efb02b609f45d78408814f2d94924808f153a3b3436c8295171e1d0c18c84c101564b2c613908d02222f747d18cfe811f2bdc5b2839714a63b345c781f5068e1b6404082950652093c98e808f009e40540628adb078a029a0facb2d16d601020f1cb65249201ec0f084c1165a2e3c0b58af683c301ec5968b651d9a2ea40f38af683a73dcc88e815b105a1e942e141bf83ba2bda0decb6b16ca3c040b241bba0c22bdc94d8b648373178c94888ff0e124b520dac73311fd042e9158ba8810305d42e882951572042c1668d7680cb0194013924916ca41bc54e81c5165a375c5b588e706722f3c1198af680cb41bc040906f14a601942ab83970085019622e8065171e1d0c67f81bb15f21d348378a9d0aa22f9c52981b50c5a3844192855724922f3c29281b908ae0bbc91b813f209e17e406184ab165a1e5499741b5a0de33fc5f38a5315f206d41928557010206ee5f38bcf0a4a2dac59041b994a6155c5e7906f153a29e46768795165906d622e906f153a15445298037186218cc5138e2f1eee48745e784071ece149459692490f2d01962a8831f1c3e39240a0928900ca18b4513408199fe017c0788081171e24441a0874320ea1dfc1d186dd06f5020602f8a5320de03c45c78341036a02041928556836b492426088bc83572a740d4c111022e3e8c5ee41a3822e3dca06ec6db0baa03720cfc8070912009a037c6f923f1000e805911d045a01ba000c0010005065600092fe831300041424101800204020bfc00106b505f600084a682db00044224169800235fa0b3c0010379058e000864a82bb00044b1414d8002335a0a5c00104fd04f60008f58826f000453a4133800227fa096c00112a904ae0008cf0823300044cf411380020f02087c0010a9d04360008dbe820f00046f9410380022d7a07fc001267903de0008f2681df000449440ed8002360a06fc0011ae10376000892481b7000484240d98002269206bc0012335019600090ca80b7000481c403980021dea01bc0010e51005e2e7805e8027004c01b85531b4600e42e780171eea3acc20f8136806f004c013803706c60e8201bc013002e00e401b802700b6019439f87d91bba1d644778d0b105e0fec06b905701a5035e000878b1259019601c8e430025016e3ec8017006e2dfc0039212802b2dfc00392628027009c01b8015002e004c39d83a101a644dc02f4013802e1f6400a8013007200dc01385d510fe177c02d859b16fe2c7439f869b1bcd016e00087d900ca001c4db86c91a16153c728401580021f6401c805b041a1e2c9d785d90026005c01b87531de21e647ba84d9204204442a780150a72035c56a8a0306bd035e02f8b0714f62db4033c10f02be059a032c7d91bba0654583405b807217643ec805f002600dc013855122722e1c5939282802f41bc0098039006e1d4c0138a4b0d5a1f6489288ef10361cec11e81ff030a005c58380f716fe2b0c15a87491d62166c367805b05d61b9439c8e0300cd005e00087d9224a23bc42185dd03fe0e7c0f78ad5166604442cd81b102b6444c00b878b1eb1005e599912511de228444785dd06ba1cac72885ad002e017a01cc31d002700dc3ec8027002600e415f822d01ae16745c3806503dd) (q (ReplayFast.packedGroup 6 0x2b6046832306420c7c0ac88ed1ffe23bc450882f11e218b439680b107ea1b5c07283cf1bf60d64254805f11c2265c056832f07e21764213857881cb02c4007808d01ca03c40138323063e1c9c12f87d90ea629bc0768e7d080a14ac725805e81db0c8c1908df1048228bc5b983d281cb1c9c4d340b1811a029e18f815907a223ba052c03719be050c201839902860a54083408d814a029c1ce800f0dae18b41fa80ef00be250c07f874f006e15240ac88ef105e02c404680b7024a03942ee8095267604447558222811b029405380c701620e7400786d70c5a0fd4077805f128603fc3a780370a920564067808d052a0a4c845812b01ca17740e18d2b210103964768fff11de228441787d9132e011c08d8a95022e088a046c0c70c5a0fd4007808d019d031e31683f501720324147885a8163029406e80a7814a003c31683f5128603bc3a780370a92029c768815911de20bc3ec8753079e046c39580ed0736031c19885dd0172022c08885ec814f1b5c316805f1d560562052c31d1da218b4077805f01ee1d3c01b854902b223b47ff88ef114220bc36c8a79057e265c0d640a38a3e009a041cdd70025000e89288ef108620bc99680031df1018e2cc8eb711ee22ec47788a1111e26ba024c7d900922b0c03182bf045a1cb455d926b0fde20c2024cecd0091018e0418eb711e225cc04180631d6d020e05887d90b3a1664051802680c723b47ff87d912b201240588e8b0a36029c543805e809302c43ec80a515960124572859924ce484c6658a610222018c0418e8a80c71f6402482fd0161012603181590091018e3ec80a5159623bc417900b00c6447206ac5df01970a2402f40b1819602c43ec8abb15de298406a8ecd159503560ac88ef105e1f649bf911d1a322b92065c0cb01a902c605887d915de037405282bf045a1f643968ac315be4cac93540d58fb22bba058c7d915de004c5c9831c814b1f6455d40a39bae2b9204bc6db09ce10bc272408f9762017a03ac29306ad01161cf85dd0279008e2e0805e8003083400a8ecd012e011403a801502821d440ff81e5041207dc058802307960f0c000926f02721c7c4d0875f26d2254c97385df04d236640138d150c9223e40518775133900061e581f7008a01d400a814104be0d4c04781991c4a3dec32c86670cc203bc2c68fa700023eec8118e8905ca13fc7da80e52705023e12e835302821d441d0808f004e030491e84590a0e0b0c244815508460532011c0b10282097c9649089266e4dc401180a50a22023a058c3b513e9029601182d11f71025e1b58014808b011400a814103fe0dac10480a5003a0c8484180d523be479404b8aa8814b00541b5804502820294160836b073a0afc36d809305ea3b2c16d40a5802a0dac052832326a902960fb80151d9a02940a0875103fe00d42ad8241057e38c497340a5808a0e74164404580ea00540ac88ef0fda07fc0f28753014a177c82d805f016203142f1811b008a2a5408b81968163178c19b815911de223c417825f0ea6046c022810b14d1029603a801502b223dc45d88ef111e20bc460825f03fe07943a980fb066e02c4052811b008a042e31d90da814b0cdc30380a507122bf49388a1c81f7056447b88bb11de20bc3a980c501da02945aa8ae526923b345ce40ed8236011454a872b241103164b28a6a8163299c53480a58b32181a051c25f07420f5408d8157080a0cdc5344075802a05043a880f11c3e15440ea92e71b4602c43858ac7057d005610680150093004c0e28dd70639005600981ff0fb2079410481f7014600545aa8b390b321cfc3ac893511ea23b42ef85e3116a20e402f855924da2d8c2ac85df0e7e2aec346824d1d2601245a18435072e3c5491382bf24be0c740a182b31c6d00560ff820903ee028c3ec801503fe1f6410481f70146029400981e5018a034c03a867d19a901d63ec85bb03de1b24599807501862e72069cae50e762f6c552868d1d2623b40f78b9d10722ccc0a988e4818b1cec2cc893524ce1d642ef85e314c223bc476805f105e20e42ac83bb24da2a6c4728e930746051c53f40a59262499c51140a38fb2004c5c3811b008e2a540698a41022e2b5433e8cd50d0d023e1d0802712a6114c671408994be29ca033c40d004d019604480670bae081c0328ba903c22e3c1d28b65073e1efc488895d0112019c2eb85df10fd019e54e8b6500ce2f7408b808f00ca042a033ca9d011201945d48b6501462cb4052806700bd029654e80a3165a02244af851916ca1ccc032897d150a101c2648797179d028e044806517522d9418d8a53073a27a41b58b8f124e0e940888f73065a057c416865b00bd023e04486c9011e07041b7408f81122d9454e806517522f74047805f02be068c1d28ed1171d023e04486c902c60e741b7408981122e3c03280a30682017c2ac8a9d17520e943a1808f16ca02942e68fa30222074a052c02716ca01945d48bdd14de045c11d81d30b9e1042044c08f02820dac06280a5034e02242268370811302243a8806514a6072c7d140c5814a023c0138be700ca2ea45b28a530112156454e80b117ba29bc9bf823b106a101c20888bb184502c62e6817c814b0dac3a88be716ca01945d4805f014a2a744b881e902be2f742a880f1070e3c0472c40a586d605040478b6500ca2ea483781ff17ba) (ReplayFast.packedGroup 6 0x3ffc085806d00be178c4d888931a52014c06881571be20dac674406d854201b40ab8e431a5101b625485cf0c5a01b46fd801d005e089c09b41998616013a0cbc52901dd064e1cc86d9052a02ac57f87f5122241940a184910b62056c7b38391063e0e8c96180d08287050c3f4862d0746459c0ab419180a6178c0c887cd01a506462f182950db23b3405580d10e861dfc4888aff00c9051e0ab8287028d028634886cd0326235c43c840f014208b4397845d0d9a009c2938191060e4c9a0c8c39d17721e220c4c691004d061620780268307183401340f781de08dc079408981ca03dc0c880ac80030004044417f80023aa2032c00100c902ae00080aa82fb00041d7417b80022fc2034c00100d103e600080f882e7000410040e78002039a008c001002105be0008f0282d3000453e4159800206ba0abc00115f105560008db682a7000434c414f800218c20a6c001251905060008640827f000474b413d800239ea09cc00107d104b6000897482570004260412580020dba08fc00116d504760008282823300046a2410f8002285a085c0011369041e0008938820700042d140fb80022f1207bc00116f503ce0008b1881df00045a840ed8002298a072c0011515038e0008a9881ab000453640d380022d12068c0011675032e0008b56819300045c040c780022bca062c001165102e60008982816300045c540ad80022e6a054c001161902960008b9e811b0004584408380022a02031c001159901660008b0280ab00045584053800229ca027c001157901260008ac480870004574403780022a3a00ad0651ffe4a9c83a400788aa127c99740038baa04f2000c01500921a7489288ed1ffe23d43d08043000e00043ec807b006e014c0018ba7009e0422029c0150fb2046c5b1804f8dbe42bc72280d4806f0004021807b00921a7400380150fb2013c0298003006d014e08d899b16c5013e021800700021f645cc8003169d010e00080490086013c34e86cf063a1b5c041813306b9013e0218007002a01243ec8ee91655010e18e86d7000e1f64021815911ee22ec47788a1111e20bc12f8001002a01243a9872d02660f3c45e832f1ca218fc1f8934916561b7c489841b0bbe416c02f404382b223bc417825f000e000418e86d71bae3cd4099802701520f3c2ce80d0800f005400380432402469430c823d00020e6c15f811914ba0f341ee86bd06ed010e00a80011d9a004c3a986a7000e012411e85b480274e8413288011cd9001e14a86d90002061400a80490ea636243538f350102449447a880d068e001c204804f0651001e116829505420c1c18882c704f6231c1e2854d1ee1000602987d90002004c0e28007008600543a98d8915aa2b3c53d8b7f0d9a105c06e8b78800f1f6402980010026071400380430092015406e82bf045a207202ac7d900a6000400981c5000e1d4c00a86d9073a0a7c021804901a6105c54d8a950d1a09342cc86a71ec100060008df680871f6400a8b63008605644768fff11e2014c3968d290bbe3e4c5a780dd0236012e2f180ca8087015415f822d00a61b6400a80490fb22d8c59c904d00863a4c1838b4319b20a5492f804b1c4237e202ac053002a01243ec805516c62ce428d8e9316850156029805f0fb229c40098dd716aa0374031811a80a7005402487d900a62c049608b6280a70c74024869d224a23bc41787d900a608c452d805500262c1c6eb8991166501563ec8015009208c459590af0bbe1b7c7668b0b26fe387c02a405380921a7400a87d9265a07bc02992c1160e3b345854053971a3b345d34037821200dc5d340438d1a09348a58aa4806f266c5cc4015802a00dc18e4015802a0234009800f0dae18b41fa80370e9a114c50d86ed008614d42ea80528087005436b80370e9a1f64046801308a6286c36e8dd70092010c02a85990de2491c74140558fb24a8c58e4043802a1b5c01b874d011a004c2298a1b0dba3adc4768fff0fb2349c80185df248e0a24722805e807b1b5c5f68d6106ed005600a862d07ea02e4064829b10b5005601e8119011a004c1cb862d07ea128400a8df115ea0ddc3b68537079a022c079403d8fb202340098dd70dae00f41cb80370c5a01243a9872d00860984062807d247219f408e403d8baa043a01bc03713ce1bb414a862d0286337c1cc8b6f0db20234009874d08a600f40528e85064a062402a9171057e0b54120405588a62ec44a98b31027e39ca01ec0dd006e0a545b7803d0206025420483cd15b500f601b851b00be18b43ec808d002607144f386dd0732010c02a807d0cfa244c2f1803c806f1d4c04687d90026029c36e80490d3a00dc06e912511da3ffc02c9247122639142ef8b7700bd029e31686f280b3012434e912511da3ffc39d808d0026114c3a68037018e18b43c090070dba336c130403780b20afc04680130c5a1d4c3a6855908a6016c01b8055162648e433e86dd264618b43a68559006e114c354859480b30afc3ec808d00260e745b786d90c5a1d4c02f824f00aa1d34229807d247219f436e86eb0dda401c48983a30bbe178c923878b033601642c686c51e5e4de202ac62d274209843768054811b023405380ad01ba1f64046831f015a02c436b831702b223bc417813306f20cbc200832d1666045c52d40b1815a175431683f5011a0c8c190872701c5)))) (q (q (ReplayFast.packedGroup 6 0x2c8464037815201fc05640019326346400080cb0086001654f80648003346404e80371326036c3c5820d000a094407c800102de019c029929b20c221c407286d50071019e04e8731022e03ac0338111129103ae4c981bc80cf00dc4c981170216000404e800500ce08340758bb303be04442fd8585027638a45f78d0d1a260bfc08140eb83be0e5c3c585330a7635046bb83e505e603d41c883271dbd019e3c5820d10e202740888066800b027401b878b041a21c40008111000a019e7e98281129218742c2819e800b04444a4809d1a3200dc4c980010f16083443880db00ce03ac08889931a32027410687bb17de1594002836b01f2045c06987310f160e940de89870bbe0f144e089ed07fa04a431240eb841a027408889210b021eec48e40679a32027401b899301b61e2c1068871000205bc02980e5010608c41a14001932600ec0008993013a037408b80e50d9a00e639888e08003045c83089931a320274106878b007200040324039a01649ac041825101f100de68c809d1326036c0d4916f022203ac0298b7106d603e418c80390baa0394042803701061b343a183a511c248bc711920f107a0b94372830d27060cfa01bc09d132634640758037007217540728067010a1b343ba811101b606a45b8836b01f203b40a389e7052a18b43768cdf0dba371c37f849111ae21e425f40ed813a34644c9811101b603ac5b8836b01f20414029403981da027468c89930222036c0758b7106d603e4029916f0f1600e4364810102d605ba080c78b020104160ee816e81db346404e899301b603ac0298397073a020c0f3816e81d7346404e899301b604440328b7106d6070c68c809d1326019436586ad01b606a407c80eb047a037401d812d06323bba075cd19013a264c06d81a9041a044475881871cc225240eb81051c52102c06fc17510fd036e0b980ec813b23a4088805d840e175c1cf81b103b64d9c3c585f10f8603ac04e82f901b60f9402e813302c2137c00d801f1a7205d40d280f50e4a1b1a06dd3670f8603ac3c585d7040e17c41cf81b103b601ec4eb8d7701b614d470a801b1f41036e9b387c301d61e2c2eb82070be2150426f813280a301440e080db08fe1ef47fe876b0cfa1d843a390671bae188475e8507186a063c0a48bba80a305b428380510cfa036c0e0874720ce00843ae8c750a7a25ec3b581a7083e48142a8818f01be24ca0b6c67d01b61d8c2a8818f0292409a06fc16d01bd014633e80db00a2063a07ec94b00d1036e032872f01b6146420381890d26375c07e817f00aa1e5c5db80ec81fb01940e2818881b7292c0e681c11bae109420e847f1d7a008433e85510f7a1d343ad81a7025e3dd407e8dc3006a036c03e41cd8382141c3de8a4a83971cbc10541c780ca070e11a803b02a907064c98d88837f140c6ad402381de02d407940178326005c6fd819d004600bc9d441bd837a175443f41bd80763b0403480ef0a32066c34188eb03770504032400b8dba1b7c0ab81930015040e22e8102804f11ac01341af8a56009a0d5c597004d06a634f8026834f16942fc41a58b4a422a0c0c5a50301017e2e1805e8347171402f419d8b8e017a0c9c4a900bd0646256805e82ef05dc02f4179895e017a0bac5eb00bd05b60bc805e82cf05d402f41638abe017a098c5d100bd04be2e6805e8253172c02f40ff8ab2017a030c6d100c1030e1cb82a4814f2dbc06140a18e9a0bba04ec07303d5025e6e1816681031b2c74c40758c6609aa037cae315b500ee0cd924911ce029c03286d9007601bc3168075004e1a4409880ef0b9e06a428d84a9094a48bc0698519243241647d5809701a201340d2407580de1b6492480a700ca01d407780810dba2144248839d02c6046c0d38492810301d405380ef0db2066c92488bd11ae0e740b181af023501be0cd9249117a244446b88cb00de019203ac03b0336492445e8911014e042c0d4851b00ea12944dc80d319ca486478a80d10bbe05b469481568077066c92480a7007606a4254812f0a32295c917403b8db2066c92488e700ca03bc01d809d004d00ee07780a70216020406986d92492066c47f910100ca00ec36e86df0156055c13e862d10a2381424884af01a202840a084930321028609481a48077029c0cd9249117a235c032807b0142046c01d87d4814f064c07f811b01ba03bc0d18ed1014d064e36e80ff0236378407f811b00be4924032819b0196152c45e81931222034c0ec8ed101a1064603d811a81ff017c92480650336042c2f188e1117a23fc461891120ca34a40ab862d03761b748468d9b0e0e1c243a1815b0326064406880f101fe06ac0f9819d01de050452b8d8a83771b64924819b10a2279c24880d323ea224c06580f101a106be52b87d4835737643758d952116080c3b587d7035506b629487d511aa284446b41ab8dda37641de82030ed625020d4c6dd0dbe2c140ab40a180f6046c29480650142009c2ac8453033649b472485df01a21d0c52b88d4834f07140a041a38336492445e891111ae019416788c500df0a840ab803b0e8218a436f87ff15ba19448b38d290e0201bc17681cd06f904de08d804b026e066e36580648097177c02541378236375c013852b00ca24fc0ab86912492176436b922f0156071c3a6855101ae042c53b406d81a60eb401388ff20ca) (q (ReplayFast.packedGroup 6 0x444208f251326019400c87750ef200347bb8fd9024e061407b810f068a27744a88291011100368378fed002221044c980650ae24e9c2168de5009a36040138fe300420394071800d0da2079400e400d82a21614006401d80ca1cbc76c801d1d4e169c3044021831a062c76c8ea7003b073c2054011803a174c7788011022207146eb89930aa241bc77f8155047a2ecc04e857300a234ea00ec011003215440158121024e114c00e867d00422c4c086401d8aa20064015874d0022049c09087bd038a264c0aa801d00ca00ac4c981c50aa217bc3de8dd7023e069c09782cb080e40fa015c993038a375c08f815700ca3624314899300ca1cbc0aa903c80233ddc0e28dd71326101c08f802b047a004401780650392055a017cf77084a00642a8845312a62c4c09d810c8057264c7bb840700ca07146eb811f0cfa055481f401d819a03641074019807a1dac02b8019005e00742a8803d01e217642ed809f0ea2016c06b811f00ca04bc4b38181005600d200cc0f100321d442a88037212206546764037807a176c0978779006e010c18f8e1f00ba3534205405d803200c467681450051010e2ed8c391c3d00de01e85d901e2176c01b82811dfe3dda01ac5db01e200d201bc03d0bb203c408f85db00ca00dc01ac053006a035201bc0f1005705540154035846e00d2015c03d0bb203c42ed802b025d00d64a581cb022200d2015c02b24d200dc1b58d328057047c0af8d0502ca01a200cc03d0bb204bc2ed877901e201cc015801900e22cdc12180430172279408781191392041a021c2df007b264c01e403f8d5a3c9201ececd1eea04841658e5b07ee049c0788125080e2adc032802113ca0464326810a806b101c7bb403380b20dcc397819b0066046c09b806d019500ce03f862d0e5e01640cd8155009e295c03540258106045c0524023838e0592009c1970235003e54f8062801306a40428704800f0e6c0ff800702ce04c404a83f31c260f8c6e7400780de009476680130c5a07fc837839b00464e84003803500121da46f7801d006610c43f392c70d8e356c0df845080134e843a6862d007e1b1437686eb1d0a0362003c0251d9a4e84316800900ca1b4c39785dd0dae1784003800f0922056c80c402380de0094009862d047a002411580230bba1b5c6f883f5000e36140a5838b0cd1008e31692390dba0554032803500fa19f436980b50046046c2f181ac806b04e45258042802701bc766801302ae055411e8065001236243538eed03da05f2016c5511c2e263a012c06f02661da436b807f0c5a275c10385d7073621fc124805d0246052407080a10366361469c8377053a0092004c06f0012000409986d700ca03cc02a8bb7054e0a2c02c4009805a14640378035001241bc1538ecd011a031405c811d035e177401e8421000d00b603780c5001200d42f18ecd011a1d0c83782a7005a03cc2ee800702b6433c45388a1122e22dc3bf8d290c0a1b740ab8b0f026a3932016c065096601bc06280090bc641bc153841320e641bc0378b0f005a031400485e31d9a02343a1893f026a055c31692c70dba23543498054806b002403780c50bc601bc83780090dae03cc08e8065054e104c3ba86c90a96031405c839b20e604d458781ff006a056c86788a3114a224443e856b260e131a01ac17107360fcc0d983e31c2a4c6401a400980de0024032906f054e1b5c07984130262047436481671d9a02341cd80ff00be06742ef84910d6a12fc1c8870d10ed010e356853d02aa08f4792402d80de047a007c02d02ae04cc007402d826618b40658009008e178c03782a70d9e0e6c39988ff1ffe00b424886bf0dba1dfc3c28d9b0e860e8c0ad89c5019100b603782a70d9e1ccc0048765106e011c2f1901b0e224a94021400f808e00242f1806f054e1b7c69489150f420ae4021400982ce01da003c06f07360fcc79a8009017607fc0d883e311b2003c0ab83c702e2361421b8075000e0d7c2038065024a3902004c06f01d60e6c03b8f3503fa06cc1f1802d10f600240458d5b07fe0fe40cf400987360fcc004809b01860c9c048402d873601bc79a80eb03fa0f8c0d98077012e069c05b83b303be026c016837701421a8a04bc0eb07363cd40fe81b107c60fcc04b83c701d6371c1c2839b07c63cd40b8815d086e1d34351409787363cd407581fd036606c41f180a901d20fcc1c783df0e4a0c9c0a480970d4502a679a80eb019e35dc77540778262037403b80b3017a02fc06080a9026630d206ec13101d603740c880a9033a145474340eb87360a6c1c983910e4a25aa06ec131012a0e6c1f981fd07c605c401a409582c605e40ce406f80f601bc0b3839b052a25b41c8807703220ada037c06f07361b6414a8f671e6a0e44392835080df0254063806f02b602540e3803b00ca41bc34986cb027a011c0e88645122222fc83292d90285025601d815b00de04ac06e837b0dba025206ec06f0256056c032872f074606e204acd9b036901be14a86d9012a1774204811300dd02a60b381310345027608f80fc80ff01fc06e815700ca000404e814d0cc902760328157013a013a03fc0650256362403f80a902ae0004146803a81530a84397811502ad01fe000806502ae18a40958d8902aa01fc332809d8696016203fc06500aa25340274067823e014c0348f128073) (ReplayFast.packedGroup 5 0x44040ff839f0362056c8898021967e012200fc00500de066c00e922b00c500760cd81c71295001600180050336018c0aa81648033042429480ac802f036c915400f801e0192008d00b004a0cc2003c29519f60c94193837b0fd2143c1cc83910db23cd4003801102ee005c04982dc802f026400f8d5a80230a5467d832706f61fa4287839907221b64053840b0c32064c4ce4007852a33ec193839907221fa405b8087081605e46b94003800e3b3400b801100061b3c4a5823700c9005e02a800500050046001800d029e03e4367804101b5002e07d811701c9000e008800d0196014c0cd805922de238448088ff118622ec7ff800302363b340688743001634a484681570dba00540d580190c090056316819b00b200348b78e4d0cfa01940aa804f0c8a01ac0a0400b833645bc47387a10c02178c00b800b002a1e5c0774017833606643814015801606ea001c00d000604a406f400380021e2c0cd916f11c222441cb80cb26ca000c0dd4011872e00348b780110f160004001806680230164008811b002a066c006916f120222ec00b860b0096004a00bc5df01fe00348b780cb035649b40ab8e2b009d0056006819b22de0f9c07780391d9a1d0c06840118236066c006916f11fe240445d8397019601642a585e3205e004c76680d1002a05540278a570e4a01aa006c9930022292c008800d0aa22ad400b82991eed005e0068011156a391c4c980170d5a254410f821d0436250c05192870db61b041b68182802f08f4006c00d0a32257c4c98011001a04e428c85d9003a1b6c34a839d1d66005c7ba401d93260044006851912be00740d780c4803b264c008800d0a32257c00c80b500c900660d7811a802f00842ab400d801a00442a8801d0bb241bc7598e170052132426c80170a623cd40d085570d8a1a8c3a680d6802f3acc2ec8f7500223a342ab8017073a008200bc0110bb23a342ab899302a63acc2038f75003215440928c310d8a0a7400b401d801a004429e8993003a009c077401d9de2101c837801d132601943978027007601a434140279de2101c4938111003a264c032872f0b91008636d8ddb052630c416c84d30d89005e032872f002e22f481f891101ce00849bd400d801a17647ba81111326019400c802702aa071c01d823f0091009e0088993007d00860738159074a05ea00ec99302550036006899300221ab2006c011001a04bc7ba82cb1fda0a5c00e400d802200343aa8fe3004e3fb2006cfeb20de003400f80311e4a264c0328019004203dc4af834501121b6415540219fda00344c98065002206147ec83f7003b009c7f1400d801a0044016400da0de))) (q (ReplayFast.packedGroup 3 0x23a001c003000f00ec002c011000e0014012801d00c5001e766800f000a1ccc0cd8765106e001c02380e3132202c2003c0050e66066c45e88d700063b3414a86d9002e05a40558743211a423c02583a30016001c294921519b1005e399819b0eca20dc76680170661003e00780010336252c00bd2cb038e0122007c0111d9a003a008c0050e66066c3b2883706e600440e38016800b008400f8111000a01ec037839f004602940ff8d23015a006403281c7027e104c040883f060e01e40578789036e006c43440238042066c0114021803e0444002806f00f61ccc0cd80c700c607fc013813111260082013c19b11fe) (q (ReplayFast.packedGroup 2 0x192004c001000e00148b7819b117a235c02c804f1c56055c47088c3061603bc00980090e061b7400a4001a2de001c002819b11c2224446180cb00021e2c005804500ca055403080ee80170004002800700b2000c8b7804f1c56055c0cd87650fe622f446b80d300a6002c077803300c9002e1858009137a) (ReplayFast.packedGroup 0 0x132600340038003000a0164065916f0336000408d800900da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40453 : (runProg 6 (evenMask 217) (s40453,get4 s40453 0) p40453).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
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
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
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
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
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
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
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
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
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
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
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
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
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
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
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
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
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
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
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
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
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
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h4 h28 h30 h46 h56 h63 h64 h76 h84 h90 h96 h107 h108 h114 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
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
  have u68 := (R u4 Z141 4)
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
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s40453 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z797 76),Z4508,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1701 65),Z6082,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2463,Z7208,Z2463,Z2463⟩⟩,⟨⟨Z268,Z3679,Z268,Z268⟩,⟨Z1028,Z4977,Z1028,Z1028⟩,⟨Z1847,Z6510,Z1847,Z1847⟩,⟨Z2668,Z7351,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z421 65),Z3874,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),(R (R Z5202 u90 90) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1997 7),Z6910,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u56 Z2900 56) u64 64),Z7513,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z650,Z4247,Z650,Z650⟩,⟨Z1476,Z5471,Z1476,Z1476⟩,⟨(R u107 Z2230 107),Z7029,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7699,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3533,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z849 65),(R Z4567 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1749,Z6234,Z1749,Z1749⟩,⟨Z2504,Z7246,Z2504,Z2504⟩⟩,⟨⟨(R u7 Z302 7),Z3735,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1076,(R Z5058 u84 84),Z1076,Z1076⟩,⟨Z1899,Z6602,Z1899,Z1899⟩,⟨Z2686,Z7385,Z2686,Z2686⟩⟩,⟨⟨(R u76 Z470 76),(R Z4060 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1276 121),Z5275,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u56 Z2036 56),(R Z6936 u28 28),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z2957 121),(R Z7553 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z686,(R Z4286 u90 90),Z686,Z686⟩,⟨(R u126 Z1546 126),(R Z5560 u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2266 u12 12) u43 43),(R Z7072 u28 28),(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3335,(R (R Z7744 u28 28) u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4652 u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R Z1788 u3 3),Z6350,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2584,Z7294,Z2584,Z2584⟩⟩,⟨⟨(R u71 Z326 71),Z3776,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1106,(R Z5095 u84 84),Z1106,Z1106⟩,⟨(R Z1946 u46 46),Z6666,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7438,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z4132 u84 84),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R Z1365 u28 28),(R Z5333 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2079 u120 120),Z6964,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7592 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z714 7),Z4332,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u96 Z1634 96),Z5700,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R Z2342 u125 125),(R Z7114 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3384,Z7780,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3642,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R Z964 u84 84),(R (R Z4915 u84 84) u114 114),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1820,Z6418,Z1820,Z1820⟩,⟨Z2646,Z7318,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z342 7),Z3833,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),(R Z5146 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1968,Z6890,Z1968,Z1968⟩,⟨(R u56 Z2831 56),Z7490,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z611,(R Z4183 u84 84),Z611,Z611⟩,⟨Z1388,(R Z5401 u90 90),Z1388,Z1388⟩,⟨(R u121 Z2128 121),(R Z6995 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3121 u108 108),(R Z7628 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u71 Z751 71),Z4396,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u96 Z1654 96),(R Z5823 u114 114),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2403,(R Z7159 u108 108),Z2403,Z2403⟩,⟨Z3443,Z7824,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3505,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 (R u76 Z801 76) 96),(R Z4530 u114 114),(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,⟨Z1713,Z6102,Z1713,Z1713⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7217 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z287,Z3692,Z287,Z287⟩,⟨(R Z1048 u53 53),(R Z5006 u114 114),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨(R (R Z1866 u68 68) u108 108),Z6530,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u56 Z2672 56),(R (R Z7358 u28 28) u108 108),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u65 Z428 65),Z3878,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1183,Z5220,Z1183,Z1183⟩,⟨(R u71 Z2013 71),Z6920,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2940 57),(R Z7518 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z654,(R Z4258 u90 90),Z654,Z654⟩,⟨Z1487,Z5489,Z1487,Z1487⟩,⟨(R u107 Z2235 107),Z7054,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R u96 Z3303 96) 126),(R Z7714 u108 108),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3547,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z856 65),Z4582,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1759 u114 114),Z6286,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u57 Z2509 57),Z7258,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z309 7),Z3741,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1082,(R Z5063 u84 84),Z1082,Z1082⟩,⟨(R u117 Z1905 117),Z6618,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z7393 u108 108),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z484,Z4084,Z484,Z484⟩,⟨(R Z1282 u90 90),Z5296,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u56 Z2044 56),Z6940,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7567,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z695,(R (R Z4291 u90 90) u114 114),Z695,Z695⟩,⟨(R u63 Z1571 63),(R Z5575 u114 114),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2313,Z7077,Z2313,Z2313⟩,⟨Z3352,(R Z7751 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3595,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z922,Z4668,Z922,Z922⟩,⟨Z1792,Z6366,Z1792,Z1792⟩,⟨Z2619,Z7299,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z330 71),Z3783,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1115,(R Z5108 u84 84),Z1115,Z1115⟩,⟨Z1951,Z6686,Z1951,Z1951⟩,⟨Z2772,(R Z7451 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u76 Z575 76),(R Z4148 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1372,(R Z5356 u90 90),Z1372,Z1372⟩,⟨Z2083,Z6973,Z2083,Z2083⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7596 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4346 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 Z1639 96),(R Z5732 u114 114),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R Z2347 u125 125),(R Z7131 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3390,Z7786,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3649,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,Z4930,Z969,Z969⟩,⟨Z1826,(R Z6434 u108 108),Z1826,Z1826⟩,⟨Z2651,Z7325,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z363 71),Z3841,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),(R Z5155 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1975,Z6894,Z1975,Z1975⟩,⟨(R u63 Z2842 63),Z7495,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z621,Z4196,Z621,Z621⟩,⟨Z1393,Z5419,Z1393,Z1393⟩,⟨(R Z2159 u46 46),Z7001,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3201 126),(R Z7639 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z780 u12 12),Z4403,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u96 Z1658 96),(R Z5855 u114 114),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2423 u43 43),(R Z7168 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3449,(R Z7833 u108 108),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3519,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,Z4535,Z811,Z811⟩,⟨Z1726,Z6126,Z1726,Z1726⟩,⟨Z2488,(R Z7223 u108 108),Z2488,Z2488⟩⟩,⟨⟨Z291,Z3710,Z291,Z291⟩,⟨Z1054,(R Z5030 u114 114),Z1054,Z1054⟩,⟨Z1871,(R Z6550 u28 28),Z1871,Z1871⟩,⟨(R u56 Z2678 56),(R Z7366 u108 108),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨Z440,Z3882,Z440,Z440⟩,⟨(R u96 Z1210 96),Z5251,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u71 Z2021 71),Z6924,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2947 57),Z7532,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4270 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1497 u125 125),(R Z5526 u114 114),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z7058 u28 28),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3319,Z7720,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z4624,Z875,Z875⟩,⟨(R Z1763 u114 114),Z6318,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u121 Z2548 121),Z7273,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3754,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1095,(R Z5071 u84 84),Z1095,Z1095⟩,⟨Z1919,Z6634,Z1919,Z1919⟩,⟨(R u117 Z2748 117),Z7409,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u43 43),(R Z4100 u114 114),(R (R (R Z515 u3 3) u12 12) u43 43),(R (R (R Z515 u3 3) u12 12) u43 43)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5313 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2058,Z6948,Z2058,Z2058⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7578 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z701,(R Z4306 u90 90),Z701,Z701⟩,⟨(R u96 Z1581 96),(R Z5666 u114 114),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7096,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3359,(R Z7757 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3610,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z938 u3 3),(R Z4687 u114 114),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1797,Z6378,Z1797,Z1797⟩,⟨Z2635,(R Z7303 u108 108),Z2635,Z2635⟩⟩,⟨⟨Z334,Z3792,Z334,Z334⟩,⟨Z1123,(R Z5128 u84 84),Z1123,Z1123⟩,⟨Z1955,Z6702,Z1955,Z1955⟩,⟨(R u62 Z2789 62),(R Z7470 u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u108 108),(R Z4162 u84 84),(R (R u76 (R Z594 u68 68) 76) u108 108),(R (R u76 (R Z594 u68 68) 76) u108 108)⟩,⟨Z1376,(R Z5371 u90 90),Z1376,Z1376⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6983,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7613,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z736 71),Z4362,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u96 Z1643 96),(R Z5762 u114 114),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u126 Z2384 126),(R Z7141 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3420,Z7800,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3665,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u4 Z980 4),(R (R Z4946 u90 90) u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1831 4),Z6462,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2657,Z7332,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z370 71),Z3860,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1149 7),(R Z5173 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1984 7),Z6898,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u56 Z2879 56),(R Z7502 u28 28),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z631,Z4216,Z631,Z631⟩,⟨(R u96 (R u76 Z1439 76) 96),Z5444,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2180,(R Z7012 u108 108),Z2180,Z2180⟩,⟨(R u126 Z3205 126),(R Z7650 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z785 76),Z4416,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u1 Z1672 1),Z6042,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2432 107),(R Z7178 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3456,(R Z7849 u108 108),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3527,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),Z4560,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1736,Z6162,Z1736,Z1736⟩,⟨Z2500,Z7236,Z2500,Z2500⟩⟩,⟨⟨Z295,Z3727,Z295,Z295⟩,⟨(R u117 Z1062 117),Z5040,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1894 u53 53),Z6574,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2682,(R Z7379 u108 108),Z2682,Z2682⟩⟩,⟨⟨Z460,Z3886,Z460,Z460⟩,⟨(R u57 Z1239 57),Z5266,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2030,(R Z6928 u108 108),Z2030,Z2030⟩,⟨(R u121 Z2952 121),Z7547,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z679,(R Z4275 u90 90),Z679,Z679⟩,⟨(R u126 Z1535 126),(R Z5536 u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2254,Z7063,Z2254,Z2254⟩,⟨Z3326,(R Z7735 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3572,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z887,Z4643,Z887,Z887⟩,⟨Z1768,Z6330,Z1768,Z1768⟩,⟨Z2576,Z7280,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z321 71),Z3760,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1101 u30 30),(R (R Z5081 u84 84) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1931,Z6650,Z1931,Z1931⟩,⟨(R u117 Z2758 117),(R Z7419 u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u76 Z522 76),Z4116,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1359,(R (R Z5321 u90 90) u114 114),Z1359,Z1359⟩,⟨Z2071,(R Z6955 u108 108),Z2071,Z2071⟩,⟨Z3018,(R Z7588 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z705,Z4322,Z705,Z705⟩,⟨Z1590,(R Z5687 u114 114),Z1590,Z1590⟩,⟨Z2330,Z7102,Z2330,Z2330⟩,⟨Z3376,(R (R Z7764 u28 28) u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3627,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z943 u3 3),Z4704,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u107 Z1808 107),Z6394,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2642,(R Z7310 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z338 7),Z3828,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1127,(R Z5136 u84 84),Z1127,Z1127⟩,⟨Z1962,Z6886,Z1962,Z1962⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7481,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u108 108),(R (R Z4168 u84 84) u114 114),(R (R u76 (R Z598 u68 68) 76) u108 108),(R (R u76 (R Z598 u68 68) 76) u108 108)⟩,⟨Z1384,(R (R Z5391 u90 90) u114 114),Z1384,Z1384⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6988 u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7619 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),Z4380,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u96 Z1650 96),Z5772,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u126 Z2391 126),Z7153,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3427,Z7810,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z247,Z3672,Z247,Z247⟩,⟨(R u4 Z989 4),Z4959,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1836 4),(R Z6494 u28 28),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2663,(R Z7339 u108 108),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z392 1),Z3864,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),(R Z5185 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1992 7),Z6902,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u56 Z2888 56),Z7506,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z644,(R Z4231 u114 114),Z644,Z644⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5458 u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2187,Z7019,Z2187,Z2187⟩,⟨(R u126 Z3209 126),(R Z7691 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z791 76),(R Z4492 u114 114),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1692 65),Z6058,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2451 u127 127),(R Z7184 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z798 96),Z4516,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u65 Z1703 65),(R Z6086 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2472,Z7209,Z2472,Z2472⟩⟩,⟨⟨Z269,Z3689,Z269,Z269⟩,⟨Z1044,Z4995,Z1044,Z1044⟩,⟨Z1850,Z6514,Z1850,Z1850⟩,⟨Z2669,(R Z7353 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z422 65),Z3875,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),(R Z5206 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2007 71),Z6911,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u56 Z2902 56) u64 64),Z7514,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z651,Z4248,Z651,Z651⟩,⟨Z1479,(R Z5482 u114 114),Z1479,Z1479⟩,⟨(R u107 Z2232 107),Z7037,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7706,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3534,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),(R Z4568 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1751,Z6269,Z1751,Z1751⟩,⟨(R Z2505 u108 108),(R Z7251 u28 28),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u7 Z304 7),Z3737,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1077,(R Z5059 u84 84),Z1077,Z1077⟩,⟨(R u117 Z1900 117),Z6606,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2700,Z7386,Z2700,Z2700⟩⟩,⟨⟨(R u76 Z477 76),Z4064,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1277 121),(R Z5286 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u56 Z2038 56),Z6937,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z2961 121),(R Z7557 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z689,(R Z4287 u90 90),Z689,Z689⟩,⟨Z1553,Z5564,Z1553,Z1553⟩,⟨(R (R Z2267 u12 12) u43 43),Z7073,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3339,(R Z7748 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z915 u90 90) u114 114),Z4655,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R (R Z1789 u3 3) u43 43),Z6354,(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨Z2585,Z7295,Z2585,Z2585⟩⟩,⟨⟨(R u71 Z327 71),Z3778,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1108,(R (R Z5096 u84 84) u114 114),Z1108,Z1108⟩,⟨(R Z1948 u46 46),Z6670,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7442,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z531,(R Z4136 u84 84),Z531,Z531⟩,⟨(R Z1366 u28 28),(R (R Z5334 u90 90) u114 114),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2080 u120 120),Z6965,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7593 u28 28) u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z716 7),Z4340,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 Z1635 96),(R Z5711 u114 114),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R Z2344 u125 125),Z7122,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3385,Z7782,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u3 3) 4) u12 12),Z3644,(R (R u4 (R Z165 u3 3) 4) u12 12),(R (R u4 (R Z165 u3 3) 4) u12 12)⟩,⟨(R Z966 u84 84),(R Z4919 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u4 Z1822 4),Z6422,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2647,Z7320,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z343 7),Z3835,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),(R Z5150 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1969,(R Z6891 u28 28),Z1969,Z1969⟩,⟨(R u56 Z2832 56),(R Z7491 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z615,(R Z4184 u84 84),Z615,Z615⟩,⟨Z1390,(R (R Z5403 u90 90) u114 114),Z1390,Z1390⟩,⟨Z2136,(R Z6996 u28 28),Z2136,Z2136⟩,⟨(R Z3123 u108 108),Z7634,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z754,(R Z4399 u114 114),Z754,Z754⟩,⟨(R u96 Z1655 96),(R Z5826 u114 114),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u63 Z2404 63),Z7162,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3445,Z7825,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3506,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z802 76),(R Z4531 u114 114),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1717,Z6114,Z1717,Z1717⟩,⟨(R (R Z2480 u46 46) u64 64),Z7218,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z288,Z3696,Z288,Z288⟩,⟨(R Z1049 u53 53),Z5010,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1867 u68 68),(R Z6538 u28 28),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u56 Z2673 56),(R Z7359 u28 28),(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u65 Z430 65),Z3879,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u56 Z1195 56),(R Z5229 u114 114),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u71 Z2016 71),Z6921,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2941 57),Z7520,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z657,(R Z4260 u90 90),Z657,Z657⟩,⟨Z1490,Z5492,Z1490,Z1490⟩,⟨(R (R u107 Z2236 107) u108 108),Z7055,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7717,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3550,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z859,Z4583,Z859,Z859⟩,⟨Z1760,Z6294,Z1760,Z1760⟩,⟨(R u57 Z2521 57),Z7259,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z314 7),Z3750,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1083,(R Z5066 u84 84),Z1083,Z1083⟩,⟨(R u117 Z1909 117),Z6622,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z2716 u84 84) u114 114),Z7399,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R Z491 u90 90),Z4092,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5298 u114 114),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u56 Z2047 56),Z6941,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2965,(R Z7568 u28 28),Z2965,Z2965⟩⟩,⟨⟨Z696,(R (R Z4292 u90 90) u114 114),Z696,Z696⟩,⟨(R u63 Z1572 63),(R Z5657 u114 114),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7078 u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3353,(R Z7752 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3596,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z924,(R Z4674 u114 114),Z924,Z924⟩,⟨(R u107 Z1793 107),Z6370,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2620,Z7300,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z331 71),Z3786,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1118,(R (R Z5109 u84 84) u114 114),Z1118,Z1118⟩,⟨Z1952,(R Z6690 u108 108),Z1952,Z1952⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7455,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4150 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1373,(R (R Z5357 u90 90) u114 114),Z1373,Z1373⟩,⟨(R u57 Z2089 57),Z6976,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),Z7599,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4347 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u96 Z1640 96),Z5736,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u126 Z2377 126),(R (R Z7133 u28 28) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3412,(R Z7792 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3651,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z971,(R Z4931 u114 114),Z971,Z971⟩,⟨(R u4 Z1827 4),Z6442,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2652,Z7326,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z364 71),Z3854,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1145 7),(R (R Z5166 u84 84) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1976,Z6895,Z1976,Z1976⟩,⟨(R u117 Z2863 117),(R Z7497 u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z625,Z4200,Z625,Z625⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5421,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R Z2161 u46 46),Z7003,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3202 126),Z7641,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z782 u32 32),Z4404,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1659,Z6029,Z1659,Z1659⟩,⟨(R u107 Z2428 107),Z7173,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3451,Z7835,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3521,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),Z4546,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1729,Z6138,Z1729,Z1729⟩,⟨Z2489,Z7231,Z2489,Z2489⟩⟩,⟨⟨Z292,Z3713,Z292,Z292⟩,⟨(R u117 Z1056 117),Z5034,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1873,(R Z6558 u28 28),Z1873,Z1873⟩,⟨(R u56 Z2679 56),Z7368,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨Z447,Z3883,Z447,Z447⟩,⟨(R u96 Z1222 96),(R Z5252 u114 114),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u71 Z2022 71),Z6925,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7533,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4271 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1498 u125 125),Z5530,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R u107 Z2240 107) u108 108),Z7059,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3321,Z7721,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3568,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z877,(R Z4627 u114 114),Z877,Z877⟩,⟨(R Z1764 u114 114),Z6322,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7274 u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3756,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1097 u30 30),(R (R Z5073 u84 84) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1924,(R Z6638 u108 108),Z1924,Z1924⟩,⟨(R u117 Z2749 117),Z7412,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R (R Z517 u3 3) u12 12) u43 43),Z4103,(R (R (R Z517 u3 3) u12 12) u43 43),(R (R (R Z517 u3 3) u12 12) u43 43)⟩,⟨Z1341,(R Z5315 u90 90),Z1341,Z1341⟩,⟨Z2061,(R Z6949 u28 28),Z2061,Z2061⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7581,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z702,(R Z4307 u90 90),Z702,Z702⟩,⟨(R u96 Z1582 96),Z5670,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2321 u61 61),(R Z7097 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3372,(R Z7758 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3611,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z940 u3 3),(R Z4688 u114 114),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u107 Z1799 107),Z6382,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2637,Z7307,Z2637,Z2637⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z3823,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1124,(R Z5131 u84 84),Z1124,Z1124⟩,⟨Z1957,Z6710,Z1957,Z1957⟩,⟨(R u62 Z2790 62),Z7472,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z4164 u84 84),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1378,(R Z5375 u90 90),Z1378,Z1378⟩,⟨(R u121 Z2115 121),Z6985,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,(R Z7614 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z739 71),Z4363,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u96 Z1644 96),Z5766,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u126 Z2386 126),Z7146,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3422,Z7801,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3668,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u4 Z982 4),(R Z4950 u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1832,Z6466,Z1832,Z1832⟩,⟨Z2658,(R Z7333 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R Z386 u68 68),Z3861,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u71 Z1158 71),(R Z5176 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1986 7),Z6899,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u56 Z2881 56),Z7503,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z632,Z4224,Z632,Z632⟩,⟨Z1447,Z5447,Z1447,Z1447⟩,⟨(R Z2183 u108 108),Z7016,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3206 126),Z7654,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u96 Z787 96),Z4470,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u1 Z1675 1),Z6046,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u107 Z2434 107),Z7179,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3528,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),Z4562,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1739,Z6182,Z1739,Z1739⟩,⟨(R Z2501 u108 108),Z7241,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨Z296,Z3729,Z296,Z296⟩,⟨(R u117 Z1064 117),(R Z5042 u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1895 u53 53),Z6577,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u56 Z2683 56),Z7381,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R Z461 u12 12),(R Z3903 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1242 57),Z5270,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2031,Z6932,Z2031,Z2031⟩,⟨(R u121 Z2953 121),(R Z7548 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z680,(R Z4276 u90 90),Z680,Z680⟩,⟨(R u126 Z1536 126),Z5540,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2256,(R Z7064 u108 108),Z2256,Z2256⟩,⟨Z3328,(R (R Z7737 u28 28) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3574,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z911 u84 84) u90 90),Z4644,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1771,(R Z6334 u108 108),Z1771,Z1771⟩,⟨Z2579,Z7282,Z2579,Z2579⟩⟩,⟨⟨(R u71 Z322 71),Z3762,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1102 u30 30),(R (R (R Z5082 u84 84) u90 90) u114 114),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1934,Z6653,Z1934,Z1934⟩,⟨(R u117 Z2761 117),Z7421,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z4124 u84 84),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R Z1362 u28 28),(R Z5325 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2074,Z6957,Z2074,Z2074⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7589 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z707 7),Z4324,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1591,Z5691,Z1591,Z1591⟩,⟨Z2334,Z7105,Z2334,Z2334⟩,⟨Z3378,(R (R Z7765 u28 28) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3632,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨Z956,(R Z4904 u84 84),Z956,Z956⟩,⟨Z1814,Z6398,Z1814,Z1814⟩,⟨Z2643,Z7313,Z2643,Z2643⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z3829,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1128,(R Z5138 u84 84),Z1128,Z1128⟩,⟨Z1963,Z6887,Z1963,Z1963⟩,⟨(R u126 Z2818 126),(R Z7484 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z599,(R Z4171 u84 84),Z599,Z599⟩,⟨Z1385,(R Z5395 u90 90),Z1385,Z1385⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6990,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7620,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),Z4382,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u96 Z1651 96),(R Z5774 u114 114),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u126 Z2393 126),(R Z7154 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3428,(R Z7812 u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z263,Z3674,Z263,Z263⟩,⟨(R Z992 u28 28),(R Z4960 u114 114),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u4 Z1837 4),Z6502,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2665,Z7346,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z398 1),Z3866,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),(R Z5193 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1993 7),Z6904,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u56 Z2894 56),(R Z7508 u108 108),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨Z646,(R Z4232 u114 114),Z646,Z646⟩,⟨(R (R Z1470 u30 30) u61 61),Z5462,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2188 u108 108),(R Z7023 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R (R Z7693 u28 28) u108 108),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u96 Z794 96),Z4494,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u65 Z1694 65),Z6074,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z7186,Z2454,Z2454⟩,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3501,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z799,Z4524,Z799,Z799⟩,⟨Z1706,Z6094,Z1706,Z1706⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7211 u108 108),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z270,Z3690,Z270,Z270⟩,⟨(R Z1046 u53 53),(R Z4996 u114 114),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1856,(R Z6518 u108 108),Z1856,Z1856⟩,⟨Z2670,(R Z7355 u28 28),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z424 65),Z3876,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),Z5212,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2010 71),Z6918,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u56 Z2904 56) u64 64),Z7515,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z652,(R Z4254 u90 90),Z652,Z652⟩,⟨Z1484,Z5486,Z1484,Z1484⟩,⟨(R u107 Z2233 107),Z7038,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7712,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3545,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),Z4570,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1753,Z6270,Z1753,Z1753⟩,⟨(R Z2506 u108 108),(R (R Z7253 u28 28) u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u7 Z305 7),Z3738,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1079,(R Z5061 u84 84),Z1079,Z1079⟩,⟨Z1902,Z6610,Z1902,Z1902⟩,⟨(R (R Z2713 u114 114) u120 120),Z7387,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u76 Z479 76),Z4068,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1279 121),Z5290,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2041,Z6938,Z2041,Z2041⟩,⟨(R u121 Z2962 121),Z7559,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z692,(R Z4288 u90 90),Z692,Z692⟩,⟨(R u63 Z1566 63),(R Z5566 u114 114),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2295,Z7074,Z2295,Z2295⟩,⟨Z3341,(R Z7749 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3593,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4666,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1790 u3 3) u43 43),Z6358,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨Z2586,(R Z7297 u28 28),Z2586,Z2586⟩⟩,⟨⟨(R u71 Z328 71),Z3780,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1113,(R Z5100 u84 84),Z1113,Z1113⟩,⟨(R Z1949 u46 46),Z6678,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7444 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4142 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1368,(R Z5338 u90 90),Z1368,Z1368⟩,⟨(R Z2081 u120 120),Z6969,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3033 57),(R Z7594 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4342,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u96 Z1637 96),Z5715,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2345 u125 125),Z7126,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3386,(R Z7783 u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z166 u3 3) 4) u12 12),Z3645,(R (R u4 (R Z166 u3 3) 4) u12 12),(R (R u4 (R Z166 u3 3) 4) u12 12)⟩,⟨(R Z967 u84 84),(R Z4921 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1823,Z6426,Z1823,Z1823⟩,⟨Z2648,Z7321,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z344 7),Z3837,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),(R (R Z5151 u84 84) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1971,Z6892,Z1971,Z1971⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7493,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨Z618,(R Z4191 u90 90),Z618,Z618⟩,⟨Z1391,(R (R Z5406 u90 90) u114 114),Z1391,Z1391⟩,⟨Z2151,(R (R Z6997 u28 28) u108 108),Z2151,Z2151⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z7636,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z758,(R Z4400 u114 114),Z758,Z758⟩,⟨(R u96 Z1656 96),(R Z5838 u114 114),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u63 Z2409 63),Z7165,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3446,(R Z7827 u108 108),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3512,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 (R u76 Z803 76) 96),(R Z4532 u114 114),(R u96 (R u76 Z803 76) 96),(R u96 (R u76 Z803 76) 96)⟩,⟨Z1723,Z6118,Z1723,Z1723⟩,⟨Z2482,Z7220,Z2482,Z2482⟩⟩,⟨⟨Z289,Z3707,Z289,Z289⟩,⟨Z1051,(R Z5015 u114 114),Z1051,Z1051⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z6542 u28 28),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2675,(R Z7360 u28 28),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z431 65),Z3880,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u56 Z1201 56),Z5233,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u71 Z2018 71),(R Z6922 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2945 57),(R Z7525 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z663,(R Z4266 u90 90),Z663,Z663⟩,⟨(R Z1495 u125 125),(R Z5494 u114 114),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R u107 Z2237 107) u108 108),Z7056,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3317,Z7718,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3563,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z864,Z4584,Z864,Z864⟩,⟨(R Z1761 u114 114),Z6298,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7263,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3752,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1086,(R (R Z5067 u84 84) u114 114),Z1086,Z1086⟩,⟨(R u117 Z1911 117),Z6626,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z7401 u28 28),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z493,Z4096,Z493,Z493⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5301 u114 114),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2052,(R Z6942 u108 108),Z2052,Z2052⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7569,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z699,(R Z4294 u90 90),Z699,Z699⟩,⟨(R Z1574 u32 32),Z5661,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7089,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3355,(R Z7754 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3606,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z926,(R Z4675 u114 114),Z926,Z926⟩,⟨Z1794,Z6374,Z1794,Z1794⟩,⟨Z2623,Z7301,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z332 71),Z3787,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1119,(R Z5113 u84 84),Z1119,Z1119⟩,⟨Z1953,(R Z6694 u108 108),Z1953,Z1953⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7462,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4152 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1374,(R Z5361 u90 90),Z1374,Z1374⟩,⟨(R u57 Z2091 57),(R Z6978 u108 108),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7606,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4348 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u96 Z1641 96),(R Z5738 u114 114),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u126 Z2380 126),Z7138,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3413,Z7798,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3661,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u4 Z973 4),Z4935,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1828 4),Z6446,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2655,(R Z7328 u108 108),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z368 71),Z3858,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1146 7),(R Z5170 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1977,Z6896,Z1977,Z1977⟩,⟨(R u117 Z2864 117),Z7499,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z628,Z4211,Z628,Z628⟩,⟨(R u96 Z1427 96),(R Z5425 u114 114),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2162 u46 46),(R Z7005 u108 108),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3203 126),(R Z7646 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z4414,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u1 Z1663 1),Z6030,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2429,Z7174,Z2429,Z2429⟩,⟨Z3452,(R Z7844 u108 108),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3522,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u1 Z817 1),Z4547,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1734,Z6142,Z1734,Z1734⟩,⟨Z2490,Z7232,Z2490,Z2490⟩⟩,⟨⟨Z293,Z3715,Z293,Z293⟩,⟨(R u117 Z1058 117),(R Z5036 u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1876,(R Z6562 u28 28),Z1876,Z1876⟩,⟨Z2680,Z7371,Z2680,Z2680⟩⟩,⟨⟨Z458,Z3884,Z458,Z458⟩,⟨(R (R Z1231 u84 84) u120 120),Z5256,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u71 Z2023 71),Z6926,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2949 121),Z7540,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4272 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1499 u125 125),Z5532,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u107 Z2241 107),Z7060,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3322,Z7722,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3569,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z879,(R Z4628 u114 114),Z879,Z879⟩,⟨Z1765,Z6325,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7276,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3757,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1098 u30 30),(R (R Z5077 u84 84) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1925,Z6642,Z1925,Z1925⟩,⟨(R u117 Z2755 117),(R Z7413 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u43 43),Z4114,(R (R (R Z518 u3 3) u12 12) u43 43),(R (R (R Z518 u3 3) u12 12) u43 43)⟩,⟨Z1355,(R Z5317 u90 90),Z1355,Z1355⟩,⟨Z2067,Z6950,Z2067,Z2067⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7582,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z703,(R Z4308 u90 90),Z703,Z703⟩,⟨(R u96 Z1584 96),(R Z5681 u114 114),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2323,Z7098,Z2323,Z2323⟩,⟨Z3373,(R (R Z7759 u28 28) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3613,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z941 u3 3),Z4702,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u107 Z1802 107),(R Z6386 u108 108),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2638,Z7308,Z2638,Z2638⟩⟩,⟨⟨(R u7 Z336 7),Z3826,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1125,(R (R Z5132 u84 84) u114 114),Z1125,Z1125⟩,⟨Z1960,Z6884,Z1960,Z1960⟩,⟨(R u62 Z2792 62),Z7474,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R (R u76 (R Z596 u68 68) 76) u108 108),(R (R Z4166 u84 84) u114 114),(R (R u76 (R Z596 u68 68) 76) u108 108),(R (R u76 (R Z596 u68 68) 76) u108 108)⟩,⟨Z1379,(R (R Z5376 u90 90) u114 114),Z1379,Z1379⟩,⟨(R u121 Z2117 121),Z6986,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3092 u64 64),Z7616,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z740 71),Z4364,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u96 Z1646 96),(R Z5768 u114 114),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u126 Z2388 126),Z7147,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3424,(R Z7804 u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3670,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z983,Z4952,Z983,Z983⟩,⟨(R u4 Z1833 4),Z6470,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2660,Z7334,Z2660,Z2660⟩⟩,⟨⟨Z387,Z3862,Z387,Z387⟩,⟨(R u71 Z1161 71),(R (R Z5178 u84 84) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1987 7),Z6900,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u56 Z2884 56),Z7504,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z635,Z4227,Z635,Z635⟩,⟨Z1461,(R Z5448 u114 114),Z1461,Z1461⟩,⟨(R Z2185 u108 108),Z7017,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3207 126),Z7673,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z788,Z4487,Z788,Z788⟩,⟨Z1680,Z6050,Z1680,Z1680⟩,⟨(R u107 Z2438 107),Z7181,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3530,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),Z4563,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1740,Z6190,Z1740,Z1740⟩,⟨(R Z2502 u108 108),Z7242,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨Z297,Z3732,Z297,Z297⟩,⟨(R u117 Z1067 117),(R Z5045 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1897 u53 53),Z6578,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u56 Z2684 56),Z7383,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4052 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1248 57),(R Z5271 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2032,Z6933,Z2032,Z2032⟩,⟨(R u121 Z2955 121),Z7550,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z681,(R Z4283 u90 90),Z681,Z681⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5545 u114 114),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2259,Z7069,Z2259,Z2259⟩,⟨Z3331,(R Z7742 u28 28),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3575,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z4650 u114 114),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1777,Z6338,Z1777,Z1777⟩,⟨Z2581,(R Z7288 u108 108),Z2581,Z2581⟩⟩,⟨⟨(R u71 Z324 71),Z3763,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1103,(R (R Z5086 u84 84) u90 90),Z1103,Z1103⟩,⟨Z1937,Z6654,Z1937,Z1937⟩,⟨(R u117 Z2764 117),Z7422,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4127 u84 84) u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1363 u28 28),(R Z5328 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2077 u120 120),Z6960,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3020 57),(R Z7590 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4326,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1605 u127 127),(R Z5693 u114 114),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2336,Z7109,Z2336,Z2336⟩,⟨Z3380,Z7770,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u3 3) 4) u12 12),Z3633,(R (R u4 (R Z162 u3 3) 4) u12 12),(R (R u4 (R Z162 u3 3) 4) u12 12)⟩,⟨Z958,(R (R Z4905 u84 84) u90 90),Z958,Z958⟩,⟨Z1818,Z6406,Z1818,Z1818⟩,⟨Z2644,Z7314,Z2644,Z2644⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z3830,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1129,(R Z5141 u84 84),Z1129,Z1129⟩,⟨Z1965,Z6888,Z1965,Z1965⟩,⟨Z2825,Z7486,Z2825,Z2825⟩⟩,⟨⟨Z602,(R Z4172 u84 84),Z602,Z602⟩,⟨Z1386,(R (R Z5397 u90 90) u114 114),Z1386,Z1386⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6992 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3118 u108 108),Z7621,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u71 Z748 71),Z4384,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u96 Z1652 96),(R Z5777 u114 114),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u126 Z2394 126),Z7155,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3430,(R Z7813 u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z266,Z3675,Z266,Z266⟩,⟨Z1023,Z4964,Z1023,Z1023⟩,⟨(R u4 Z1838 4),Z6506,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2666,Z7347,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z415 65),Z3868,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),(R Z5198 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1995 7),Z6905,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u56 Z2897 56),Z7510,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z647,Z4235,Z647,Z647⟩,⟨(R (R Z1472 u30 30) u61 61),Z5466,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u107 Z2226 107),Z7025,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u63 Z3231 63),(R Z7695 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u76 Z795 76),Z4495,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1695 65),Z6077,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2459,Z7196,Z2459,Z2459⟩,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3503,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z800 96),Z4528,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1712,Z6098,Z1712,Z1712⟩,⟨(R (R Z2477 u46 46) u64 64),Z7213,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z285,Z3691,Z285,Z285⟩,⟨(R Z1047 u53 53),Z5000,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z1865 u108 108),Z6526,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2671 56),(R Z7356 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u65 Z427 65),Z3877,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1182,(R Z5216 u114 114),Z1182,Z1182⟩,⟨(R u71 Z2012 71),Z6919,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2939 57),Z7516,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z653,(R Z4256 u90 90),Z653,Z653⟩,⟨Z1485,(R Z5488 u114 114),Z1485,Z1485⟩,⟨(R u107 Z2234 107),Z7047,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3302 126),Z7713,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3546,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z854 65),Z4571,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1756,Z6274,Z1756,Z1756⟩,⟨Z2507,(R Z7254 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z306 7),Z3739,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1080,(R Z5062 u84 84),Z1080,Z1080⟩,⟨(R u117 Z1903 117),(R Z6614 u108 108),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z7390,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u76 Z481 76),Z4080,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1280 121),(R Z5292 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u56 Z2042 56),Z6939,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2963 121),(R Z7562 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z693,(R (R Z4290 u90 90) u114 114),Z693,Z693⟩,⟨(R u63 Z1569 63),(R Z5572 u114 114),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2310,Z7076,Z2310,Z2310⟩,⟨Z3351,(R (R Z7750 u28 28) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3594,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z917,Z4667,Z917,Z917⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z6362 u28 28),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2613,Z7298,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z329 71),Z3782,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1114,(R Z5103 u84 84),Z1114,Z1114⟩,⟨(R Z1950 u46 46),Z6682,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7447 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4144 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1369,(R Z5353 u90 90),Z1369,Z1369⟩,⟨(R Z2082 u120 120),(R Z6972 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z3046 121),(R Z7595 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4344,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 Z1638 96),(R Z5726 u114 114),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2346 u125 125),(R Z7128 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3388,Z7784,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z194,Z3647,Z194,Z194⟩,⟨(R Z968 u84 84),Z4927,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u4 Z1825 4),Z6430,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2649,(R Z7322 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z362 71),Z3839,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),(R Z5152 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1974,Z6893,Z1974,Z1974⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7494,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z620,(R Z4192 u90 90),Z620,Z620⟩,⟨Z1392,(R Z5410 u90 90),Z1392,Z1392⟩,⟨(R Z2157 u46 46),(R Z6999 u28 28),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3200 126),Z7637,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z4402,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u96 Z1657 96),(R Z5841 u114 114),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u63 Z2415 63),(R Z7167 u108 108),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3447,(R Z7828 u108 108),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3517,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u96 Z804 96),Z4534,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1724,Z6122,Z1724,Z1724⟩,⟨Z2484,Z7221,Z2484,Z2484⟩⟩,⟨⟨Z290,Z3708,Z290,Z290⟩,⟨(R u117 Z1053 117),Z5019,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z6545 u28 28),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u56 Z2677 56),Z7364,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨Z436,Z3881,Z436,Z436⟩,⟨(R Z1203 u32 32),Z5248,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u71 Z2019 71),Z6923,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2946 57),(R Z7529 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4267 u90 90),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1496 u125 125),(R Z5497 u114 114),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R u107 Z2238 107) u108 108),Z7057,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3318,(R Z7719 u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3564,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z866,Z4623,Z866,Z866⟩,⟨(R Z1762 u114 114),Z6306,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u121 Z2547 121),Z7266,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3753,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1088,(R Z5068 u84 84),Z1088,Z1088⟩,⟨(R u117 Z1914 117),Z6630,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2746 117),Z7405,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R Z4099 u114 114),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R Z1312 u28 28),Z5305,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2057,Z6947,Z2057,Z2057⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7572,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z700,(R Z4295 u90 90),Z700,Z700⟩,⟨(R u96 Z1580 96),Z5665,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7090,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3357,(R (R Z7755 u28 28) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3609,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z935,(R Z4686 u114 114),Z935,Z935⟩,⟨(R u107 Z1796 107),Z6377,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2632,Z7302,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z333 71),Z3789,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1121,(R Z5127 u84 84),Z1121,Z1121⟩,⟨Z1954,(R Z6698 u108 108),Z1954,Z1954⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7468,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z4160 u84 84),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1375,(R (R Z5367 u90 90) u114 114),Z1375,Z1375⟩,⟨(R u57 Z2100 57),Z6980,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3059 121),Z7612,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z733 71),Z4350,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u96 Z1642 96),(R Z5741 u114 114),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u126 Z2382 126),Z7139,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3415,(R Z7799 u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3663,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u4 Z976 4),(R Z4945 u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1829,Z6450,Z1829,Z1829⟩,⟨Z2656,Z7330,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z369 71),Z3859,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1148 7),(R (R Z5172 u84 84) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1981 7),(R Z6897 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7501,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z629,Z4212,Z629,Z629⟩,⟨(R u76 Z1430 76),Z5429,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2171,Z7010,Z2171,Z2171⟩,⟨(R u126 Z3204 126),(R (R Z7648 u28 28) u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z784 u12 12) u32 32),Z4415,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨(R u1 Z1666 1),Z6038,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2431,Z7176,Z2431,Z2431⟩,⟨Z3454,Z7846,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z4548,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1735,Z6146,Z1735,Z1735⟩,⟨Z2495,(R Z7234 u108 108),Z2495,Z2495⟩⟩,⟨⟨Z294,Z3725,Z294,Z294⟩,⟨Z1060,Z5037,Z1060,Z1060⟩,⟨Z1893,(R Z6566 u28 28),Z1893,Z1893⟩,⟨Z2681,Z7377,Z2681,Z2681⟩⟩,⟨⟨Z459,Z3885,Z459,Z459⟩,⟨Z1235,(R Z5262 u114 114),Z1235,Z1235⟩,⟨Z2024,Z6927,Z2024,Z2024⟩,⟨(R u121 Z2951 121),Z7546,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4274 u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5535,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2253,Z7062,Z2253,Z2253⟩,⟨Z3323,(R Z7728 u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3570,Z35,Z35⟩,⟨Z882,Z4631,Z882,Z882⟩,⟨Z1766,Z6326,Z1766,Z1766⟩,⟨Z2567,Z7278,Z2567,Z2567⟩⟩,⟨⟨(R u71 Z320 71),Z3759,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1099,(R (R Z5078 u84 84) u90 90),Z1099,Z1099⟩,⟨Z1928,Z6646,Z1928,Z1928⟩,⟨(R u117 Z2757 117),Z7417,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z4115,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨Z1358,(R Z5320 u90 90),Z1358,Z1358⟩,⟨Z2069,Z6953,Z2069,Z2069⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7586,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z704,Z4316,Z704,Z704⟩,⟨(R u96 Z1585 96),Z5685,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2325,Z7101,Z2325,Z2325⟩,⟨Z3375,(R (R Z7763 u28 28) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3620,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z942 u3 3),Z4703,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u107 Z1805 107),Z6390,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2640,Z7309,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z337 7),Z3827,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1126,(R Z5133 u84 84),Z1126,Z1126⟩,⟨Z1961,Z6885,Z1961,Z1961⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7475 u108 108),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u108 108),(R (R Z4167 u84 84) u114 114),(R (R u76 (R Z597 u68 68) 76) u108 108),(R (R u76 (R Z597 u68 68) 76) u108 108)⟩,⟨Z1381,(R Z5380 u90 90),Z1381,Z1381⟩,⟨(R u121 Z2119 121),Z6987,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7618,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4376,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u96 Z1649 96),Z5769,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u126 Z2390 126),Z7152,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3425,(R Z7808 u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3671,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u4 Z986 4),Z4954,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1834 4),Z6486,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2661,Z7337,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z389 1),Z3863,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),(R (R Z5181 u84 84) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1990 7),Z6901,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u56 Z2885 56),Z7505,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z641,Z4228,Z641,Z641⟩,⟨Z1464,Z5452,Z1464,Z1464⟩,⟨(R Z2186 u108 108),(R Z7018 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3208 126),(R Z7674 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u96 (R u76 Z790 76) 96),(R Z4490 u114 114),(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,⟨(R u65 Z1689 65),Z6054,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2440 107),Z7182,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),Z4564,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1743,Z6226,Z1743,Z1743⟩,⟨(R Z2503 u108 108),(R Z7244 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨Z298,Z3733,Z298,Z298⟩,⟨Z1070,Z5049,Z1070,Z1070⟩,⟨Z1898,Z6594,Z1898,Z1898⟩,⟨(R u56 Z2685 56),(R Z7384 u108 108),(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u76 Z467 76),Z4056,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1274 121),Z5272,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2035,Z6934,Z2035,Z2035⟩,⟨(R u121 Z2956 121),Z7552,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z683,(R Z4284 u90 90),Z683,Z683⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5549,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R (R Z2264 u12 12) u43 43),Z7070,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3333,(R Z7743 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3579,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z4651 u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R (R Z1787 u3 3) u43 43),Z6342,(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨Z2582,Z7293,Z2582,Z2582⟩⟩,⟨⟨(R u71 Z325 71),Z3775,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1105,(R Z5092 u84 84),Z1105,Z1105⟩,⟨(R Z1945 u46 46),(R Z6658 u108 108),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7428,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z4131 u84 84),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R Z1364 u28 28),(R Z5330 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2078,(R Z6961 u28 28),Z2078,Z2078⟩,⟨(R u57 Z3022 57),(R Z7591 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4328,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u96 Z1633 96),(R Z5696 u114 114),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2339,Z7112,Z2339,Z2339⟩,⟨Z3382,Z7776,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),Z3641,(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨Z961,(R Z4914 u84 84),Z961,Z961⟩,⟨Z1819,(R Z6410 u28 28),Z1819,Z1819⟩,⟨Z2645,(R Z7316 u108 108),Z2645,Z2645⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z3832,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5142 u84 84) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1966,Z6889,Z1966,Z1966⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7489,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z609,(R Z4182 u84 84),Z609,Z609⟩,⟨Z1387,(R Z5398 u90 90),Z1387,Z1387⟩,⟨(R u121 Z2126 121),(R Z6993 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3120 u108 108),(R Z7623 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z749 71),Z4392,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u96 Z1653 96),(R Z5817 u114 114),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2401,Z7158,Z2401,Z2401⟩,⟨Z3441,(R Z7823 u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z267,Z3677,Z267,Z267⟩,⟨Z1025,(R Z4973 u114 114),Z1025,Z1025⟩,⟨Z1845,Z6509,Z1845,Z1845⟩,⟨(R u56 Z2667 56),(R Z7349 u108 108),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u65 Z418 65),Z3873,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),(R Z5201 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1996 7),Z6906,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7512 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z649,Z4246,Z649,Z649⟩,⟨(R Z1473 u61 61),(R Z5467 u114 114),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u107 Z2228 107),(R Z7027 u108 108),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7698,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u96 (R u76 Z796 76) 96),Z4506,(R u96 (R u76 Z796 76) 96),(R u96 (R u76 Z796 76) 96)⟩,⟨(R u65 Z1698 65),Z6078,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2461,Z7203,Z2461,Z2461⟩,Z3495⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40453 ok40453)
